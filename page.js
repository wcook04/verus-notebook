// The notebook. The standard's sentences are its text cells; every definition, property and proof in the
// database is a code cell. Everything comes from /api/document and /api/events, and every change goes back
// through /api/edit. The editor inside a cell is in editor.js. No build step.
import {makeView, completing, clausesOf, tellFacts, tellUnneeded, measureWhole, tellLit, tellProblems, tellVerified, differs, fold, unfold, foldsIn, takeText, Spot, WORDS} from './editor.js';

function h(tag, attrs, ...kids) {
  const e = document.createElement(tag);
  for (const [k, v] of Object.entries(attrs || {})) {
    if (v == null || v === false) continue;
    if (k.startsWith('on')) e.addEventListener(k.slice(2), v);
    else if (k === 'text') e.textContent = v;
    else e.setAttribute(k, v === true ? '' : v);
  }
  for (const k of kids.flat()) if (k != null && k !== false) e.append(k);
  return e;
}
const $ = (s, r = document) => r.querySelector(s);
const $$ = (s, r = document) => [...r.querySelectorAll(s)];

const snapshot = document.documentElement.hasAttribute('data-snapshot');
const repository = 'https://github.com/wcook04/verus-notebook';
let doc = null;                 // the newest /api/document
let live = {states: {}, messages: {}, working: {}, compiles: true, proposals: []};
let stale = new Set();          // objects whose green has gone because of an edit here
const eds = new Map();          // object id -> Editor
let sel = null;                 // what is being looked at: {p, n} a phrase | {o} a cell | {o, c} a guarantee; with ask: true for questions
let view = null;                // which query over the store is on the page: null the whole notebook | {kind: 'reqs'} | {kind: 'spec', of} | {kind: 'trusted'}
let me = localStorage.getItem('reader-name') || '';

const obj = id => doc && doc.objects[id];
const shortName = id => { const n = obj(id)?.name || id; return n.replace(/^.*::/, ''); };
// The name in a list: with its owner where two items share the last segment (Compressor::call, Compress::call).
let shared = new Set();
const listName = id => { const n = obj(id)?.name || id, last = n.replace(/^.*::/, ''); return shared.has(last) ? n.split('::').slice(-2).join('::') : last; };
const fullName = id => obj(id)?.name || id;
const OK = new Set(['proved', 'assumes']);
const SETTLED = new Set(['proved', 'assumes', 'assumed', '']);  // Verus has accepted the item's text: verified, trusted, or with no proof obligation
const MAC = /Mac|iPhone|iPad/.test(navigator.platform);

async function api(path, body) {
  if (snapshot) {
    if (body || path !== '/api/document') throw new Error('This notebook is read-only.');
    path = 'document.json';
  }
  let r;
  try { r = await fetch(path, body ? {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body)} : {}); }
  catch (x) { throw new Error('No response from the server.'); }
  let j = {};
  try { j = await r.json(); } catch {}
  if (!r.ok) throw Object.assign(new Error(j.error || `The server answered ${r.status}.`), {status: r.status});
  return j;
}
// ---- Reading code in the boxes -----------------------------------------------------------------------------------

const KW = new Set('fn pub let mut if else for while loop return impl struct enum trait use mod const static as in match where self Self true false unsafe crate super ref move type dyn spec proof exec open closed uninterp requires ensures invariant decreases recommends forall exists assert assume ghost tracked old final broadcast reveal hide reveal_with_fuel by via'.split(' '));
const TY = new Set('u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize int nat bool char str Seq Set Map Ghost Tracked Option Result Vec'.split(' '));
const TOKEN = /(\/\/\/[^\n]*)|(\/\/[^\n]*)|(\/\*[\s\S]*?\*\/)|("(?:[^"\\]|\\.)*")|(#!?\[[^\]\n]*\])|('(?:[^'\\\n]|\\.)')|(\b0x[\da-fA-F_]+\w*|\b\d[\d_]*(?:\.\d+)?\w*)|([A-Za-z_]\w*!?)|(\s+)|([\s\S])/g;

function tokens(t) {
  const out = [];
  for (const m of t.matchAll(TOKEN)) {
    const a = m.index, b = a + m[0].length;
    let c = '';
    if (m[1]) c = 'dc'; else if (m[2] || m[3]) c = 'cm'; else if (m[4]) c = /^"[a-z0-9_]+: /.test(m[4]) ? 'lb' : 'st'; else if (m[6]) c = 'st'; else if (m[5]) c = 'at';
    else if (m[7]) c = 'nu';
    else if (m[8]) c = m[8].endsWith('!') ? 'mac' : KW.has(m[8]) ? 'k' : (TY.has(m[8]) || /^[A-Z]/.test(m[8]) && !/^[A-Z]\d*$/.test(m[8]) && t[b] !== '(') ? 'ty' : 'id';
    else if (m[9]) c = 'ws';
    out.push({a, b, c});
  }
  // The property macro's own headings.
  for (const m of t.matchAll(/^[ \t]+(on entry|on return|requires|ensures|implementation)(?= \{)/gm))
    for (const k of out) if (k.c === 'id' && k.a >= m.index && k.b <= m.index + m[0].length) k.c = 'hd';
  return out;
}
let nameIndex = new Map();
function indexNames() {
  const seen = new Set(); shared = new Set();
  for (const o of Object.values(doc.objects)) { if (o.kind === 'passage') continue; const last = o.name.replace(/^.*::/, ''); (seen.has(last) ? shared : seen).add(last); }
  nameIndex = new Map();
  for (const [id, o] of Object.entries(doc.objects)) {
    if (o.kind === 'passage') continue;
    const last = o.name.replace(/^.*::/, '');
    if (!nameIndex.has(last)) nameIndex.set(last, id);
  }
}
// An identifier names an object when it is called, used as a path, or is a type.
function nameAt(text, a, b) {
  const word = text.slice(a, b), id = nameIndex.get(word);
  if (!id) return null;
  const after = text.slice(b, b + 40).match(/^\s*(.)/)?.[1];
  return after === '(' || after === '<' || /^[A-Z]/.test(word) || text.slice(a - 2, a) === '::' ? id : null;
}

// Ranges only the prover reads, joined where nothing but the next hint lies between them.
function mergeHints(hs) {
  const out = [];
  for (const [a, b] of [...hs].sort((x, y) => x[0] - y[0])) {
    if (out.length && a <= out[out.length - 1][1]) out[out.length - 1][1] = Math.max(b, out[out.length - 1][1]);
    else out.push([a, b]);
  }
  return out;
}
// Which field an edit belongs to. The two sent pieces always join to exactly the typed text.
function split(S, B, text) {
  if (!B) return {statement: text, body: ''};
  const old = S + B;
  let p = 0;
  while (p < old.length && p < text.length && old[p] === text[p]) p++;
  let s = 0;
  while (s < old.length - p && s < text.length - p && old[old.length - 1 - s] === text[text.length - 1 - s]) s++;
  if (p >= S.length) return {statement: S, body: text.slice(S.length)};
  if (old.length - s <= S.length) return {statement: text.slice(0, text.length - B.length), body: B};
  return {statement: text.slice(0, text.length - s), body: text.slice(text.length - s)};
}
// Where a message from Verus points, when it names no clause: the quoted line, found in the text.
function findLine(text, line) {
  const words = (line || '').trim().split(/\s+/).filter(Boolean).slice(0, 14);
  if (!words.length) return null;
  const re = new RegExp(words.map(w => w.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('\\s+'));
  const m = re.exec(text);
  return m ? [m.index, m.index + m[0].length] : null;
}
// ---- A code cell ---------------------------------------------------------------------------------------------------
// Laid out as JupyterLab's: a bar that marks the chosen cell, the prompt, the input, and the output under it.
// The prompt keeps Jupyter's own signs and gives them Verus's meaning: [✓] verified, [*] no result yet, [ ] trusted or a dependency fails.

// Older stores did not send the resolved item kind.
function KIND(o) {
  if (o.item) {
    if (o.item === 'assume_specification') return o.item;
    if (o.attrs?.includes('external_type_specification')) return 'external_type_specification';
    if (o.trusted === 'external_body fn' || o.trusted === 'external_body type') return 'external_body ' + o.item;
    return [o.attrs?.includes('uninterp') && 'uninterp', o.mode, o.item].filter(Boolean).join(' ');
  }
  const t = o.statement || '';
  if (o.kind === 'assumption') return /\bassume_specification\b/.test(t) ? 'assume_specification' : /external_type_specification/.test(t) ? 'external_type_specification' : 'external_body';
  if (o.kind === 'lemma') return 'proof fn';
  if (o.kind === 'definition') return 'spec fn';
  if (o.kind === 'function') return /\bexec const\b/.test(t) ? 'exec const' : 'exec fn';
  if (o.kind === 'type') return (t.match(/\b(struct|enum|trait|type)\b/) || ['', 'type'])[1];
  return o.kind;
}
function copyAddress(id, el) {
  const url = `${location.origin}${location.pathname}?o=${id}`;
  navigator.clipboard?.writeText(url).then(() => { el.classList.add('done'); setTimeout(() => el.classList.remove('done'), 900); }, () => {});
}
const FAILING = new Set(['failed', 'refuted']);
const BAD = new Set(['failed', 'refuted', 'hollow']);
const SIGNS = {proved: ['✓', 'Verified'], assumes: ['✓', 'Verified modulo trusted items'], recheck: ['*', 'Not yet verified'], failed: ['✗', 'Verification failed'], refuted: ['✗', 'Counterexample in the published function'], hollow: ['✗', 'Specification defect'], blocked: [' ', 'A dependency does not verify'], assumed: [' ', 'Accepted without proof']};

class Editor {
  constructor(id, draft) {
    this.id = id;
    this.draft = draft || null;        // {after, text}: a cell not yet in the database
    this.sentVersion = 0;
    this.queue = Promise.resolve();
    this.opened = new Set();           // hints someone has unfolded, by their text
    this.claims = [];                  // {claim, answer, after, at, error, pending, epoch}
    this.epoch = 0;                    // goes up each time this item's result is withdrawn: an answer from an earlier epoch is about an earlier text
    this.verified = null;              // the last accepted text, including earlier sessions
    const o = this.o;
    this.base = {statement: o.statement, body: o.body};
    this.prompt = h('div', {class: 'prompt'});
    this.input = h('div', {class: 'input'});
    this.tools = h('div', {class: 'tools'}, ...(this.draft ? [] : [h('button', {class: 'meta', type: 'button', tabindex: '-1', title: 'Copy the address of this object', onclick: e => { e.stopPropagation(); copyAddress(id, e.currentTarget); }}, h('span', {text: KIND(o)}), h('code', {text: '#' + id})), h('i', {class: 'tools__rule', 'aria-hidden': 'true'})]), ...this.buttons());
    this.ctxCache = new Map();         // version:offset -> what /api/context said
    this.who = h('div', {class: 'who-here', hidden: true});
    this.out = h('div', {class: 'out', hidden: true});
    this.repl = h('div', {class: 'repl', hidden: true});
    this.foot = h('div', {class: 'foot'}, this.out, this.repl);
    this.wrap = h('div', {class: 'cell cell--code', 'data-id': id, 'data-cell': id, 'data-kind': o.kind, tabindex: '-1', role: 'group', 'aria-label': this.draft ? 'New cell' : fullName(id)},
      h('div', {class: 'bar'}), this.prompt, h('div', {class: 'body'}, this.who, this.input, this.foot), this.tools);
    this.view = makeView({
      parent: this.input, readOnly: snapshot, text: this.base.statement + this.base.body, label: this.draft ? 'New cell' : fullName(id),
      nameAt: (t, a, b) => {
        const o = this.o, ref = o.refs && t === o.statement + o.body && o.refs.find(r => r.start === a && r.end === b);
        const x = ref ? ref.object : nameAt(t, a, b);
        return x === this.id ? null : x;
      },
      isHint: r => this.hintRanges().some(q => q.from <= r.from && r.to <= q.to),
      describe: peek, complete: completions,
      keys: snapshot ? [] : [
        {key: 'Shift-Enter', run: () => { this.run(); step(this.id, 1, true); return true; }},
        {key: 'Mod-Enter', run: () => { this.run(); return true; }},
        {key: 'Escape', run: v => { if (completing(v)) return false; this.wrap.classList.remove('editing'); this.wrap.focus({preventScroll: true}); return true; }},
        {key: 'ArrowUp', run: v => this.leave(v, -1)}, {key: 'ArrowDown', run: v => this.leave(v, 1)},
        {key: 'Mod-Shift-/', run: () => { this.askHere(); return true; }},
        {key: 'Mod-i', run: () => { if (!this.o.body || !['function', 'lemma'].includes(this.o.kind)) return false; this.assertHere(); return true; }},
      ],
      margins: () => ({top: $('#top').offsetHeight + 4, bottom: this.foot ? this.covered() : 0}),
      onChange: () => this.changed(), onMove: () => { if (active === this.id) this.showRepl(); },
      onFocus: () => { activate(this.id, true); }, onBlur: () => { this.wrap.classList.remove('editing'); this.send().then(() => this.sync()); },
    });
    this.view.contentDOM.addEventListener('mousedown', e => this.down(e));
    this.view.contentDOM.addEventListener('contextmenu', e => this.ask(e));
    this.view.contentDOM.addEventListener('click', e => this.click(e));
    this.facts(); this.foldHints(); this.paint();
    if (o.claims?.length) {
      this.claims = o.claims.map(c => ({...c, epoch: c.stale ? -1 : this.epoch}));
      this.showRepl();
    }
  }

  get o() { return obj(this.id) || {id: this.id, name: '', kind: 'draft', statement: this.draft?.text || '', body: '', hints: [], clauses: [], uses: [], calls: [], used_by: [], assumes: []}; }
  get text() { return this.view.state.doc.toString(); }
  get focused() { return this.view.hasFocus; }
  dirty() { return !this.draft && this.text !== this.base.statement + this.base.body; }
  spot(a, b) { return new Spot(this.view, a, b); }
  line(at) { const l = this.view.state.doc.lineAt(Math.min(at, this.view.state.doc.length)); return this.spot(l.from, l.to); }
  clause(key) { const c = clausesOf(this.view).find(c => c.key === key); return c ? this.spot(c.from, c.to) : null; }

  buttons() {
    const b = (title, icon, run) => { const e = h('button', {class: 'tool', type: 'button', title, 'aria-label': title, tabindex: '-1', onclick: ev => { ev.stopPropagation(); run(); }}); e.innerHTML = icon; return e; };
    if (snapshot) return [b('Dependencies and assumptions', ICON.ask, () => this.askHere())];
    const body = !this.draft && this.o.body && ['function', 'lemma'].includes(this.o.kind);
    return [b('Run  ⇧⏎', ICON.run, () => this.run()), ...(body ? [b(`Assert at the cursor  ${MAC ? '⌘' : 'Ctrl+'}I`, ICON.assert, () => this.assertHere())] : []), ...(this.draft ? [] : [b('Dependencies and questions', ICON.ask, () => this.askHere())]), b('Add a cell below', ICON.add, () => addBelow(this.id)), b('Delete this cell', ICON.remove, () => removeCell(this.id))];
  }

  // The text of the hints, as ranges, when the text is the server's.
  hintRanges() {
    const o = this.o, S = o.statement;
    if (this.text !== S + o.body) return [];
    return mergeHints(o.hints).map(([a, b]) => {
      const t = o.body.slice(a, b), lead = t.match(/^\s*/)[0].length, tail = t.match(/\s*$/)[0].length;
      return {from: S.length + a + lead, to: S.length + b - tail, text: t.trim()};
    }).filter(r => r.to > r.from);
  }
  foldHints() {
    const there = foldsIn(this.view), bad = this.bad();
    fold(this.view, this.hintRanges().filter(r => !this.opened.has(r.text) && !there.some(f => f.from === r.from && f.to === r.to) && !bad.some(b => b.from < r.to && b.to > r.from)));
  }
  // What Verus rejects, as ranges of this text.
  bad() {
    const o = this.o, full = o.statement + o.body;
    if (this.text !== full || !BAD.has(live.states[this.id])) return [];
    return (live.messages[this.id] || []).map(m => {
      const c = m.clause && o.clauses.find(c => c.key === m.clause), r = c ? [c.start, c.end] : findLine(full, m.line);
      return r && {from: r[0], to: r[1], text: c?.words ? `${c.words}: ${m.text || 'counterexample found'}` : m.text};
    }).filter(Boolean);
  }
  // The body as one fold, for a view that shows only what an item states.
  foldBody(on) {
    const o = this.o, S = o.statement.length;
    if (!!this.bodyFolded === on || !o.body || !['function', 'lemma'].includes(o.kind) || this.text !== o.statement + o.body) { if (!on) this.bodyFolded = false; return; }
    const a = S + o.body.indexOf('{') + 1, b = S + o.body.lastIndexOf('}');
    if (b <= a) return;
    if (on) { fold(this.view, [{from: a, to: b}]); this.bodyFolded = true; }
    else { unfold(this.view, [{from: a, to: b}], true); this.bodyFolded = false; this.foldHints(); }
  }
  facts() {
    const o = this.o;
    const same = this.text === o.statement + o.body;
    if (same) tellFacts(this.view, o.clauses);
    tellUnneeded(this.view, same && !this.draft ? (o.removable || []).map(([a, b]) => ({from: o.statement.length + a, to: o.statement.length + b})) : []);
    this.marks = this.markKey();
    const bad = this.bad();
    unfold(this.view, bad);
    tellProblems(this.view, bad);
  }
  markKey() { return JSON.stringify([live.states[this.id], live.messages[this.id] || null, this.o.clauses, this.o.removable || null, this.text === this.o.statement + this.o.body]); }

  // Running a cell sends what was typed. Typing sends itself after a second, so this only saves the wait.
  run() {
    if (!this.draft) return this.send();
    const text = this.text.trim();
    if (!text || this.running) return;
    this.running = true; this.error = ''; this.paint();
    return api('/api/add', {after: this.draft.after, text, by: me || 'page'}).then(r => {
      const on = active === this.id;
      drafts.delete(this.id); keepDrafts(); eds.delete(this.id); this.wrap.remove(); this.view.destroy();
      return refresh().then(() => { if (on && r.added[0]) activate(r.added[0]); });
    }).catch(x => { this.running = false; this.error = x.message; this.paint(); });
  }
  changed() {
    if (this.draft) { this.draft.text = this.text; keepDrafts(); this.error = ''; this.paint(); return; }
    clearTimeout(this.timer);
    this.timer = setTimeout(() => this.send(), 1000);
    if (sel && (sel.p || sel.c)) dismiss();
    refreshGreen();
  }
  send() {
    clearTimeout(this.timer);
    if (this.draft) return this.queue;
    this.queue = this.queue.then(async () => {
      const text = this.text, S = this.base.statement, B = this.base.body;
      if (text === S + B) return;
      const next = split(S, B, text);
      this.base = next;
      this.error = '';
      for (const field of ['statement', 'body']) {
        if (field === 'body' && !B && !next.body) continue;
        if (next[field] === (field === 'statement' ? S : B)) continue;
        try {
          const r = await api('/api/edit', {object: this.id, field, text: next[field], by: me || 'page'});
          this.sentVersion = Math.max(this.sentVersion, r.version || 0);
        } catch (err) { this.error = err.message; }
      }
      refreshGreen();
    });
    return this.queue;
  }
  // A newer version from the server. Text someone has typed and not sent is never touched.
  sync() {
    if (this.draft || !obj(this.id) || doc.version < this.sentVersion) return;
    const o = this.o, server = o.statement + o.body;
    if (this.focused && this.dirty()) return this.paint();
    if (this.text !== server) {
      takeText(this.view, server); measureSoon(this);
    }
    this.base = {statement: o.statement, body: o.body};
    if (this.markKey() !== this.marks) { this.facts(); if (!this.focused) this.foldHints(); }
    this.paint();
  }

  // The state in the prompt, the green, who is here, and the output.
  paint() {
    const s = this.draft ? (this.running ? 'recheck' : this.error ? 'failed' : 'draft') : stateOf(this.id) || '', [sign, words] = SIGNS[s] || (s === 'draft' ? [' ', 'Not run'] : []);
    this.wrap.dataset.state = s;
    if (s === 'recheck' && this.lastState !== 'recheck') { this.epoch++; if (this.claims.length && this.list_) queueMicrotask(() => { if (active === this.id) this.showRepl(); }); }
    this.lastState = s;
    // What Verus last accepted for this cell. While the text in the editor differs from it, the lines that differ are marked.
    if (!this.draft) {
      const server = this.o.statement + this.o.body;
      const past = this.o.verified;
      if (SETTLED.has(live.states[this.id] ?? 'none') && !stale.has(this.id) && live.compiles && this.text === server) this.verified = server;
      else if (past && !stale.has(this.id)) this.verified = past.statement + past.body;
      tellVerified(this.view, this.verified);
    }
    const far = this.draft ? {changed: 0, removed: 0} : differs(this.view);
    const key = JSON.stringify([s, words]);
    if (key !== this.signKey) { this.signKey = key; this.prompt.replaceChildren(...(sign ? [h('span', {title: words, 'aria-label': words}, '[', h('b', {text: sign}), ']:')] : [])); }
    const w = live.working[this.id], wk = JSON.stringify(w || null);
    if (wk !== this.wk) { this.wk = wk; this.who.hidden = !w; this.wrap.classList.toggle('held', !!w); this.who.replaceChildren(...(w ? [h('b', {text: w.by}), ' ', w.doing, w.of > 1 ? ` · attempt ${w.attempt} of ${w.of}` : ''] : [])); }
    const mine = live.proposals.filter(p => p.object === this.id);
    const evidence = !this.draft && live.compiles && s !== 'recheck' && !this.dirty() && this.sentVersion <= doc.version ? this.o : null;
    const ok = JSON.stringify([s, this.error, live.messages[this.id] || null, this.o.assumes, mine.map(p => p.id), mine.length ? doc.version : 0, far, this.comparing && this.text, this.evOpen || null]);
    if (ok !== this.outKey || this.evidence !== evidence) {
      this.outKey = ok;
      this.evidence = evidence;
      // What Verus says comes first; how far the text is from the verified text comes under it; then what was run on this item.
      const parts = [...outputView(this, s), ...this.differsView(far), ...mine.map(proposalView), ...stripView(this, s, evidence)];
      this.out.replaceChildren(...parts);
      this.out.hidden = !parts.length;
      this.keepCaret();
    }
  }

  // How much of the window's foot the output takes, when it stands over the text.
  covered() { const f = this.foot.getBoundingClientRect(), t = this.input.getBoundingClientRect(); return f.width && t.bottom > f.top + 2 ? innerHeight - f.top : 0; }  // no box: the assertions stand beside the code
  // The text here against the text Verus last verified: how many lines differ, the two side by side on request, and the way back.
  differsView(far) {
    if (!far.changed && !far.removed) { this.comparing = false; return []; }
    const count = (n, one, many) => `${n} ${n === 1 ? one : many}`;
    const says = [far.changed && count(far.changed, 'line differs', 'lines differ'), far.removed && count(far.removed, 'line is removed', 'lines are removed')].filter(Boolean).join(' and ');
    const row = h('p', {class: 'differs'}, h('i', {'aria-hidden': 'true'}), `${says} from the text Verus last verified. `,
      h('button', {class: 'lk', type: 'button', text: this.comparing ? 'Hide the verified text' : 'Compare', onclick: () => { this.comparing = !this.comparing; this.outKey = null; this.paint(); }}), ' ',
      h('button', {class: 'lk', type: 'button', text: 'Restore the verified text', onclick: () => this.restore()}));
    if (!this.comparing) return [row];
    return [row, h('pre', {class: 'prop__diff differs__diff'}, lineDiff(this.verified.split('\n'), this.text.split('\n')).map(([k, l]) => h('span', {class: k === '-' ? 'del' : 'add', text: (k === '-' ? '− ' : '+ ') + l + '\n'})))];
  }
  // Only the part that differs is replaced, so folds and the cursor elsewhere stay as they are.
  restore() {
    const t = this.text, v = this.verified;
    let a = 0, b = 0;
    while (a < t.length && a < v.length && t[a] === v[a]) a++;
    while (b < t.length - a && b < v.length - a && t[t.length - 1 - b] === v[v.length - 1 - b]) b++;
    this.view.dispatch({changes: {from: a, to: t.length - b, insert: v.slice(a, v.length - b)}});
    this.view.focus();
  }
  // A range Verus verifies the item without, as a place in this text. It takes its whole lines when nothing else stands on them.
  unneeded(a, b) {
    const S = this.base.statement.length, d = this.view.state.doc;
    let from = S + a, to = Math.min(d.length, S + b);
    const l1 = d.lineAt(from), l2 = d.lineAt(to);
    if (!d.sliceString(l1.from, from).trim() && !d.sliceString(to, l2.to).trim()) { from = l1.from; to = Math.min(d.length, l2.to + 1); }
    return {from, to};
  }
  showRange(a, b) {
    const r = this.unneeded(a, b);
    unfold(this.view, [r]);
    this.view.dispatch({selection: {anchor: this.base.statement.length + a, head: Math.min(this.view.state.doc.length, this.base.statement.length + b)}, scrollIntoView: true});
    this.view.focus();
  }
  // Deleting is an edit like any other: Verus reads the new text, and the verified text stays one click away.
  deleteRange(a, b) {
    const r = this.unneeded(a, b);
    unfold(this.view, [r]);
    this.view.dispatch({changes: r, selection: {anchor: r.from}, scrollIntoView: true});
    this.view.focus();
  }
  // An answer that arrives while someone types never hides the line they are on.
  keepCaret() {
    if (this.focused) requestAnimationFrame(() => {
      const c = this.view.coordsAtPos(this.view.state.selection.main.head), top = this.foot.getBoundingClientRect().top;
      if (c && this.covered() && c.bottom > top - 6) scrollBy({top: c.bottom - top + 24, behavior: 'instant'});
    });
  }

  // ---- The question at the cursor: Verus's answer about this point of the body, on a copy ----

  // After which statement the cursor stands, or null outside a body.
  place() {
    const o = this.o, at = this.view.state.selection.main.head;
    if (this.draft || !o.body || !['function', 'lemma'].includes(o.kind)) return null;
    const S = this.base.statement.length, x = Math.min(at - S, this.text.trimEnd().length - S - 1);
    if (x < 1) return null;
    const before = this.text.slice(S, S + x), k = Math.max(before.lastIndexOf(';'), before.lastIndexOf('{'), before.lastIndexOf('}'));
    const line = before.slice(0, k + 1).split('\n').pop().trim();
    const lines = before.slice(0, k + 1).split('\n').map(l => l.trim()).filter(l => l.length > 1);
    return {x, after: k <= 0 ? '' : line.length > 1 ? line : lines.length ? `${lines[lines.length - 1]} … ${line}` : line};
  }
  showRepl() {
    if (snapshot) return;
    const on = active === this.id && this.wrap.classList.contains('editing') || this.repl.contains(document.activeElement);
    const p = on || this.claims.length ? this.place() : null;
    if (!p && !this.repl.contains(document.activeElement)) { this.repl.hidden = !this.claims.length; if (!this.claims.length) return; }
    if (!this.ask_) {
      this.ask_ = h('input', {class: 'repl__in', 'aria-label': 'Boolean expression to assert at this point', placeholder: 'boolean expression', spellcheck: 'false', autocomplete: 'off'});
      this.ask_.addEventListener('keydown', e => {
        if (e.key === 'Enter' && e.shiftKey) { e.preventDefault(); this.evaluate(); }
        else if (e.key === 'Enter') this.claim();
        if (e.key === 'Escape') { e.stopPropagation(); this.view.focus(); }
        // Up and down bring back earlier assertions, as a shell does.
        if ((e.key === 'ArrowUp' || e.key === 'ArrowDown') && this.claims.length) {
          e.preventDefault();
          const said = [...new Set(this.claims.map(c => c.claim))];
          this.back_ = Math.max(-1, Math.min(said.length - 1, (this.back_ ?? -1) + (e.key === 'ArrowUp' ? 1 : -1)));
          this.ask_.value = this.back_ < 0 ? '' : said[said.length - 1 - this.back_];
        }
      });
      this.after_ = h('code', {class: 'repl__after'});
      this.list_ = h('div', {class: 'repl__list'});
      // Verus's own proof strategies for one assertion.
      this.how_ = h('select', {class: 'repl__how', 'aria-label': 'Solver mode for this assertion', title: 'Solver mode for this assertion'}, h('option', {value: '', text: 'default mode'}), ...['bit_vector', 'nonlinear_arith', 'compute'].map(k => h('option', {value: k, text: `by (${k})`})));
      this.row_ = h('div', {class: 'repl__row'}, h('code', {class: 'repl__by', text: 'assert('}), this.ask_, h('code', {class: 'repl__by', text: ')'}), this.how_);
      this.note_ = h('p', {class: 'repl__note'}, 'Enter: Verus checks ', h('code', {text: 'assert(e)'}), ' and ', h('code', {text: 'assert(!(e))'}), ' at the cursor, on a copy of the exported file. ', h('kbd', {text: '⇧⏎'}), ' evaluates a closed term ', h('code', {text: 'by (compute_only)'}), '. The notebook keeps your assertions.');
      this.ctx_ = h('details', {class: 'ctx'});
      this.ctx_.addEventListener('toggle', () => { if (!WIDE.matches) this.ctxOpen = this.ctx_.open; });
      this.repl.append(this.after_, this.ctx_, this.list_, this.row_, this.note_);
      // A press on the pane leaves the cursor in the code, so the pane stays about that point.
      this.repl.addEventListener('mousedown', e => { if (!e.target.closest('input, select, summary')) e.preventDefault(); });
    }
    if (p) { this.at = p.x; this.after_.textContent = p.after ? `after ${p.after}` : 'at the start of the body'; this.said_ = p.after; }
    this.row_.hidden = !on || !p && !this.repl.contains(document.activeElement);
    this.after_.hidden = this.ctx_.hidden = this.row_.hidden;
    this.note_.hidden = this.row_.hidden || this.claims.length > 0;
    this.repl.hidden = this.row_.hidden && !this.claims.length;
    if (p && !this.row_.hidden) this.loadContext(p.x);
    if (this.ctx_.open !== (WIDE.matches || !!this.ctxOpen)) this.ctx_.open = WIDE.matches || !!this.ctxOpen;
    const key = JSON.stringify([this.claims, this.epoch]);
    if (key !== this.claimKey) {
      this.claimKey = key;
      // An answer is about the text it was asked of. Once this item or a dependency is edited, the answer stays and says so.
      this.list_.replaceChildren(...this.claims.map(it => {
        const old = !it.pending && it.epoch !== this.epoch;
        const again = () => { this.assertHere(); this.ask_.value = it.claim; this.ask_.focus(); };
        if (it.value != null || it.term) return h('div', {class: 'held-claim term' + (it.pending ? ' wait' : it.error ? ' err' : '')},
          h('code', {class: 'held-claim__said', text: it.claim}),
          h('p', {}, ...(it.pending ? ['Running Verus'] : it.error ? [it.error] : ['= ', h('code', {text: it.value}), it.by ? ` by (${it.by})` : ''])));
        return h('div', {class: 'held-claim ' + (it.pending ? 'wait' : old ? 'old' : it.error ? 'err' : it.answer)},
          h('code', {class: 'held-claim__said', text: assertion(it)}),
          h('p', {}, ...(it.pending ? ['Running Verus'] : it.error ? [it.error] : (HOLDS[it.answer] || (() => [it.answer]))(it.after)), ...(old ? [', in the text before the last edit'] : []), it.message ? ` · ${it.message}` : null),
          old ? h('button', {class: 'lk', type: 'button', text: 'Assert again', title: 'Put this expression back in the box, to assert it at the cursor in the present text', onclick: again})
            : it.answer === 'true' && it.at != null ? h('button', {class: 'lk', type: 'button', text: 'Insert', title: `Insert ${assertion(it)}; into the body at this point`, onclick: () => this.insert(it)}) : null);
      }));
      this.list_.scrollTop = this.list_.scrollHeight;  // the newest answer is the one in sight
    }
  }
  async claim() {
    const said = this.ask_.value.trim();
    if (!said) return;
    if (this.dirty()) await this.send();
    const it = {claim: said, pending: true, after: this.said_, epoch: this.epoch}, text = this.text;
    this.claims.push(it); this.ask_.value = ''; this.back_ = -1; this.showRepl();
    try { const r = await api('/api/holds', {object: this.id, at: this.at, claim: said, person: me || 'reader', ...(this.how_.value ? {by: this.how_.value} : {})}); Object.assign(it, {answer: r.answer, message: r.message, at: r.at, strategy: r.strategy, after: r.after?.length > 1 && it.after ? r.after : it.after}); }
    catch (x) { it.error = x.message; }
    it.pending = false;
    if (this.text !== text) it.epoch = -1;  // typed on while Verus ran: the answer is already about an earlier text
    this.showRepl();
  }
  // A closed term, evaluated by Verus's interpreter. It asks nothing about the cursor, so an edit does not make it old.
  async evaluate() {
    const said = this.ask_.value.trim();
    if (!said) return;
    const it = {claim: said, term: true, pending: true};
    this.claims.push(it); this.ask_.value = ''; this.back_ = -1; this.showRepl();
    try { const r = await api('/api/eval', {expr: said}); Object.assign(it, {value: String(r.value), by: r.by}); }
    catch (x) { it.error = x.message; }
    it.pending = false;
    this.showRepl();
  }
  // What stands before the cursor: the bindings in scope and the facts the source states by then, from the store's reading of
  // the verified text. Under them, what the item must still establish: its ensures clauses, each with Verus's result.
  loadContext(x) {
    if (this.dirty() || this.sentVersion > doc.version) { this.ctx_.classList.add('old'); return; }
    const key = `${doc.version}:${x}`;
    if (this.ctxKey === key) return;
    this.ctxKey = key;
    clearTimeout(this.ctxTimer);
    this.ctxTimer = setTimeout(async () => {
      if (this.ctxCache.size > 300) this.ctxCache.clear();
      if (!this.ctxCache.has(key)) this.ctxCache.set(key, api('/api/context', {object: this.id, at: x}).catch(e => ({error: e.message})));
      const c = await this.ctxCache.get(key);
      if (this.ctxKey === key) this.drawContext(c);
    }, this.ctxCache.has(key) ? 0 : 140);
  }
  drawContext(c) {
    const o = this.o, el = this.ctx_;
    el.classList.remove('old');
    if (c.error) { el.replaceChildren(h('summary', {text: 'Proof context'}), h('p', {class: 'quiet', text: c.error})); return; }
    const code = t => h('code', {}, tokens(t).map(k => { const w = t.slice(k.a, k.b); return k.c && k.c !== 'ws' && k.c !== 'id' ? h('span', {class: k.c, text: w}) : w; }));
    const binds = c.bindings || [], seen = new Set();
    const facts = (c.facts || []).filter(f => { const k = f.from + '|' + f.text; return !seen.has(k) && seen.add(k); });
    const goals = o.clauses.filter(k => k.role === 'ensures');
    const settled = OK.has(stateOf(this.id));
    const count = (n, one) => `${n} ${one}${n === 1 ? '' : 's'}`;
    const from = f => {
      const m = /^(.*?) of (.*)$/.exec(f.from), other = f.object && f.object !== this.id && obj(f.object);
      return other ? [m ? m[1] + ' of ' : f.from + ' ', nameLink(f.object, listName(f.object))] : [f.from];
    };
    el.replaceChildren(
      h('summary', {text: `Proof context: ${count(binds.length, 'binding')}, ${count(facts.length, 'fact')}${goals.length ? `, ${goals.length} ensures` : ''}`}),
      binds.length ? h('p', {class: 'ctx__h', text: 'Bindings'}) : null,
      h('ul', {class: 'ctx__binds'}, binds.map(b => h('li', {}, b.mode && b.mode !== 'exec' ? h('span', {class: 'ctx__mode', text: b.mode}) : null, h('code', {class: 'ctx__name', text: b.name}), h('span', {class: 'ctx__colon', text: ':'}), code(b.type || '')))),
      h('p', {class: 'ctx__h', title: 'Read from the source of the verified text: requires clauses, the ensures clauses of the calls made, branch conditions, loop invariants and assertions that stand before the cursor. Verus does not report the solver\u2019s own context.'}, 'Facts', h('span', {text: facts.length ? ' stated in the source before this point' : ' · none stated in the source before this point'})),
      // Facts from one source stand under its name: the requires clauses, then each call in the order it is made.
      h('div', {class: 'ctx__facts'}, facts.flatMap((f, i) => [
        !i || facts[i - 1].from !== f.from ? h('p', {class: 'ctx__src'}, ...from(f)) : null,
        h('button', {class: 'ctx__fact', type: 'button', title: 'Put this expression in the assertion box', onclick: () => { this.ask_.value = f.text; this.ask_.focus(); }}, code(f.text))])),
      goals.length ? h('p', {class: 'ctx__h'}, h('code', {text: 'ensures'}), h('span', {text: ' · the postconditions, checked at each return'})) : null,
      h('ul', {class: 'ctx__goals'}, goals.map(k => {
        const v = settled ? k.verus : null;
        return h('li', {'data-verus': v || ''}, h('button', {class: 'ctx__goal', type: 'button', title: 'Show this clause', onclick: () => { choose({o: this.id, c: k.key}, null, 'replace'); settle(() => { const r = rectsOf(clauseSpot(this.id, k.key))[0]; return r && (r.top < $('#top').offsetHeight + 40 || r.bottom > innerHeight - 40) ? r.top - innerHeight / 3 : 0; }); }},
          h('i', {'aria-hidden': 'true', title: v === 'verified' ? 'Verus verified this clause' : v || 'No result for this clause'}), h('code', {text: k.key}), k.words ? h('span', {text: k.words}) : code(clauseText(this.id, k))));
      })));
    el.open = WIDE.matches || !!this.ctxOpen;
  }
  // A verified assertion becomes a line of the body, after the statement it was asserted after and at that statement's indent.
  insert(it) {
    const at = this.base.statement.length + it.at, line = this.view.state.doc.lineAt(Math.max(0, at - 1));
    const lead = line.text.match(/^\s*/)[0] + (/\{\s*$/.test(this.text.slice(line.from, at)) ? '    ' : '');
    const text = `\n${lead}${assertion(it)};`;
    this.view.dispatch({changes: {from: at, insert: text}, selection: {anchor: at + text.length}, scrollIntoView: true});
    this.view.focus();
  }

  // ---- Pointer and keys ----

  down(e) {
    if (e.button === 0 && e.metaKey) { const nm = e.target.closest('[data-obj]'); if (nm) { e.preventDefault(); e.stopPropagation(); goTo(nm.dataset.obj, this.id); } }
  }
  click(e) {
    if (e.ctrlKey || e.metaKey) return;
    const cl = e.target.closest('[data-clause]');
    if (cl && phrasesFor(this.id, cl.dataset.clause).length) choose({o: this.id, c: cl.dataset.clause}, null, 'replace');
    else if (sel) dismiss();
  }
  ask(e) {
    e.preventDefault();
    const nm = e.target.closest('[data-obj]'), cl = e.target.closest('[data-clause]');
    const at = this.view.posAtCoords({x: e.clientX, y: e.clientY}, false);
    choose(nm ? {o: nm.dataset.obj, ask: true} : cl ? {o: this.id, c: cl.dataset.clause, ask: true} : {o: this.id, ask: true}, this.line(at));
  }
  // Puts the cursor in the body, opened, with the assertion row ready for typing.
  assertHere() {
    const S = this.base.statement.length, at = this.view.state.selection.main.head;
    if (!this.focused || at <= S) { unfold(this.view, [{from: S, to: this.text.length}]); const first = this.text.indexOf('\n', S + this.o.body.indexOf('{')) + 1; this.view.dispatch({selection: {anchor: this.view.state.doc.lineAt(Math.max(first, S + 1)).to}, scrollIntoView: true}); }
    this.view.focus(); activate(this.id, true); this.showRepl();
    requestAnimationFrame(() => this.ask_?.focus());
  }
  askHere() { choose({o: this.id, ask: true}, this.line(this.focused ? this.view.state.selection.main.head : 0)); }
  // The arrow keys run on from cell to cell, as in Jupyter.
  leave(v, by) {
    const s = v.state.selection.main;
    if (!s.empty || completing(v)) return false;
    const next = v.moveVertically(s, by > 0);
    if (next.head !== s.head && v.state.doc.lineAt(next.head).number !== v.state.doc.lineAt(s.head).number || v.coordsAtPos(next.head)?.top !== v.coordsAtPos(s.head)?.top) return false;
    return step(this.id, by, true, true);
  }
}

// What is under a cell. Nothing for a definition or a plain proof: the prompt has said it.
const assertion = it => `assert(${it.claim})` + (it.strategy ? ` by (${it.strategy})` : '');
function outputView(ed, s) {
  const id = ed.id, out = [];
  if (ed.error) out.push(h('p', {class: 'no', text: ed.error}));
  if (FAILING.has(s)) out.push(...failures(id).map(m => failureView(id, m)));
  else if (s === 'hollow') out.push(...messagesView(id));
  else if (s === 'recheck') { const t = !stale.has(id) && live.messages[id]?.[0]?.text; if (t) out.push(h('p', {class: 'no', text: t})); }
  else if (s === 'assumed' || s === 'blocked' || !s && ed.o.trusted) out.push(h('p', {class: 'quiet'}, ...stateView(id)));
  return out;
}
const WIDE = matchMedia('(min-width: 1500px)');   // the proof context stands beside the code from this width
// Verus's own cost figures for an item.
function costText(o) {
  const c = o.cost;
  if (!c?.rlimit) return '';
  const t = c.micros / 1e6;
  return `${t < 0.1 ? t.toFixed(3) : t < 10 ? t.toFixed(2) : t.toFixed(1)} s · rlimit ${c.rlimit.toLocaleString('en-GB')}`;
}
// Code that is read and not edited, in the editor's colours.
function codeView(text) {
  return h('pre', {class: 'n-code'}, tokens(text).map(t => { const w = text.slice(t.a, t.b); return t.c && t.c !== 'ws' && t.c !== 'id' ? h('span', {class: t.c, text: w}) : w; }));
}

// One line under a cell: what was run on this item and what came back. A segment opens its detail under the line, one at a
// time. The expansion and the evidence belong to the checked text only, so an edit takes them away until Verus has read it.
function stripView(ed, s, o) {
  const segs = [];
  const seg = (key, label, body, evidence = true) => segs.push({key, label, body, evidence});
  const list = items => h('ul', {class: 'n-list'}, items.map(item => h('li', {}, item)));
  const n = (k, one, many = one + 's') => `${k} ${k === 1 ? one : many}`;
  if (s === 'assumes') seg('trust', [modulo(ed.o)], () => trustView(ed.id), false);
  if (o) {
    if (o.expanded) seg('macro', [h('code', {text: 'property!'}), ' as Verus reads it'], () => [codeView(o.expanded.fn + '\n\n' + o.expanded.module)]);
    const test = o.tested;
    if (test) {
      const k = test.counterexamples, published = o.kind === 'assumption' ? ' of the published ' + shortName(o.id) : '';
      seg('tested', [`${k ? n(k, 'counterexample') : 'No counterexample'} in ${test.runs.toLocaleString('en-GB')} runs${published}`],
        () => [h('p', {class: 'quiet', text: `Property test on concrete inputs · ${rel(test.at)}${(test.changes || []).length ? ' · run on the published code with these changes' : ''}`}), list((test.changes || []).map(change => prose(change)))]);
    }
    if (o.test_error) seg('test-error', ['Property test incomplete'], () => [h('p', {text: o.test_error})]);
    if (o.kats?.length) {
      const passed = o.kats.filter(k => k.ok).length;
      seg('kats', [`${passed} of ${o.kats.length} known-answer tests match`], () => [h('table', {class: 'ev__table'},
        h('thead', {}, h('tr', {}, ...['Test', 'Message', 'Message digest', 'Evaluated', 'Source'].map(t => h('th', {scope: 'col', text: t})))),
        h('tbody', {}, o.kats.map(k => h('tr', {class: k.ok ? '' : 'bad'},
          h('th', {scope: 'row', text: k.name}),
          h('td', {}, h('code', {text: JSON.stringify(k.message)})),
          h('td', {}, h('code', {text: k.digest}), !k.ok ? h('code', {class: 'no', text: k.error || 'Computed ' + k.actual}) : null),
          h('td', {text: `${k.ok ? 'matched' : 'failed'} ${k.by}`}),
          h('td', {}, /^https:\/\//.test(k.source) ? h('a', {href: k.source, target: '_blank', rel: 'noopener', text: 'NIST example'}) : k.source)))))]);
    }
    const bugs = (doc.mutants || []).filter(m => m.object === o.id);
    const clauses = o.clauses.filter(c => c.rejects && (c.rejects.length || c.role === 'ensures'));
    if (bugs.length || clauses.some(c => c.rejects.length)) {
      const rejected = bugs.filter(m => m.verus === 'rejected').length;
      const label = bugs.length ? `Verus rejected ${rejected} of ${n(bugs.length, 'planted bug')}` : 'Planted bugs these clauses reject';
      const cases = [...bugs].sort((a, b) => Number(b.verus === 'accepted') - Number(a.verus === 'accepted'));
      seg('bugs', [label], () => [
        ...cases.map(m => {
          const failed = m.failed?.filter(f => f.clause).map(f => f.name + ' · ' + f.clause) || [];
          const why = failed.length ? failed.join(', ') : m.reason;
          return h('div', {class: 'ev__bug' + (m.verus === 'accepted' ? ' bad' : '')},
            h('p', {}, h('b', {text: m.verus}), ' · ', m.description, why && ' · ' + why),
            m.old != null && m.new != null ? h('pre', {class: 'prop__diff'}, lineDiff(m.old.split('\n'), m.new.split('\n')).map(([k, l]) => h('span', {class: k === '-' ? 'del' : 'add', text: (k === '-' ? '− ' : '+ ') + l.trim() + '\n'}))) : null);
        }),
        h('p', {class: 'quiet ev__sub', text: 'By ensures clause'}),
        list(clauses.map(c => [h('code', {text: c.key}), ' · ', c.rejects.length
          ? c.rejects.map(id => doc.mutants.find(m => m.id === id)?.description || id).join(', ')
          : 'No planted bug rejected by this clause.']))]);
    }
    const gaps = (o.findings || []).length, undecided = (o.undecided || []).length;
    if (gaps + undecided) seg('checks', [`Specification checks: ${[gaps && n(gaps, 'finding'), undecided && `${undecided} undecided`].filter(Boolean).join(', ')}`],
      () => [list([...(o.findings || []), ...(o.undecided || [])].map(f => [h('b', {text: f.kind}), ' · ', ...prose([f.clause, f.check, f.text].filter(Boolean).join(' · '))]))]);
    if (o.removable?.length && ed.text === o.statement + o.body) seg('unneeded', [`${n(o.removable.length, 'deletable proof range')}`], () => [
      h('p', {class: 'quiet', text: `Verus verifies ${shortName(o.id)} with any one of these ranges deleted. Each was checked alone; deleting several together needs another run.`}),
      ...o.removable.map(([a, b]) => h('div', {class: 'ev__range'},
        h('code', {text: o.body.slice(a, b).trim().replace(/\s*\n\s*/g, ' ').replace(/^(.{150}).+$/, '$1 …')}),
        h('button', {class: 'lk', type: 'button', text: 'Show', onclick: () => ed.showRange(a, b)}),
        snapshot ? null : h('button', {class: 'lk', type: 'button', text: 'Delete', title: 'Delete this range. Verus then verifies the new text.', onclick: () => ed.deleteRange(a, b)})))]);
  }
  if (!segs.length) return [];
  const cost = o ? costText(o) : '';
  if (!segs.some(x => x.key === ed.evOpen)) ed.evOpen = null;
  const open = segs.find(x => x.key === ed.evOpen);
  const toggle = key => { ed.evOpen = ed.evOpen === key ? null : key; ed.outKey = null; ed.paint(); frame(); };
  return [h('div', {class: 'ev'},
    h('div', {class: 'ev__row'}, segs.map(x => h('button', {class: 'ev__seg' + (x === open ? ' is-on' : ''), type: 'button', 'aria-expanded': x === open ? 'true' : 'false', 'data-seg': x.key, 'data-evidence': x.evidence ? x.key : null, onclick: () => toggle(x.key)}, ...x.label)),
      cost ? h('span', {class: 'ev__cost', text: cost, title: 'SMT time and resource count that Verus reported for this item (--time-expanded)'}) : null),
    open ? h('div', {class: 'ev__panel', 'data-seg': open.key, 'data-evidence': open.evidence ? open.key : null}, ...open.body()) : null)];
}
// Opens one segment of a cell's evidence line and goes to the cell.
function openEvidence(id, key) {
  const ed = eds.get(id);
  if (!ed) return;
  goTo(id);
  ed.evOpen = key; ed.outKey = null; ed.paint(); frame();
}

// Green goes from an edited object and from everything that uses it, at the first keystroke.
function refreshGreen() {
  stale = new Set();
  const mark = id => { if (stale.has(id)) return; stale.add(id); for (const u of obj(id)?.used_by || []) mark(u); };
  for (const ed of eds.values()) if (ed.dirty() || ed.sentVersion > doc.version) mark(ed.id);
  for (const ed of eds.values()) ed.paint();
  for (const e of $$('.ph')) e.classList.toggle('green', phraseGreen(obj(e.dataset.p)?.phrases[+e.dataset.n]));
  for (const e of $$('[data-state-of]')) e.replaceChildren(...stateView(e.dataset.stateOf));
  for (const e of $$('[data-st]')) e.dataset.state = stateOf(e.dataset.st) || '';
  if (view?.kind === 'reqs') paintReqs();
  paintToc(); paintTop(); paintEvidence();
}

// A phrase of the standard is green when everything proved about it is green. A phrase linked only to
// definitions (nothing is proved about them directly), or to nothing, stays grey.
function phraseGreen(f) {
  if (!f || f.to.some(t => ['assumed', 'not stated'].includes(t.relation) || !obj(t.object))) return false;
  const states = f.to.filter(t => t.object && obj(t.object)).map(t => stateOf(t.object) || '');
  const judged = states.filter(s => s);
  return judged.length > 0 && judged.every(s => OK.has(s));
}
// ---- Words for states ----------------------------------------------------------------------------------------------

function list(names) {
  return names.length < 2 ? names.join('') : names.slice(0, -1).join(', ') + ' and ' + names[names.length - 1];
}
const isTrusted = o => !!o && !!(o.trusted || o.kind === 'assumption' || o.gap);
// What a verified item assumes, including the definitions referenced by axiomatic specifications.
function modulo(o) {
  const gaps = o.assumes.filter(i => obj(i)?.gap).length, n = o.assumes.length - gaps, says = [];
  if (n) says.push(`${n} trusted item${n === 1 ? '' : 's'}`);
  if (gaps) says.push(`${gaps} item${gaps === 1 ? '' : 's'} with assume or admit`);
  return `Verified modulo ${says.join(' and ')}`;
}
// Which of Verus's ways of trusting an item this one uses.
function trusted(o) {
  if (o.gap) return live.messages[o.id]?.[0]?.text || 'Verus accepts assume and admit() without proof.';
  if (o.trusted === 'trusted closure') return 'A trusted specification uses this definition.';
  if (o.trusted === 'uninterp spec fn') return 'Verus gives this uninterpreted function no definition.';
  if (o.trusted === 'external_body type') return 'Verus does not check the representation of this type.';
  if (o.trusted === 'assume_specification' || /\bassume_specification\b/.test(o.statement)) return 'Verus assumes this specification for the library function.';
  if (/external_type_specification/.test(o.statement)) return 'Verus assumes this specification for the external type.';
  return 'Verus assumes the specification without verifying the function body.';
}
function stateOf(id) { return stale.has(id) ? 'recheck' : live.states[id]; }
function stateView(id) {
  const s = stateOf(id), o = obj(id);
  if (!o) return [];
  if (s === 'proved') return [h('span', {class: 'ok', text: 'Verified'})];
  if (s === 'assumes') return [h('span', {class: 'ok', text: modulo(o)})];
  if (s === 'assumed' || !s && o.trusted) return [trusted(o)];
  if (s === 'recheck') return [!stale.has(id) && live.messages[id]?.[0]?.text || (live.compiles ? 'Verifying' : 'Not verified: this version does not compile')];
  if (s === 'failed') return [h('span', {class: 'no', text: 'Verification failed'})];
  if (s === 'refuted') return [h('span', {class: 'no', text: VIOLATED})];
  if (s === 'hollow') return [h('span', {class: 'no', text: `Specification defect: ${list([...new Set((live.messages[id] || []).map(m => m.text))])}`})];
  if (s === 'blocked') {
    const bad = (live.messages[id] || [])[0]?.objects || [];
    const why = {refuted: 'has a counterexample in the published code', hollow: 'has a specification defect'}, out = ['Verified against the contracts of the functions it calls. '];
    const fails = bad.filter(b => !why[stateOf(b)]), trust = bad.filter(b => why[stateOf(b)]);
    if (fails.length) out.push(...joinNodes(fails.map(b => nameLink(b, shortName(b)))), fails.length > 1 ? ' do not verify.' : ' does not verify.', ' ');
    for (const b of trust) out.push('The specification of ', nameLink(b, shortName(b)), ` ${why[stateOf(b)]}. `);
    return out;
  }
  return [];
}
function rel(at) {
  const s = Date.now() / 1000 - at;
  if (s < 60) return 'just now';
  if (s < 3600) { const m = Math.round(s / 60); return `${m} minute${m === 1 ? '' : 's'} ago`; }
  if (s < 86400) { const m = Math.round(s / 3600); return `${m} hour${m === 1 ? '' : 's'} ago`; }
  return new Date(at * 1000).toLocaleDateString('en-GB', {day: 'numeric', month: 'short'});
}
// ---- The bar: what this is, what Verus is doing, and a way to anything by name --------------------------------------

let cut = false, verifierError = null;  // server connection and external verifier
function currentRun() {
  return doc.run?.version === doc.version && !doc.run.partial && !stale.size && !Object.values(live.states).includes('recheck') ? doc.run : null;
}
function paintTop() {
  const states = Object.keys(doc.objects).map(id => stateOf(id) || '').filter(Boolean), n = k => states.filter(s => k.includes(s)).length;
  const busy = n(['recheck']), COUNTS = [['failed', 'no', ['failed']], ['violated by the code', 'no', ['refuted']], ['with specification defects', 'no', ['hollow']], ['with unverified dependencies', '', ['blocked']]];
  const problem = busy && Object.keys(live.states).find(id => stateOf(id) === 'recheck' && !stale.has(id) && live.messages[id]?.[0]?.text);
  const run = currentRun();
  const result = run?.summary?.replace(/^verification results::\s*/, '');
  const words = cut ? 'Server disconnected' : verifierError ? 'Verus unavailable' : !live.compiles ? 'Does not compile' : problem ? 'No result from Verus' : busy ? `Verifying ${busy}` : result || 'Verus idle';
  const trustedCount = Object.values(doc.objects).filter(isTrusted).length;
  const root = rootOf(), held = Object.keys(live.working).filter(obj);
  const key = JSON.stringify([words, run?.id, COUNTS.map(c => n(c[2])), trustedCount, view, root, root && stateOf(root), root && obj(root).assumes.length, held.map(i => live.working[i].by)]);
  if (key === paintTop.key) return;
  paintTop.key = key;
  const jump = (count, words, cls, to) => count ? h('button', {class: 'count ' + cls, type: 'button', onclick: () => { const ids = order().filter(id => to.includes(stateOf(id))); goTo(ids[(ids.indexOf(active) + 1) % ids.length]); }, text: `${count} ${words}`}) : null;
  $('#top').classList.toggle('busy', !!busy && !cut && !verifierError); $('#top').classList.toggle('cut', cut || !!verifierError || !!problem || !live.compiles);
  // Where agents are working, one click away from anywhere.
  const agents = held.length ? h('button', {class: 'count held-count', type: 'button', onclick: () => goTo(held[(held.indexOf(active) + 1) % held.length])}, h('i', {'aria-hidden': 'true'}), `${list([...new Set(held.map(i => live.working[i].by))])} on ${held.length === 1 ? shortName(held[0]) : held.length + ' items'}`) : null;
  $('#counts').replaceChildren(...[agents, ...COUNTS.map(([words, cls, to]) => jump(n(to), words, cls, to))].filter(Boolean));
  $('#kernel').replaceChildren(...(snapshot ? [h('span', {class: 'run-label', text: 'Recorded run'}), h('span', {class: 'run-result', text: 'Recorded · ' + words})] : [words]), h('i', {'aria-hidden': 'true'}));
  const strict = run?.no_cheating;
  $('#kernel').title = [verifierError, run?.summary !== strict?.summary && run?.summary, strict && `verus --no-cheating · ${strict.error || strict.summary}`, `Version ${doc.version}. Open the run and the versions.`].filter(Boolean).join('\n');
  if (snapshot) $('#kernel').title = 'Recorded Verus run · ' + words;
  // The queries over the store that the page can show. The notebook is one of them.
  const tab = (v, label, count, title) => h('button', {class: 'view' + (JSON.stringify(v) === JSON.stringify(view) ? ' is-on' : ''), type: 'button', role: 'tab', 'aria-selected': JSON.stringify(v) === JSON.stringify(view) ? 'true' : 'false', title, onclick: () => setView(v)}, label, count != null ? h('span', {class: 'num', text: count}) : null);
  $('#views').replaceChildren(...[
    tab(null, 'Notebook', null, 'Every item in the store, in the order of the standard'),
    phrasesOf().length ? tab({kind: 'reqs'}, 'Requirements', phrasesOf().length, 'Each linked phrase of the standard, the clause or definition it is linked to, and the result Verus gives for that item') : null,
    root ? tab({kind: 'spec', of: root}, [h('span', {class: 'view__long', text: 'Specification of '}), h('span', {class: 'view__short', text: 'Spec of '}), h('code', {text: shortName(root)})], null, `${fullName(root)}, its specification dependencies and the items it takes on trust`) : null,
    trustedCount ? tab({kind: 'trusted'}, 'Trusted', trustedCount, 'Axiomatic specifications, trusted types and definitions, and uses of assume or admit') : null,
  ].filter(Boolean));
  // What is proved, and modulo what, in the bar.
  const st = root ? stateView(root) : [];
  $('#claim').replaceChildren(...(root ? [h('button', {class: 'claim', type: 'button', title: `Go to ${fullName(root)}`, onclick: () => goTo(root)}, h('code', {text: shortName(root)}), ' ', ...st.map(x => typeof x === 'string' ? x.toLowerCase() : (x.firstChild && (x.firstChild.nodeValue = x.firstChild.nodeValue.replace(/^./, c => c.toLowerCase())), x)))] : []));
  paintView();
}

// ---- Views: the page shows a query over the store. The notebook is every item in the standard's order. ------------------

// The item nothing else references and whose specification reaches the most: the top-level theorem. The store may name it itself.
function rootOf() {
  const root = Array.isArray(doc.root) ? doc.root[0] : doc.root;
  if (root && obj(root)) return root;
  if (rootOf.at === doc.version && obj(rootOf.id)) return rootOf.id;
  let best = null, size = -1;
  for (const [id, o] of Object.entries(doc.objects)) {
    if (o.kind !== 'function' || o.used_by?.length) continue;
    const k = specClosure(id).size + (o.assumes?.length || 0);
    if (k > size) { best = id; size = k; }
  }
  rootOf.at = doc.version; rootOf.id = best;
  return best;
}
// An item and everything its specification depends on, transitively. Bodies are not followed: they cannot change what it states.
function specClosure(id) {
  const seen = new Set([id]), todo = [id];
  while (todo.length) for (const u of obj(todo.pop())?.uses || []) if (obj(u) && !seen.has(u)) { seen.add(u); todo.push(u); }
  return seen;
}
function viewIds() {
  if (!view || !doc) return null;
  if (view.kind === 'spec' && obj(view.of)) return new Set([...specClosure(view.of), ...obj(view.of).assumes.filter(obj)]);
  if (view.kind === 'trusted') return new Set(Object.keys(doc.objects).filter(id => isTrusted(obj(id))));
  if (view.kind === 'reqs') return new Set();
  return null;
}
const linesOf = t => t ? t.replace(/\n+$/, '').split('\n').length : 0;
let hiddenKeys = new Set();
function paintView() {
  const ids = viewIds(), bar = $('#viewbar'), strict = currentRun()?.no_cheating;
  const key = JSON.stringify([view, doc.version, view?.kind === 'trusted' && strict, ids && [...ids], cells.map(c => c.key)]);
  if (key === paintView.key) return;
  paintView.key = key;
  hiddenKeys = new Set();
  // A text cell stays when a phrase in it is linked to an item on the page; a heading stays when anything under it does.
  let head = null, any = false;
  const close = () => { if (head) { const e = cellEl(head.key); if (e) e.hidden = !any; if (!any) hiddenKeys.add(head.key); } };
  for (const c of cells) {
    const e = cellEl(c.key);
    if (!e) continue;
    if (c.head || c.title) { close(); head = c; any = false; }
    let on = true;
    if (c.claim) { e.hidden = !!ids && !(view.kind === 'spec' && view.of === c.claim); if (e.hidden) hiddenKeys.add(c.key); continue; }
    if (ids) {
      if (c.code) on = !!c.draft || ids.has(c.code);
      else if (c.passages) {
        on = false;
        for (const p of c.passages) { const pe = $(`.passage[data-passage="${CSS.escape(p.id)}"]`, e), has = p.phrases.some(f => f.to.some(t => ids.has(t.object))); if (pe) pe.hidden = !has; on = on || has; }
      } else on = false;
    } else if (c.passages) for (const pe of $$('.passage[hidden]', e)) pe.hidden = false;
    if (c === head) { any = any || on; continue; }
    e.hidden = !on; if (!on) hiddenKeys.add(c.key); any = any || on;
  }
  close();
  for (const t of $$('#toc [data-go]')) t.parentNode.hidden = hiddenKeys.has(t.dataset.go);
  // In a specification view the body of the item is folded: it is not part of what the item states.
  for (const ed of eds.values()) ed.foldBody(view?.kind === 'spec' && !!ids?.has(ed.id));
  document.body.classList.toggle('in-view', !!ids);
  document.body.classList.toggle('in-reqs', view?.kind === 'reqs');
  $('#reqs').hidden = view?.kind !== 'reqs';
  if (view?.kind === 'reqs') paintReqs(); else $('#reqs').replaceChildren();
  if (!ids) bar.replaceChildren();
  else if (view.kind === 'reqs') {
    const ps = Object.values(doc.objects).filter(o => o.kind === 'passage'), root = rootOf(), cl = root ? obj(root).clauses : [];
    const linked = new Set(phrasesOf().flatMap(({f}) => f.to.filter(t => t.object === root && t.clause).map(t => t.clause)));
    const coverage = doc.coverage;
    bar.replaceChildren(h('p', {}, coverage ? `${coverage.linked} of ${coverage.requirements} requirements have trace links. ${coverage.assumed_requirements.length} rely on assumptions. ${coverage.unlinked_requirements.length} are unstated.` : 'Each linked phrase of the standard, its clause or definition, and the Verus result for that item.'),
      h('span', {class: 'viewbar__n', text: `${ps.filter(p => p.phrases.length).length}/${ps.length} sentences${cl.length ? ` · ${cl.filter(c => linked.has(c.key)).length}/${cl.length} ${shortName(root)} clauses and bindings` : ''} linked`}),
      h('button', {class: 'viewbar__x', type: 'button', onclick: () => setView(null), text: 'Whole notebook'}));
  }
  else {
    const all = Object.values(doc.objects).filter(o => o.kind !== 'passage'), shown = all.filter(o => ids.has(o.id));
    const total = all.reduce((k, o) => k + linesOf(o.statement + o.body), 0), read = shown.reduce((k, o) => k + linesOf(view.kind === 'spec' && ['function', 'lemma'].includes(o.kind) ? o.statement : o.statement + o.body), 0);
    const trusted = shown.filter(isTrusted).length;
    const parts = view.kind === 'spec'
      ? [h('code', {text: fullName(view.of)}), ' and its specification dependencies. ', trusted ? `${trusted} trusted item${trusted === 1 ? '' : 's'} in this view. ` : '', 'Function bodies and proofs are folded.']
      : [`${shown.filter(o => o.attrs?.includes('trusted')).length} of ${trusted} items carry `, h('code', {text: '#[verus::trusted]'}), '. ',
        ...(strict ? [h('code', {text: 'verus --no-cheating'}), ' · ', strict.error || strict.summary] : [])];
    bar.replaceChildren(h('p', {}, ...parts), h('span', {class: 'viewbar__n', text: `${shown.length} of ${all.length} items · ${read.toLocaleString('en-GB')} of ${total.toLocaleString('en-GB')} lines`}), h('button', {class: 'viewbar__x', type: 'button', onclick: () => setView(null), text: 'Whole notebook'}));
  }
  document.documentElement.style.setProperty('--top-h', $('#top').offsetHeight + 'px');
  fitMaths($('#doc')); frame();
}
// ---- Requirements: the standard, phrase by phrase, against what states it ---------------------------------------------

// Every linked phrase, in the order of the standard.
function phrasesOf() {
  if (phrasesOf.at === doc.version) return phrasesOf.all;
  const all = [];
  for (const id of doc.blocks) { const p = obj(id); if (p?.kind === 'passage') p.phrases.forEach((f, n) => { if (f.to.some(t => obj(t.object))) all.push({p, f, n}); }); }
  phrasesOf.at = doc.version; phrasesOf.all = all;
  return all;
}
// One word for a phrase, from the items it is linked to: the worst result among them.
const REQ = [
  ['fails', ids => ids.some(i => ['failed', 'refuted', 'hollow', 'blocked'].includes(stateOf(i)))],
  ['recheck', ids => ids.some(i => stateOf(i) === 'recheck')],
  ['assumed', ids => ids.some(i => stateOf(i) === 'assumed')],
  ['ok', ids => ids.some(i => OK.has(stateOf(i)))],
  ['none', () => true],
];
function reqOf(f) {
  const ids = f.to.map(t => t.object).filter(obj);
  return REQ.find(([kind, test]) => test(ids) || kind === 'assumed' && f.to.some(t => t.relation === 'assumed'))[0];
}
let reqOnly = null;  // the result the table is narrowed to, or null
function paintReqs() {
  const box = $('#reqs'), all = phrasesOf();
  const key = JSON.stringify([doc.version, reqOnly, all.map(({f}) => reqOf(f))]);
  if (key === paintReqs.key && box.firstChild) return;
  paintReqs.key = key;
  const count = k => all.filter(({f}) => reqOf(f) === k).length;
  const SAYS = {fails: 'linked to an item that does not verify', recheck: 'linked to an item Verus is verifying', assumed: 'assumed', ok: 'linked to verified items', none: 'linked to definitions only'};
  const filters = h('div', {class: 'reqs__filters', role: 'group', 'aria-label': 'Narrow by result'},
    h('button', {class: 'reqf' + (reqOnly ? '' : ' is-on'), type: 'button', onclick: () => { reqOnly = null; paintReqs(); }}, `${all.length} linked phrases`),
    ...REQ.filter(([k]) => count(k)).map(([k]) => h('button', {class: 'reqf' + (reqOnly === k ? ' is-on' : ''), type: 'button', 'data-req': k, onclick: () => { reqOnly = reqOnly === k ? null : k; paintReqs(); }}, h('i', {'aria-hidden': 'true'}), `${count(k)} ${SAYS[k]}`)));
  // Consecutive phrases of one section that are linked to the same things, in any order, share a row.
  const groups = [];
  for (const {p, f, n} of all) {
    const kind = reqOf(f);
    if (reqOnly && kind !== reqOnly) continue;
    const to = f.to.filter(t => obj(t.object)), same = JSON.stringify(to.map(t => [t.object, t.clause || '', t.relation].join(' ')).sort());
    const last = groups[groups.length - 1];
    if (last && last.section === p.section && last.same === same) last.said.push({p, n, f});
    else groups.push({section: p.section, heading: p.heading, same, to, kind, said: [{p, n, f}]});
  }
  const rows = [];
  let section = null;
  for (const g of groups) {
    if (g.section !== section) { section = g.section; rows.push(h('tr', {class: 'reqs__sec'}, h('th', {colspan: '3', scope: 'colgroup'}, h('span', {class: 'num', text: `§${g.section}`}), ' ', g.heading || ''))); }
    // One line group for each linked item, in the order the links were made: its name and relation on the left, what it states on the
    // right. The clauses of one item under one relation share the name. A clause is its sentence and its expression after the Verus
    // keyword; a whole item is its first doc paragraph, and its definition opens under that.
    const items = [];
    for (const t of g.to) {
      const c = t.clause && clauseOf(t.object, t.clause) || null, had = c && items.find(i => i.clause && i.object === t.object && i.relation === t.relation);
      if (had) had.links.push(c); else items.push({object: t.object, relation: t.relation, clause: !!c, links: [c]});
    }
    const target = it => {
      const id = it.object, o = obj(id), parts = fullName(id).split('::');
      const stated = it.links.map(c => {
        if (c) {
          const role = clauseRole(c), text = clauseText(id, c);
          return h('div', {class: 'reqt__st'}, c.words ? h('p', {class: 'reqt__words'}, ...prose(c.words)) : null,
            h('div', {class: 'reqt__code'}, text.startsWith(role + ' ') ? null : h('span', {class: 'reqt__kw', text: role}), exprView(text, id)));
        }
        const words = firstDocParagraph(id), whole = h('div', {class: 'reqt__whole', hidden: true});
        const more = h('button', {class: 'bx-more', type: 'button', 'aria-expanded': 'false', text: 'Show the definition', onclick: () => {
          whole.hidden = !whole.hidden;
          // Its doc comment is the sentence above, so the definition starts at its first line of code.
          if (!whole.hidden && !whole.firstChild) whole.append(h('div', {class: 'reqt__code'}, exprView(definitionText(id).replace(/^(?:[ \t]*\/\/\/.*\n)+/, ''), id)));
          more.textContent = whole.hidden ? 'Show the definition' : 'Hide the definition'; more.setAttribute('aria-expanded', String(!whole.hidden));
        }});
        // The way to the definition follows the sentence on its line.
        return h('div', {class: 'reqt__st'}, h('p', {class: 'reqt__words'}, ...(words ? [...prose(words), ' '] : []), more), whole);
      });
      return h('li', {class: 'reqt', 'data-st': id, 'data-state': stateOf(id) || ''},
        h('div', {class: 'reqt__head'},
          h('button', {class: 'lk mono', type: 'button', 'data-name': id}, parts.flatMap((s, i) => [...(s.length < 26 ? [h('span', {class: 'reqt__seg', text: s})] : s.split(/(?<=_)/).flatMap((w, j) => j ? [h('wbr'), w] : [w])), ...(i < parts.length - 1 ? ['::', h('wbr')] : [])])),
          h('span', {class: 'reqt__role', text: [it.relation, it.clause ? null : KIND(o)].filter(Boolean).join(' · ')})),
        h('div', {class: 'reqt__stated'}, stated));
    };
    // The result is the worst among the linked items Verus gives a result for. A definition has none.
    const judged = g.to.map(t => t.object).filter(i => stateOf(i));
    const worst = judged.length ? judged.reduce((a, b) => RANK.indexOf(stateOf(b)) < RANK.indexOf(stateOf(a)) ? b : a) : null;
    // A row of definitions has no result from Verus. It says so, or says that a trusted specification uses one of them.
    const held = worst ? null : g.to.map(t => t.object).find(i => obj(i).trusted);
    rows.push(h('tr', {class: 'req', 'data-req': g.kind},
      h('td', {class: 'req__said'}, g.said.map(({p, n, f}) => h('button', {class: 'req__phrase', type: 'button', title: 'Read this phrase in its sentence', onclick: () => openPhrase(p.id, n)}, f.text))),
      h('td', {class: 'req__to'}, h('ul', {}, items.map(target))),
      worst || held ? h('td', {class: 'req__state n-state' + (worst ? '' : ' req__state--none'), 'data-state-of': worst || held}, ...stateView(worst || held))
        : h('td', {class: 'req__state req__state--none', text: g.to.length === 1 ? 'Definition: no verification result' : 'Definitions: no verification result'})));
  }
  const at = new Map(doc.blocks.map((b, i) => [b, i]));
  const bare = Object.values(doc.objects).filter(o => o.kind === 'passage' && !o.phrases.length).sort((a, b) => (at.get(a.id) ?? 1e9) - (at.get(b.id) ?? 1e9));
  box.replaceChildren(filters,
    h('table', {class: 'reqs__table'},
      h('thead', {}, h('tr', {}, h('th', {scope: 'col', text: 'Phrase of the standard'}), h('th', {scope: 'col', class: 'reqs__mid'}, h('div', {class: 'reqs__cols'}, h('span', {text: 'Item in the store'}), h('span', {text: 'Clause or definition'}))), h('th', {scope: 'col', text: 'Verus result'}))),
      h('tbody', {}, rows)),
    ...(bare.length && !reqOnly ? [h('section', {class: 'reqs__bare'}, h('h2', {text: `${bare.length} ${bare.length === 1 ? 'sentence has' : 'sentences have'} no linked phrase`}),
      h('ul', {}, bare.map(p => h('li', {}, h('span', {class: 'num', text: `§${p.section}`}), ' ', h('button', {class: 'req__phrase', type: 'button', title: 'Read this sentence in the notebook', onclick: () => openPhrase(p.id, null)}, p.text)))))] : []));
  fitMaths(box);
}
// From the table to a phrase in its sentence or to an item's cell, with the way back to the row.
function fromReqs(next) {
  history.replaceState({...history.state, y: scrollY, active, view}, '');
  view = null; paintTop.key = null; paintTop();
  sel = next; anchor = null; boxAt = null;
  history.pushState({sel, active, view}, '', address());
  $('#back').hidden = false; $('#back').textContent = 'Back to Requirements'; cameFrom = null;
  renderBox();
}
function openPhrase(pid, n) { fromReqs(n == null ? {p: pid} : {p: pid, n}); showSel(); }
function openFromReqs(id) {
  const e = cellEl(id);
  if (!e) return;
  fromReqs(eds.has(id) && !eds.get(id).draft ? {o: id} : null);
  activate(id);
  settle(() => { const q = e.getBoundingClientRect(), top = $('#top').offsetHeight; return q.top - top - Math.max(16, Math.min(innerHeight / 4, (innerHeight - top - q.height) / 2)); });
  frame();
}
const cellEl = key => $(`.cell[data-cell="${CSS.escape(key || '')}"]`);
function setView(v, how = 'push') {
  if (JSON.stringify(v) === JSON.stringify(view)) return;
  const keep = active && cellEl(active), y0 = keep?.getBoundingClientRect().top;
  if (how === 'push') history.replaceState({...history.state, y: scrollY, active, view}, '');
  view = v; box(false); sel = sel?.o && !sel.ask ? sel : null;
  if (how === 'push') history.pushState({sel, active, view}, '', address());
  paintTop.key = null; paintTop();
  // The cell in hand stays where it was on screen when it is still on the page; otherwise the view starts at its top.
  if (keep && !keep.hidden) scrollBy({top: keep.getBoundingClientRect().top - y0, behavior: 'instant'});
  else scrollTo({top: 0, behavior: 'instant'});
  renderBox();
}

// ---- Cells ----------------------------------------------------------------------------------------------------------

const ICON = {};  // JupyterLab's, from borrowed/jupyterlab

// The cells in order. Neighbouring passages of one section are one text cell. What the notebook's order does
// not mention (lemmas, trusted items and other definitions) comes after it, so everything in the database has a cell.
function plan() {
  const out = [];
  if (rootOf()) out.push({key: 'claim', claim: rootOf()});
  const text = p => {
    const last = out[out.length - 1];
    if (last?.passages && last.passages[0].section === p.section) last.passages.push(p);
    else out.push({key: 't:' + p.id, passages: [p], head: !out.some(c => c.passages?.[0].section === p.section)});
  };
  const code = id => { out.push({key: id, code: id}); for (const [k, d] of drafts) if (d.after === id) out.push({key: k, code: k, draft: d}); };
  for (const id of doc.blocks) obj(id)?.kind === 'passage' ? text(obj(id)) : obj(id) && code(id);
  const rest = doc.rest.filter(obj), kinds = [['Trusted items', id => isTrusted(obj(id))], ['Lemmas', id => obj(id).kind === 'lemma'], ['Other items', () => true]];
  const done = new Set();
  for (const [title, is] of kinds) {
    const ids = rest.filter(id => !done.has(id) && is(id));
    if (ids.length) out.push({key: 'h:' + title, title});
    for (const id of ids) { done.add(id); code(id); }
  }
  return out;
}
const order = () => cells.map(c => c.code).filter(Boolean);
let cells = [];        // the plan on the page
const textCells = new Map();

// A cell keeps one height from the moment the page is drawn: every editor is measured whole once, a few each frame, and again when
// its width changes or the store replaces its text. Without this the editor guesses the height of code it has not drawn, and the page
// moves under a fast scroll.
const toMeasure = new Set(), edOf = new WeakMap();
let measuring = 0;
function measureSoon(ed) { toMeasure.add(ed); if (!measuring) measuring = requestAnimationFrame(measureSome); }
function measureSome() {
  measuring = 0;
  const t = performance.now();
  for (const ed of toMeasure) {
    toMeasure.delete(ed);
    if (eds.get(ed.id) === ed && ed.view.dom.offsetWidth) measureWhole(ed.view);
    if (performance.now() - t > 10) break;
  }
  if (toMeasure.size) measuring = requestAnimationFrame(measureSome);
}
const widths = new ResizeObserver(list => {
  for (const x of list) { const ed = edOf.get(x.target), w = Math.round(x.contentRect.width); if (ed && w && ed.w !== w) { ed.w = w; measureSoon(ed); } }
});

function renderDoc() {
  const main = $('#doc');
  cells = plan();
  const seen = new Set();
  let at = main.firstElementChild;
  for (const c of cells) {
    let e;
    if (c.code) { if (!eds.has(c.code)) { const ed = new Editor(c.code, c.draft); eds.set(c.code, ed); edOf.set(ed.view.dom, ed); widths.observe(ed.view.dom); } e = eds.get(c.code).wrap; }
    else {
      const key = JSON.stringify(c.claim ? [c.claim, obj(c.claim).clauses, obj(c.claim).statement, obj(c.claim).assumes] : c.title || [c.head, c.passages]), old = textCells.get(c.key);
      if (old?.key === key) e = old.e; else { e = c.claim ? claimCell(c) : textCell(c); textCells.set(c.key, {key, e}); }
    }
    seen.add(e);
    if (e === at) at = at.nextElementSibling; else main.insertBefore(e, at);
  }
  for (const e of [...main.children]) if (!seen.has(e)) e.remove();
  for (const [id, ed] of eds) if (!seen.has(ed.wrap)) { ed.view.destroy(); eds.delete(id); }
  renderToc();
  paintView.key = null; if (doc) paintView();
  paintEvidence.key = null; paintEvidence();
  fitMaths(main);
}
function textCell(c) {
  const id = c.key, body = h('div', {class: 'body'});
  if (c.title) body.append(h('h2', {text: c.title}));
  else { if (c.head) body.append(h('h2', {}, h('span', {class: 'num', text: c.passages[0].section}), c.passages[0].heading || '')); body.append(...c.passages.map(p => passageView(p))); }
  return h('div', {class: 'cell cell--text', 'data-cell': id, tabindex: '-1', role: 'group'}, h('div', {class: 'bar'}), h('div', {class: 'prompt'}), body);
}

// The first cell: the top-level item's contract as its named clauses, its verification state and the trusted items it is
// verified modulo. Everything in it is read from the store; a clause goes to its line in the item's own cell.
const clauseRole = c => ({given: 'requires', then: 'ensures', name: 'let'})[c.role] || c.role;
function claimCell(c) {
  const id = c.claim, o = obj(id), doc_ = o.statement.split('\n').map(l => l.match(/^\s*\/\/\/\s?(.*)$/)).filter(Boolean).map(m => m[1]).join(' ').trim();
  const row = k => h('button', {class: 'cl', type: 'button', 'data-claim-clause': k.key, onclick: () => { goTo(id); choose({o: id, c: k.key}, null, 'replace'); settle(() => { const r = rectsOf(clauseSpot(id, k.key))[0]; return r && (r.top < $('#top').offsetHeight + 40 || r.bottom > innerHeight - 40) ? r.top - innerHeight / 3 : 0; }); }}, h('code', {text: k.key}), h('span', {}, ...prose(k.words, id)));
  const groups = ['requires', 'ensures', 'let'].map(role => [role, o.clauses.filter(k => clauseRole(k) === role)]).filter(([, ks]) => ks.length);
  // The sections of the standard with a phrase linked to this clause. Each goes to its phrase.
  const std = k => {
    const secs = new Map();
    for (const t of k.standard || []) { const p = obj(t.passage); if (p?.phrases[t.phrase] && !secs.has(p.section)) secs.set(p.section, t); }
    return h('span', {class: 'cl__std'}, [...secs].map(([sec, t]) => h('button', {class: 'sec-chip', type: 'button', title: `Section ${sec}: “${obj(t.passage).phrases[t.phrase].text}”`, onclick: () => goPhrase(t.passage, t.phrase)}, '§' + sec)));
  };
  const body = h('div', {class: 'body claimed'},
    snapshot ? h('div', {class: 'claimed__doc snapshot-links'},
      h('button', {type: 'button', class: 'btn', text: 'Try the padding example', onclick: () => goPhrase('5.1.1-b', 3)}),
      h('a', {class: 'lk', href: repository, text: 'GitHub'}), 'Read-only') : null,
    h('h1', {}, h('code', {text: fullName(id)}), h('span', {class: 'n-state', 'data-state-of': id}, ...stateView(id))),
    doc_ ? h('p', {class: 'claimed__doc'}, ...prose(doc_, id)) : null,
    h('dl', {class: 'claimed__clauses'}, groups.flatMap(([title, ks]) => [h('dt', {text: title}), h('dd', {}, ks.flatMap(k => [row(k), std(k)]))])),
    h('div', {class: 'claimed__side'},
      o.assumes.length ? h('p', {class: 'claimed__trust'}, h('span', {class: 'claimed__k', text: 'trusted items'}), ...joinNodes(o.assumes.filter(obj).map(a => nameLink(a, listName(a))))) : null,
      h('div', {class: 'claimed__ev', id: 'evidence'}),
      h('p', {class: 'claimed__acts'}, h('button', {class: 'btn', type: 'button', onclick: () => goTo(id), text: 'Go to its cell'}), h('button', {class: 'btn', type: 'button', onclick: () => setView({kind: 'spec', of: id}), text: 'Read only its specification'}))));
  return h('div', {class: 'cell cell--text cell--claim', 'data-cell': c.key, tabindex: '-1', role: 'group', 'aria-label': `What is verified: ${fullName(id)}`}, h('div', {class: 'bar'}), h('div', {class: 'prompt'}), body);
}
// What was run on the store as a whole, each line with the place that shows it. Read from the document; nothing is counted here
// that the store does not send.
function paintEvidence() {
  const box = $('#evidence');
  if (!box || !doc) return;
  const os = Object.values(doc.objects).filter(o => o.kind !== 'passage'), run = currentRun(), strict = run?.no_cheating;
  const tested = os.filter(o => o.tested), runs = tested.reduce((k, o) => k + o.tested.runs, 0), cex = tested.reduce((k, o) => k + o.tested.counterexamples, 0);
  const muts = doc.mutants || [], rejected = muts.filter(m => m.verus === 'rejected').length;
  const cov = doc.coverage, ex = doc.examined, kats = doc.kats;
  const withRanges = os.filter(o => o.removable?.length), ranges = withRanges.reduce((k, o) => k + o.removable.length, 0);
  const key = JSON.stringify([doc.version, run?.id, strict, runs, cex, muts.length, rejected, cov?.linked, ex, kats, ranges, doc.removable_lines, (doc.outside || []).length, busyNow()]);
  if (key === paintEvidence.key && box.firstChild) return;
  paintEvidence.key = key;
  const N = k => k.toLocaleString('en-GB');
  // The next item of a list after the one in hand, with one segment of its evidence line open.
  const cycle = (ids, seg) => () => { const all = order().filter(i => ids.includes(i)); if (all.length) openEvidence(all[(all.indexOf(active) + 1) % all.length], seg); };
  const rows = [];
  const row = (label, value, go, title) => rows.push(h('div', {class: 'evr'}, h('dt', {}, ...label), h('dd', {}, go ? h('button', {class: 'lk', type: 'button', title, onclick: go}, ...[value].flat()) : value)));
  row([h('code', {text: 'verus --no-cheating'})], busyNow() ? 'Verifying' : strict ? (strict.error || strict.summary).replace(/^verification results::\s*/, '') : run ? run.summary.replace(/^verification results::\s*/, '') : 'No result for this version',
    () => openRuns(), 'The run, its arguments and every version of the notebook');
  if (kats?.of) row(['known-answer tests'], `${kats.passed} of ${kats.of} match`, cycle(os.filter(o => o.kats?.length).map(o => o.id), 'kats'), 'Go to the item they are evaluated on');
  if (muts.length) row(['planted bugs'], `${rejected} of ${muts.length} rejected`, cycle([...new Set(muts.map(m => m.object))], 'bugs'), 'Go to the next item with a planted bug');
  if (tested.length) row(['property tests'], `${N(runs)} runs, ${cex ? N(cex) + ' counterexamples' : 'no counterexample'}`, cycle(tested.map(o => o.id), 'tested'), 'Go to the next tested contract');
  if (ex?.contracts) row(['specification checks'], `${ex.findings} findings, ${ex.undecided} undecided`, cycle(os.filter(o => o.findings?.length || o.undecided?.length).map(o => o.id), 'checks'), 'Go to the next item with a finding');
  if (cov) row(['requirements'], `${cov.linked} of ${cov.requirements} linked, ${cov.assumed_requirements.length} assumed`, () => setView({kind: 'reqs'}), 'Open Requirements');
  if (ranges) row(['deletable proof'], `${N(ranges)} ranges, each checked alone`, cycle(withRanges.map(o => o.id), 'unneeded'), 'Go to the next item with a range Verus verifies it without');
  const outside = doc.outside || [];
  box.replaceChildren(h('dl', {class: 'evrs'}, rows),
    outside.length ? h('details', {class: 'trust claimed__scope'}, h('summary', {text: `Scope of this proof · ${outside.length} statements`}), h('ul', {class: 'n-list'}, outside.map(t => h('li', {}, ...prose(t))))) : null);
}
const busyNow = () => !!doc && (stale.size > 0 || Object.values(live.states).includes('recheck'));

// ---- The run and the versions: every state of the notebook is a row in the store and can be returned to -------------------------
async function openRuns() {
  const dlg = $('#runs'), run = doc.run, strict = run?.no_cheating;
  const body = h('div', {class: 'runs__body'});
  const close = h('button', {class: 'viewbar__x', type: 'button', text: 'Close', onclick: () => dlg.close()});
  const line = (k, ...v) => h('div', {class: 'evr'}, h('dt', {text: k}), h('dd', {}, ...v));
  dlg.replaceChildren(h('header', {class: 'runs__head'}, h('h2', {text: `Version ${doc.version}`}), close), body);
  body.append(h('dl', {class: 'evrs'},
    run ? line('result', run.summary, run.version !== doc.version ? ` · for version ${run.version}` : '', run.partial ? ' · partial run' : '') : line('result', 'No run recorded for this version'),
    strict ? line('--no-cheating', strict.error || strict.summary) : null,
    run?.seconds ? line('wall time', `${run.seconds.toFixed(1)} s`) : null,
    run?.verus ? line('verifier', h('code', {text: run.verus.replace(/\s*\n\s*/g, ' · ').replace(/^Verus · /, 'Verus ')})) : null,
    run?.args ? line('arguments', h('code', {text: 'verus ' + run.args.join(' ')})) : null,
    run?.notes?.length ? line('notes', h('code', {text: run.notes.map(n => n.text || JSON.stringify(n)).join('\n')})) : null),
    snapshot ? h('p', {}, 'This is a read-only copy. ', h('a', {href: repository + '#run-the-notebook', text: 'Run it locally'}), ' to edit cells and check them with Verus.') : h('h3', {text: 'Versions'}));
  if (!snapshot) body.append(h('p', {class: 'quiet', text: 'Loading'}));
  dlg.onclick = e => { if (e.target === dlg) dlg.close(); };
  if (!dlg.open) dlg.showModal();
  if (snapshot) return;
  let rows;
  try { rows = await api('/api/history?limit=50'); } catch (x) { body.lastChild.textContent = x.message; return; }
  const err = h('p', {class: 'no', hidden: true});
  const back = v => withName(body, async () => {
    try { await api('/api/go-to', {version: v, by: me}); dlg.close(); await refresh(); } catch (x) { err.hidden = false; err.textContent = x.message; }
  });
  const item = r => {
    const cs = r.changes || [], meant = cs.filter(c => c.meaning && c.itself).length;
    const d = h('details', {class: 'ver'},
      h('summary', {}, h('b', {text: `Version ${r.version}`}), h('span', {text: `${r.by} · ${rel(r.at)} · ${r.why || 'edited'}`}),
        h('span', {class: 'ver__n', text: cs.length ? `${cs.length} ${cs.length === 1 ? 'item' : 'items'} changed, ${meant} in meaning` : 'no item changed'})),
      h('div', {class: 'ver__body'}, h('p', {class: 'quiet', text: 'Loading'})));
    d.addEventListener('toggle', async () => {
      if (!d.open || d.dataset.done) return;
      d.dataset.done = '1';
      const holder = $('.ver__body', d), acts = h('p', {class: 'ver__acts'}, r.version !== doc.version ? h('button', {class: 'btn', type: 'button', text: `Return to version ${r.version}`, title: 'Makes a new version with this text. No version is removed.', onclick: () => back(r.version)}) : h('span', {class: 'quiet', text: 'This is the version on the page.'}));
      if (r.version < 2) { holder.replaceChildren(h('p', {class: 'quiet', text: 'The first version in the store.'}), acts); return; }
      let diff;
      try { diff = await api(`/api/diff?from=${r.version - 1}&to=${r.version}`); } catch (x) { holder.replaceChildren(h('p', {class: 'no', text: x.message}), acts); return; }
      const text = v => v ? (v.statement || '') + (v.body || '') : '';
      holder.replaceChildren(acts, ...(diff.changes || []).map(c => {
        const rowsOf = lineDiff(text(c.old).split('\n'), text(c.new).split('\n'));
        const one = h('details', {class: 'ver__item'}, h('summary', {}, h('code', {text: c.name}), h('span', {class: 'quiet', text: ` ${!c.old ? 'added' : !c.new ? 'removed' : `${rowsOf.length} ${rowsOf.length === 1 ? 'line differs' : 'lines differ'}`}`})));
        one.addEventListener('toggle', () => { if (one.open && !one.dataset.done) { one.dataset.done = '1'; one.append(h('pre', {class: 'prop__diff'}, rowsOf.map(([k, l]) => h('span', {class: k === '-' ? 'del' : 'add', text: (k === '-' ? '− ' : '+ ') + l + '\n'})))); } });
        return one;
      }));
    });
    return d;
  };
  body.lastChild.replaceWith(h('div', {class: 'vers'}, rows.map(item)), err);
}
// From anywhere to a phrase of the standard, with the way back.
function goPhrase(p, n) {
  if (view) setView(null);
  const e = phraseEl(p, n), was = nearest();
  if (!e) return;
  choose({p, n}, e);
  if (was) { cameFrom = was; $('#back').hidden = false; $('#back').textContent = `Back to ${placeName(was)}`; }
  settle(() => { const r = e.getBoundingClientRect(); return r.top < $('#top').offsetHeight + 40 || r.bottom > innerHeight - 40 ? r.top - innerHeight / 3 : 0; });
}

const codeWord = text => text.length < 18 || !text.includes('_') ? h('code', {text}) : h('code', {}, ...text.split(/(?<=_)/).flatMap((w, i) => i ? [h('wbr'), w] : [w]));
// A sentence about code: words between backticks, and anything written as code (a_b, x.len(), self.state@), are set as code.
function prose(text, id) {
  const out = [];
  text.split('`').forEach((part, i) => {
    if (i % 2) return out.push(codeWord(part));
    let at = 0;
    for (const m of part.matchAll(/[A-Za-z_]\w*(?:\.\w+)*(?:\(\))?@?/g)) {
      if (!/[_.@(]/.test(m[0])) continue;
      out.push(part.slice(at, m.index), codeWord(m[0])); at = m.index + m[0].length;
    }
    out.push(part.slice(at));
  });
  return out;
}

// Cells being written that Verus has not read yet. They stay on this computer until they run.
const drafts = new Map(Object.entries(JSON.parse(localStorage.getItem('drafts') || '{}')));
const keepDrafts = () => localStorage.setItem('drafts', JSON.stringify(Object.fromEntries(drafts)));
function addBelow(id) {
  const after = drafts.get(id)?.after || (eds.has(id) ? id : order().find((x, i, all) => cells.findIndex(c => c.key === x) > cells.findIndex(c => c.key === id)) || order()[0]);
  const key = 'new-' + Date.now().toString(36);
  drafts.set(key, {after, text: ''}); keepDrafts();
  renderDoc(); activate(key); eds.get(key).view.focus();
}
async function removeCell(id) {
  const ed = eds.get(id);
  if (!ed) return;
  const next = order()[order().indexOf(id) + 1] || order()[0];
  if (ed.draft) { drafts.delete(id); keepDrafts(); renderDoc(); activate(next); return; }
  try { await api('/api/remove', {object: id, by: me || 'page'}); await refresh(); activate(next); }
  catch (x) { ed.error = x.message; ed.paint(); }
}

// The chosen cell. Enter edits it and Escape stops, as in Jupyter; the arrow keys move between cells.
let active = null;
function activate(key, editing) {
  if (active !== key) {
    const was = active;
    $(`.cell[data-cell="${CSS.escape(active || '')}"]`)?.classList.remove('is-on');
    active = key;
    eds.get(was)?.showRepl();
  }
  const e = $(`.cell[data-cell="${CSS.escape(key)}"]`);
  e?.classList.add('is-on');
  if (editing) { e.classList.add('editing'); eds.get(key)?.showRepl(); }
  else if (e && !e.contains(document.activeElement)) { e.focus({preventScroll: true}); reveal(e); }
  for (const t of $$('#toc [data-go]')) t.classList.toggle('is-on', t.dataset.go === key);
}
function reveal(e) {
  const r = e.getBoundingClientRect(), top = $('#top').offsetHeight + 8;
  if (r.top < top || r.height > innerHeight - top) { if (r.top < top || r.top > innerHeight - 80) scrollBy({top: r.top - top, behavior: 'instant'}); }
  else if (r.bottom > innerHeight - 8) scrollBy({top: r.bottom - innerHeight + 8, behavior: 'instant'});
}
function step(key, by, edit, codeOnly) {
  const keys = cells.filter(c => (!(edit || codeOnly) || c.code) && !hiddenKeys.has(c.key)).map(c => c.key);
  const next = keys[keys.indexOf(key) + by];
  if (!next) return false;
  const ed = edit && eds.get(next);
  if (ed) { ed.view.focus(); ed.view.dispatch({selection: {anchor: by > 0 ? 0 : ed.view.state.doc.length}}); reveal(ed.wrap); } else activate(next);
  return true;
}
let lastD = 0;
document.addEventListener('keydown', e => {
  if ((e.metaKey || e.ctrlKey) && e.key.toLowerCase() === 'p' && !e.shiftKey && !e.altKey) { e.preventDefault(); openFind(); return; }
  if (!e.target.classList?.contains('cell') || e.metaKey || e.ctrlKey || e.altKey) { if (e.key === 'Escape' && !e.defaultPrevented) dismiss(); return; }
  const key = e.target.dataset.cell, ed = eds.get(key), does = f => { e.preventDefault(); f(); };
  if (e.key === 'ArrowDown' || e.key === 'j') does(() => step(key, 1));
  else if (e.key === 'ArrowUp' || e.key === 'k') does(() => step(key, -1));
  else if (!snapshot && e.key === 'Enter' && e.shiftKey) does(() => { ed?.run(); step(key, 1); });
  else if (e.key === 'Enter' && ed) does(() => ed.view.focus());
  else if (!snapshot && e.key === 'b') does(() => addBelow(key));
  else if (!snapshot && e.key === 'd' && ed) does(() => { if (Date.now() - lastD < 600) { lastD = 0; removeCell(key); } else lastD = Date.now(); });
  else if (e.key === 'Escape') dismiss();
});
// Making another cell the active one closes the proof pane of the cell that was, which can be above and change the page's height.
// What the mouse went down on stays under the mouse, so the click that follows lands on it.
function holding(el, change) {
  const y = scrollY, top = el.getBoundingClientRect().top;
  change();
  scrollTo({top: y, behavior: 'instant'});
  if (el.isConnected) { const d = el.getBoundingClientRect().top - top; if (Math.abs(d) >= 1) scrollBy({top: d, behavior: 'instant'}); }
}
document.addEventListener('mousedown', e => {
  const c = e.target.closest('.cell');
  if (c && !e.target.closest('.cm-editor, button, input, summary, a, .ph')) holding(e.target, () => activate(c.dataset.cell));
  else if (c && active !== c.dataset.cell) holding(e.target, () => { $(`.cell[data-cell="${CSS.escape(active || '')}"]`)?.classList.remove('is-on'); activateQuiet(c.dataset.cell); });
});
function activateQuiet(key) { const was = active; active = key; eds.get(was)?.showRepl(); $(`.cell[data-cell="${CSS.escape(key)}"]`)?.classList.add('is-on'); for (const t of $$('#toc [data-go]')) t.classList.toggle('is-on', t.dataset.go === key); }

// ---- The contents, and going to anything by name ----------------------------------------------------------------------

function renderToc() {
  const out = [];
  let ul = null;
  for (const c of cells) {
    if (c.claim) out.push(h('li', {}, h('button', {class: 'toc__sec toc__claim', type: 'button', 'data-go': c.key}, h('code', {text: shortName(c.claim)}))));
    else if (c.head || c.title) {
      ul = h('ul');
      const name = c.title ? [c.title] : [h('span', {class: 'num', text: c.passages[0].section}), c.passages[0].heading || ''];
      out.push(h('li', {}, h('button', {class: 'toc__sec', type: 'button', 'data-go': c.key}, ...name), ul));
    } else if (c.code && !c.draft && ul) ul.append(h('li', {}, h('button', {class: 'toc__name', type: 'button', 'data-go': c.code, title: fullName(c.code)}, h('i', {'aria-hidden': 'true'}), h('span', {text: listName(c.code)}))));
  }
  $('#toc').replaceChildren(h('ul', {class: 'toc__top'}, ...out));
  paintToc();
}
function paintToc() {
  for (const e of $$('#toc .toc__name')) { const s = stateOf(e.dataset.go) || ''; if (e.dataset.state !== s) e.dataset.state = s; const w = live.working[e.dataset.go]?.by || ''; if ((e.dataset.by || '') !== w) e.dataset.by = w; }
}
$('#toc').addEventListener('click', e => { const b = e.target.closest('[data-go]'); if (b) goTo(b.dataset.go); });
// The cell at the top of the window is named in the bar and marked in the contents, which follow it.
function whereAmI() {
  if (!doc) return;
  const top = $('#top').offsetHeight, main = $('#doc').getBoundingClientRect();
  const e = document.elementFromPoint(Math.min(innerWidth - 80, main.left + main.width / 2), top + 36)?.closest?.('#doc .cell');
  const key = e?.dataset.cell;
  if (!key || key === whereAmI.key) return;
  whereAmI.key = key;
  let sec = null;
  for (const c of cells) { if (c.head || c.title || c.claim) sec = c; if (c.key === key) break; }
  const c = cells.find(c => c.key === key), item = c?.code && !c.draft, name = !sec ? [] : sec.claim ? [h('code', {text: shortName(sec.claim)})] : [sec.title || (item ? sec.passages[0].section : `${sec.passages[0].section} ${sec.passages[0].heading || ''}`.trim())];
  $('#goto .here').replaceChildren(...name, ...(item ? [h('i', {text: '›'}), h('code', {text: listName(c.code)})] : []));
  const toc = $('#toc'), mark = c?.code ? key : sec?.key;
  let on = null;
  for (const t of $$('[data-go]', toc)) { const is = t.dataset.go === mark; t.classList.toggle('is-here', is); if (is) on = t; }
  if (on && toc.clientHeight) { const r = on.getBoundingClientRect(), q = toc.getBoundingClientRect(); if (r.top < q.top + 40 || r.bottom > q.bottom - 40) toc.scrollTop += r.top - q.top - q.height / 3; }
}

// Leaving a place keeps a way back to it: a button that says where, and the browser's own Back.
let cameFrom = null;
function nearest() {
  const top = $('#top').offsetHeight, on = $(`.cell[data-cell="${CSS.escape(active || '')}"]`), r = on?.getBoundingClientRect();
  if (r && r.bottom > top && r.top < innerHeight) return active;
  return cells.find(c => { const q = $(`.cell[data-cell="${CSS.escape(c.key)}"]`)?.getBoundingClientRect(); return q && q.bottom > top + 40; })?.key;
}
const placeName = key => { const c = cells.find(c => c.key === key); return !c ? 'where you were' : c.claim ? 'the contract' : c.code ? c.draft ? 'the new cell' : shortName(c.code) : c.title || `${c.passages[0].section} ${c.passages[0].heading || ''}`.trim(); };
function goTo(key, from, keep) {
  const e = $(`.cell[data-cell="${CSS.escape(key)}"]`);
  if (!e) return;
  if (hiddenKeys.has(key)) setView(null);
  const was = from || nearest(), y = scrollY, r = e.getBoundingClientRect(), far = r.top < $('#top').offsetHeight || r.bottom > innerHeight;
  // A name pressed in the box of a phrase goes to that item and the box stays, so the phrase and what states it are read together.
  if (!keep) box(false);
  if (far && was && was !== key) {
    history.replaceState({...history.state, y, active: was}, '');
    if (!keep) sel = eds.has(key) && !eds.get(key).draft ? {o: key} : null;
    history.pushState({sel, active: key, view}, '', address());
    cameFrom = was;
    if (!keep) { $('#back').hidden = false; $('#back').textContent = `Back to ${placeName(was)}`; }
  }
  activate(key);
  settle(() => { const q = e.getBoundingClientRect(), top = $('#top').offsetHeight; return q.top - top - Math.max(16, Math.min(innerHeight / 4, (innerHeight - top - q.height) / 2)); });
  frame();
}
// Once the place is on screen again there is nowhere to go back to.
function home() {
  const b = $('#back'), r = !b.hidden && $(`.cell[data-cell="${CSS.escape(cameFrom || '')}"]`)?.getBoundingClientRect();
  if (r && r.bottom > $('#top').offsetHeight + 40 && r.top < innerHeight - 40) b.hidden = true;
}
// Cells far away have only a guessed height until they are drawn, so the place is put right as they are.
function settle(off, n = 4) {
  const d = off();
  if (Math.abs(d) > 1) scrollBy({top: d, behavior: 'instant'});
  if (n) requestAnimationFrame(() => settle(off, n - 1));
}
$('#back').addEventListener('click', () => history.back());

function openFind() {
  const dlg = $('#find'), input = $('input', dlg), ul = $('ul', dlg);
  let hit = 0, shown = [];
  const all = [...cells.filter(c => c.head || c.title).map(c => ({key: c.key, name: placeName(c.key), words: '', kind: 'Section'})), ...order().filter(id => !eds.get(id).draft).map(id => ({key: id, name: fullName(id), words: firstDocParagraph(id), state: stateOf(id) || ''}))];
  const draw = () => {
    const q = input.value.trim().toLowerCase();
    const rank = x => { const n = x.name.toLowerCase(), i = n.indexOf(q); return !q ? 1 : n === q || n.endsWith('::' + q) ? 0 : i === 0 ? 1 : i > 0 ? 2 : x.words.toLowerCase().includes(q) ? 3 : 9; };
    shown = all.map(x => [rank(x), x]).filter(([r]) => r < 9).sort((a, b) => a[0] - b[0]).slice(0, 60).map(([, x]) => x);
    hit = Math.min(hit, Math.max(0, shown.length - 1));
    ul.replaceChildren(...shown.map((x, i) => h('li', {class: 'toc__name' + (i === hit ? ' is-on' : ''), 'data-state': x.state || '', 'data-i': i}, h('i', {'aria-hidden': 'true'}), h('b', {text: x.name}), h('span', {text: x.words}))));
    $('.is-on', ul)?.scrollIntoView({block: 'nearest'});
  };
  const go = i => { dlg.close(); if (shown[i]) goTo(shown[i].key); };
  input.value = ''; input.oninput = () => { hit = 0; draw(); };
  input.onkeydown = e => { if (e.key === 'ArrowDown' || e.key === 'ArrowUp') { e.preventDefault(); hit = (hit + (e.key === 'ArrowDown' ? 1 : -1) + shown.length) % shown.length; draw(); } if (e.key === 'Enter') { e.preventDefault(); go(hit); } };
  ul.onclick = e => { const li = e.target.closest('li'); if (li) go(+li.dataset.i); };
  dlg.onclick = e => { if (e.target === dlg) dlg.close(); };
  draw(); dlg.showModal(); input.focus();
}
$('#goto').addEventListener('click', openFind);
$('#kernel').addEventListener('click', () => { if (doc) openRuns(); });

// What a name is, beside it while the pointer rests there.
function peek(id) {
  if (!obj(id)) return null;
  const st = stateView(id);
  return h('div', {class: 'peek'}, exprView(definitionText(id), id), st.length ? h('p', {class: 'n-state'}, ...st) : null);
}
function completions(ctx) {
  const word = ctx.matchBefore(/[A-Za-z_]\w*/);
  if (!word && !ctx.explicit) return null;
  if (word && word.to - word.from < 2 && !ctx.explicit) return null;
  const names = [...nameIndex].map(([label, id]) => ({label, type: 'function', detail: firstDocParagraph(id).slice(0, 70), boost: 1}));
  return {from: word ? word.from : ctx.pos, options: [...names, ...WORDS.map(label => ({label, type: 'keyword'}))], validFor: /^\w*$/};
}

// ---- The standard's words --------------------------------------------------------------------------------------------

function passageView(p, numbered) {
  const e = h('p', {class: 'passage' + (numbered ? ' passage--first' : ''), 'data-passage': p.id});
  if (numbered) e.append(h('span', {class: 'sec', text: p.section}));
  const spots = [];
  p.phrases.forEach((f, n) => {
    let at = -1;
    for (let k = 0; k <= (f.nth || 0); k++) { at = p.text.indexOf(f.text, at + 1); if (at < 0) break; }
    if (at >= 0) spots.push({a: at, b: at + f.text.length, n, f});
  });
  spots.sort((x, y) => x.a - y.a);
  let at = 0;
  for (const s of spots) {
    if (s.a < at) continue;
    e.append(...typeset(p.text.slice(at, s.a)));
    const ph = h('span', {class: 'ph', 'data-p': p.id, 'data-n': s.n, tabindex: '0', role: 'button'}, typeset(p.text.slice(s.a, s.b)));
    ph.classList.toggle('ph--eq', !!ph.querySelector('.eq, .hex'));
    const to = s.f.to.filter(t => t.object && obj(t.object));
    ph.title = to.length ? to.map(t => t.clause ? `${shortName(t.object)}, clause ${t.clause}` : `${KIND(obj(t.object))} ${shortName(t.object)}`).join('\n') : 'No clause or definition is linked to this phrase';
    ph.addEventListener('click', ev => { ev.preventDefault(); choose({p: p.id, n: s.n, ask: ev.ctrlKey || undefined}, ph); });
    ph.addEventListener('contextmenu', ev => { ev.preventDefault(); choose({p: p.id, n: s.n, ask: true}, ph); });
    ph.addEventListener('keydown', ev => { if (ev.key === 'Enter' || ev.key === ' ') { ev.preventDefault(); choose({p: p.id, n: s.n}, ph); } });
    e.append(ph);
    at = s.b;
  }
  e.append(...typeset(p.text.slice(at)));
  // A full stop alone under a formula on its own line says nothing; it is kept for reading aloud and copying.
  const last = e.lastChild;
  if (last?.nodeType === 3 && /^\s*[.,:;]\s*$/.test(last.nodeValue) && last.previousSibling?.classList?.contains('ph--eq')) last.replaceWith(h('span', {class: 'stop', text: last.nodeValue}));
  e.addEventListener('contextmenu', ev => { if (!ev.target.closest('.ph')) { ev.preventDefault(); choose({p: p.id, ask: true}, e); } });
  e.addEventListener('click', ev => { if (ev.ctrlKey && !ev.target.closest('.ph')) { ev.preventDefault(); choose({p: p.id, ask: true}, e); } });
  return e;
}
function proposalView(p) {
  const o = obj(p.object);
  const now = p.field === 'passage' ? o.text : (o[p.field] || '');
  const a = (p.old ?? now).split('\n'), b = p.text.split('\n');
  const diff = lineDiff(a, b);
  const c = p.report?.changes;
  const differ = c ? [...new Set([...c.edited, ...c.moved])] : [];
  const part = {statement: o.kind === 'lemma' ? 'statement' : 'specification', body: o.kind === 'lemma' ? 'proof' : 'body', passage: 'text'}[p.field] || p.field;
  const lines = [h('p', {}, h('b', {text: p.by}), ` proposes an edit to the ${part}${p.why ? ': ' + p.why : ''}`)];
  lines.push(h('pre', {class: 'prop__diff'}, diff.map(([k, l]) => h('span', {class: k === '-' ? 'del' : 'add', text: (k === '-' ? '− ' : '+ ') + l + '\n'}))));
  if (!c) lines.push(h('p', {text: 'The proposed text does not compile.'}));
  else if (differ.length) lines.push(h('p', {}, 'Specifications that change: ', ...joinNodes(differ.map(i => nameLink(i, fullName(i))))));
  else lines.push(h('p', {text: 'No specification changes.'}));
  if (c && c.trust.length) lines.push(h('p', {}, 'The trusted base changes for ', ...joinNodes(c.trust.map(i => nameLink(i, fullName(i))))));
  if (p.stale) lines.push(h('p', {text: `This proposal was checked against version ${p.base_version}. The item has since changed.`}));
  const added = Object.entries(p.report?.trust_added || {});
  if (added.length) lines.push(h('p', {text: 'Adds to the trusted base · ' + added.map(([name, count]) => `${count} × ${name}`).join(', ')}));
  if (p.report?.no_cheating?.error) lines.push(h('pre', {class: 'prop__diff', text: p.report.no_cheating.error}));
  if (p.report?.worse?.length) lines.push(h('p', {}, 'No longer verified: ', ...joinNodes(p.report.worse.map(i => nameLink(i, fullName(i))))));
  if (p.report?.state === 'failed') lines.push(h('p', {text: 'The proposed text does not verify.'}));
  const err = h('p', {class: 'n-quiet', hidden: true});
  const decide = accept => withName(err.parentNode, async () => {
    try { await api(`/api/proposals/${p.id}`, {accept, by: me}); } catch (x) { err.hidden = false; err.textContent = x.message; }
  });
  lines.push(h('div', {class: 'prop__acts'}, h('button', {class: 'btn', disabled: p.stale, onclick: () => decide(true), text: 'Accept'}), h('button', {class: 'btn', onclick: () => decide(false), text: 'Decline'})), err);
  return h('div', {class: 'prop', 'data-proposal': p.id}, lines);
}
function joinNodes(nodes) {
  const out = [];
  nodes.forEach((n, i) => { const comma = i < nodes.length - 2; if (comma) n.append(','); out.push(n); if (i < nodes.length - 1) out.push(comma ? ' ' : ' and '); });
  return out;
}
function lineDiff(a, b) {
  const n = a.length, m = b.length, L = Array.from({length: n + 1}, () => new Int32Array(m + 1));
  for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--) L[i][j] = a[i] === b[j] ? L[i + 1][j + 1] + 1 : Math.max(L[i + 1][j], L[i][j + 1]);
  const out = [];
  let i = 0, j = 0;
  while (i < n || j < m) {
    if (i < n && j < m && a[i] === b[j]) { i++; j++; }
    else if (i < n && (j === m || L[i + 1][j] >= L[i][j + 1])) out.push(['-', a[i++]]);
    else out.push(['+', b[j++]]);
  }
  return out;
}
// Accepting, declining and reading need a name, asked for once.
function withName(where, then) {
  if (me) return then();
  if (!where || $('.who', where)) return;
  const input = h('input', {'aria-label': 'Your name', placeholder: 'Your name', autocomplete: 'name'});
  const go = () => { const v = input.value.trim(); if (!v) return; me = v; localStorage.setItem('reader-name', v); row.remove(); then(); };
  input.addEventListener('keydown', e => { if (e.key === 'Enter') go(); });
  const row = h('div', {class: 'who'}, input, h('button', {class: 'btn', onclick: go, text: 'Done'}));
  where.append(row);
  input.focus();
}
// ---- What is being looked at, and the address ---------------------------------------------------------------------------

if ('scrollRestoration' in history) history.scrollRestoration = 'manual';
let anchor = null;         // what the open box stands beside
let hover = null;          // {p, n} | {o, c}: what the pointer is on
let boxAt = null;          // the open box's place, relative to the first rectangle of its anchor

function choose(next, el, how = 'push') {
  for (const k of Object.keys(next)) if (next[k] === undefined || next[k] === false) delete next[k];
  const same = sel && JSON.stringify(sel) === JSON.stringify(next);
  anchor = el || null; boxAt = null;
  if (!same) {
    if (how === 'push') history.replaceState({...history.state, y: scrollY, active}, '');
    sel = next;
    history[how === 'push' ? 'pushState' : 'replaceState']({sel, active, view}, '', address());
  }
  renderBox();
}
function dismiss() {
  if (!sel) return;
  sel = null; anchor = null; boxAt = null;
  history.replaceState({sel, active, view}, '', address());
  renderBox();
}
function address() {
  const q = new URLSearchParams();
  if (sel?.p) { q.set('p', sel.p); if (sel.n != null) q.set('n', sel.n); }
  else if (sel?.o) { q.set('o', sel.o); if (sel.c) q.set('c', sel.c); }
  if (sel?.ask) q.set('ask', '1');
  if (view) q.set('view', view.kind === 'spec' ? `spec:${view.of}` : view.kind);
  return location.pathname + (q.toString() ? '?' + q : '');
}
function readView() {
  const v = new URLSearchParams(location.search).get('view') || '';
  return v.startsWith('spec:') ? {kind: 'spec', of: v.slice(5)} : v === 'trusted' ? {kind: 'trusted'} : v === 'reqs' ? {kind: 'reqs'} : null;
}
function readAddress() {
  const q = new URLSearchParams(location.search), ask = q.get('ask') ? {ask: true} : {};
  if (q.get('p')) return {p: q.get('p'), ...(q.has('n') ? {n: +q.get('n')} : {}), ...ask};
  if (q.get('o')) return {o: q.get('o'), ...(q.get('c') ? {c: q.get('c')} : {}), ...ask};
  return null;
}

const phraseEl = (p, n) => $(`.ph[data-p="${CSS.escape(p)}"][data-n="${n}"]`);
const clauseSpot = (id, key) => key ? eds.get(id)?.clause(key) : null;
const rectsOf = x => x ? [...x.getClientRects()].filter(r => r.width || r.height) : [];
function findAnchor() {
  if (anchor?.isConnected && !(anchor instanceof Node && $('#box').contains(anchor))) return anchor;
  if (!sel) return null;
  if (sel.p) return sel.n != null ? phraseEl(sel.p, sel.n) : $(`.passage[data-passage="${CSS.escape(sel.p)}"]`);
  return clauseSpot(sel.o, sel.c) || eds.get(sel.o)?.line(0);
}

// ---- The lines: from a phrase of the standard to the lines of code that state it -----------------------------------------

function colourOf(id, key) {
  const s = stateOf(id);
  if (BAD.has(s) && (live.messages[id] || []).some(m => m.clause === key)) return 'no';
  return OK.has(s) ? 'ok' : 'plain';
}
function pairsFor(s) {
  if (!s || !doc || s.ask) return [];
  const out = [];
  if (s.p != null && s.n != null) {
    const a = phraseEl(s.p, s.n), f = obj(s.p)?.phrases[s.n];
    if (!a || !f) return [];
    for (const t of f.to) {
      const ed = t.object && !hiddenKeys.has(t.object) && eds.get(t.object);
      if (ed) out.push({a, b: clauseSpot(t.object, t.clause) || ed.line(nameLine(ed)), colour: colourOf(t.object, t.clause), label: t.clause ? `${shortName(t.object)}: ${t.clause}` : shortName(t.object), aLabel: f.text});
    }
  } else if (s.o && s.c) {
    const b = clauseSpot(s.o, s.c);
    if (b) for (const {p, n, f} of phrasesFor(s.o, s.c)) { const a = phraseEl(p.id, n); if (a) out.push({a, b, colour: colourOf(s.o, s.c), label: s.c, aLabel: f.text}); }
  }
  return out;
}
// Where an object says its own name, rather than the sentence above it.
function nameLine(ed) { const m = new RegExp(`\\b(?:fn|struct|type|trait|enum|const)\\s+${shortName(ed.id).replace(/[^\w]/g, '')}\\b`).exec(ed.text); return m ? m.index : 0; }

let drawn = [], kept = new Map();
function drawLines() {
  const svg = $('#lines'), ends = $('#ends'), now = new Map(), paths = [], labels = [], seen = new Set();
  drawn = [];
  const main = $('#doc').getBoundingClientRect(), head = $('#top').offsetHeight;
  const off = r => r.bottom < head ? -1 : r.top > innerHeight ? 1 : 0, far = 700;
  // Drawn against the window as it is now, and laid in the page at this scroll offset: until the next drawing they move with the page.
  svg.style.top = `${scrollY}px`;
  // Every line runs down the empty margin to the right of the cells, so it never crosses a word or a prompt.
  const gx = Math.min(innerWidth - 10, main.right - parseFloat(getComputedStyle($('#doc')).paddingRight) / 2);
  for (const L of [...pairsFor(sel), ...pairsFor(hover)]) {
    const ar = rectsOf(L.a), br = rectsOf(L.b);
    if (!ar.length || !br.length) continue;
    const A = ar[ar.length - 1], B = br[0], ao = off(A), bo = off(B);
    if (ao && bo) continue;
    const block = L.a.matches?.('.ph--eq');
    // An end outside the window is drawn well past the edge, so no gap opens there between two drawings.
    const ay = ao ? (ao < 0 ? -far : innerHeight + far) : block ? (A.top + A.bottom) / 2 : A.bottom + 1, ax = A.right + (block ? 2 : 0);
    const by = bo ? (bo < 0 ? -far : innerHeight + far) : (B.top + B.bottom) / 2, bx = Math.max(...br.filter(r => Math.abs(r.top - B.top) < 3).map(r => r.right)) + 7;
    const pts = [...(ao ? [[gx, ay]] : [[ax, ay], [gx, ay]]), ...(bo ? [[gx, by]] : [[gx, by], [bx, by]])];
    const id = pts.map(p => p.map(Math.round).join()).join(' ') + L.colour;
    if (seen.has(id)) continue;
    seen.add(id);
    drawn.push({ax, ay, bx, by, gx, off: ao || bo, colour: L.colour});
    // A line keeps its element from frame to frame, so it draws itself once and then only follows the page.
    const key = [L.colour, paths.length, sel ? JSON.stringify(sel) : ''].join('|');
    const g = kept.get(key) || document.createElementNS('http://www.w3.org/2000/svg', 'g');
    if (!g.firstChild) g.append(document.createElementNS('http://www.w3.org/2000/svg', 'path'), document.createElementNS('http://www.w3.org/2000/svg', 'circle'));
    g.setAttribute('class', 'ln ' + L.colour);
    g.firstChild.setAttribute('d', rounded(pts, 11)); g.firstChild.setAttribute('pathLength', '1');
    g.lastChild.setAttribute('cx', bx); g.lastChild.setAttribute('cy', by); g.lastChild.setAttribute('r', bo ? 0 : 3);
    now.set(key, g); paths.push(g);
    // While the box of that phrase stays in the window, the box is the name of the phrase and its way back.
    if (bo || ao && !$('#box.is-away:not([hidden])')) labels.push({y: ao || bo, text: ao ? `“${L.aLabel}”` : L.label, prose: !!ao, to: ao ? L.a : L.b});
  }
  kept = now;
  if (paths.length !== svg.childElementCount || paths.some((p, i) => svg.children[i] !== p)) svg.replaceChildren(...paths);
  const key = JSON.stringify(labels.map(l => [l.y, l.text])) + gx;
  if (key === drawLines.key) return;
  drawLines.key = key;
  // Where lines leave the window: the names at their far ends, one under another.
  // A name at the far end of a line stands clear of the box when the box reaches that edge of the window.
  const bx = $('#box'), br = bx.hidden ? null : bx.getBoundingClientRect();
  const clear = side => br && br.right > gx - 40 && br.left < gx && (side < 0 ? br.top < head + 60 : br.bottom > innerHeight - 60) ? innerWidth - br.left + 8 : innerWidth - gx + 8;
  ends.replaceChildren(...[-1, 1].map(side => h('div', {class: 'ends__side ' + (side < 0 ? 'ends--top' : 'ends--bottom'), style: `right:${clear(side)}px`}, labels.filter(l => l.y === side).map(l => h('button', {class: 'end' + (l.prose ? ' end--prose' : ''), type: 'button', text: l.text, onclick: () => goEnd(l.to)})))));
}
function goEnd(to) {
  const cell = (to instanceof Spot ? to.view.dom : to).closest('.cell').dataset.cell, was = nearest();
  history.replaceState({...history.state, y: scrollY, active}, '');
  history.pushState({sel, active: cell, view}, '', address());
  if (was) { cameFrom = was; $('#back').hidden = false; $('#back').textContent = `Back to ${placeName(was)}`; }
  settle(() => rectsOf(to)[0].top - innerHeight / 3);
}

// Both ends of every line are lit: amber for what is chosen, a quieter wash under the pointer.
function light() {
  for (const e of $$('#doc .ph.lit, #doc .ph.hov')) e.classList.remove('lit', 'hov');
  const on = new Map(), put = (id, cls, key) => { if (!on.has(id)) on.set(id, {lit: new Set(), hov: new Set()}); on.get(id)[cls].add(key); };
  for (const [s, cls] of [[sel, 'lit'], [hover, 'hov']]) {
    if (!s) continue;
    if (s.p != null && s.n != null) {
      phraseEl(s.p, s.n)?.classList.add(cls);
      for (const t of obj(s.p)?.phrases[s.n]?.to || []) if (t.object && t.clause) put(t.object, cls, 'c:' + t.clause);
    } else if (s.o && s.c) { put(s.o, cls, 'c:' + s.c); for (const {p, n} of phrasesFor(s.o, s.c)) phraseEl(p.id, n)?.classList.add(cls); }
  }
  for (const ed of eds.values()) { const x = on.get(ed.id) || {lit: new Set(), hov: new Set()}; tellLit(ed.view, x.lit, x.hov); }
}

// ---- The box: one at a time, beside the phrase that was clicked, as an annotation on Genius --------------------------------

const hits = (a, b) => a.left < b.right && b.left < a.right && a.top < b.bottom && b.top < a.bottom;
function placeBox() {
  const el = $('#box');
  if (el.hidden) return;
  const ar = rectsOf(findAnchor());
  if (!ar.length) { el.hidden = true; return; }
  const first = ar[0], last = ar[ar.length - 1], head = $('#top').offsetHeight;
  if (boxAt) {
    // While it stays open it moves with what it stands beside, and grows without covering it.
    // Once that has left the window the box stays, at the edge it left by, with a way back to it.
    const away = last.bottom < head + 4 || first.top > innerHeight - 4;
    el.classList.toggle('is-away', away);
    // While a phrase is selected its box is whole and in the window: it keeps the height it opened with, and it stops at the bar or at
    // the foot of the window while its phrase moves on.
    const ht = el.offsetHeight, lo = head + 8, hi = innerHeight - 8 - ht, kept = v => Math.max(lo, Math.min(v, hi));
    const want = boxAt.above ? first.top - 10 - ht : first.top + boxAt.dy;
    let y = kept(want);
    // Stopped at an edge with its phrase sliding under it: it goes to the other side of the phrase while there is room there.
    if (y !== want && !boxAt.side && !boxAt.over && y < last.bottom + 4 && y + ht > first.top - 4) {
      const other = boxAt.above ? last.bottom + 8 : first.top - 10 - ht;
      if (other >= lo && other <= hi) y = other;
    }
    // On the other side it comes up in place, in the window from its first frame.
    const turned = y !== kept(want), was = turned !== !!boxAt.turned && el.getBoundingClientRect().top;
    putBox(el, Math.max(8, Math.min(first.left + boxAt.dx, innerWidth - 8 - el.offsetWidth)), turned ? y : want, head);
    if (was !== false) {
      boxAt.turned = turned;
      if (Math.abs(was - el.getBoundingClientRect().top) > 2 && !matchMedia('(prefers-reduced-motion: reduce)').matches) el.animate([{opacity: 0.15}, {opacity: 1}], {duration: 160, easing: 'ease-out'});
    }
    return;
  }
  const em = parseFloat(getComputedStyle(el).fontSize), main = $('#doc').getBoundingClientRect();
  const left = Math.max(8, main.left + 8), right = Math.min(innerWidth - 8, main.right - 34);
  const avoid = [...ar]; for (const L of pairsFor(sel)) avoid.push(...rectsOf(L.a), ...rectsOf(L.b));
  el.style.maxHeight = '';
  el.classList.remove('is-away');
  const text = findAnchor() instanceof Element && findAnchor().closest('.passage'), cands = [], bw = Math.min(38 * em, right - left);
  if (text) { const r = text.getBoundingClientRect(); cands.push({x: r.right + 1.6 * em, y: last.top - 0.4 * em, w: right - r.right - 1.6 * em, side: true}); }
  else if (sel.o && sel.ask && !sel.c && !(anchor instanceof Element)) { const r = eds.get(sel.o)?.input.getBoundingClientRect(); const w = Math.min(30 * em, right - left); if (r) cands.push({x: Math.max(left, r.right - w - 8), y: Math.max(r.top, head) + 2.6 * em, w, corner: true}); }
  else if (sel.o) cands.push({x: last.right + 2 * em, y: first.top - 0.4 * em, w: right - last.right - 2 * em, side: true});
  cands.push({x: first.left - 0.6 * em, y: last.bottom + 0.5 * em, w: bw}, {x: first.left - 0.6 * em, y: first.top - 10, w: bw, above: true});
  let pick = null;
  for (const c of cands) {
    if (c.w < 17 * em) continue;
    el.style.maxWidth = `${Math.floor(Math.min(c.w, 40 * em))}px`;
    const w = el.offsetWidth, ht = el.offsetHeight, x = c.side ? c.x : Math.max(left, Math.min(c.x, right - w)), y = c.above ? c.y - ht : c.side ? Math.max(head + 8, Math.min(c.y, innerHeight - 8 - ht)) : c.y;
    const r = {left: x, top: y, right: x + w, bottom: y + ht};
    if (c.corner) { pick = {...c, x: Math.min(right - w, Math.max(left, c.x + c.w - w)), y}; break; }
    if (avoid.some(q => hits(r, q)) || last.bottom > 0 && first.top < innerHeight && (r.bottom > innerHeight - 8 || r.top < head + 4)) continue;
    pick = {...c, x, y}; break;
  }
  if (!pick) {
    el.style.maxWidth = `${Math.floor(bw)}px`;
    // No place holds the whole box clear of the phrase. With room for it above or below the phrase (a narrow window), it opens there
    // at the height of that room, and keeps that height for as long as the phrase is selected: what it holds scrolls inside it.
    const ht = el.offsetHeight, below = innerHeight - last.bottom - 16, above = first.top - head - 16, room = Math.max(below, above);
    if (room >= Math.min(ht, 14 * em)) {
      if (room < ht) el.style.maxHeight = `${Math.floor(room)}px`;
      const x = Math.max(left, Math.min(first.left - 0.6 * em, right - el.offsetWidth));
      pick = below >= above ? {x, y: last.bottom + 0.5 * em} : {x, y: Math.max(head + 8, first.top - 10 - el.offsetHeight), above: true};
    } else {
      // A phrase as tall as the window (the table of constants) leaves no such room. The box keeps its full height and stands whole
      // in the window at the right of the column, where a table or a short last line has no text.
      const y = below >= above ? last.bottom + 0.5 * em : first.top - 10 - ht;
      pick = {x: Math.max(left, right - el.offsetWidth), y: Math.max(head + 8, Math.min(y, innerHeight - 8 - ht)), over: true};
    }
  }
  boxAt = {dx: pick.x - first.left, dy: pick.y - first.top, side: !!pick.side, above: !!pick.above, over: !!pick.over};
  putBox(el, pick.x, pick.y, head);
}
// The box's place in the page, from its place in the window now. It is laid out there and sticks at the bar and at the foot of the
// window, so the browser moves it with the page and holds it at the edges without the script.
function putBox(el, x, y, head) {
  const layer = el.parentElement, all = `${document.body.offsetHeight}px`;
  if (layer.style.height !== all) layer.style.height = all;
  const top = `${head + 8}px`;
  if (el.style.top !== top) { el.style.top = top; el.style.bottom = '8px'; }
  const ml = Math.round(x), mt = Math.round(y + scrollY);
  if (Math.abs(parseFloat(el.style.marginLeft) - ml) >= 1 || !el.style.marginLeft) el.style.marginLeft = `${ml}px`;
  if (!(Math.abs(parseFloat(el.style.marginTop) - mt) < 2)) el.style.marginTop = `${mt}px`;
}

// A box taller than its room scrolls inside; its foot fades while there is more below.
function cutMark() { const el = $('#box'); if (!el.hidden) el.classList.toggle('is-cut', el.scrollHeight - el.scrollTop - el.clientHeight > 6); }
$('#box').addEventListener('scroll', cutMark, {passive: true});
let framing = 0;
function frame() {
  if (framing) return;
  framing = requestAnimationFrame(() => { framing = 0; placeBox(); cutMark(); drawLines(); home(); whereAmI(); });
}
addEventListener('scroll', frame, {passive: true});
new ResizeObserver(frame).observe($('#doc'));

// ---- What a box says -----------------------------------------------------------------------------------------------------

const aboutCache = new Map();
async function about(id) {
  if (snapshot) return {id, hash: obj(id)?.hash, ...obj(id)?.about};
  const key = `${id}@${doc.version}`;
  if (!aboutCache.has(key)) aboutCache.set(key, api(`/api/object/${encodeURIComponent(id)}`).catch(() => ({})));
  return aboutCache.get(key);
}
// A name in a box or an output goes to its cell.
function nameLink(id, label, cls = 'mono') {
  return h('button', {class: `lk ${cls}`, type: 'button', 'data-name': id, text: label || fullName(id)});
}
// An expression, line by line. A name opens its definition under its line, indented; names in that open
// the same way. Pressing a name again closes it.
function exprView(text, self) {
  const e = h('div', {class: 'n-expr'});
  for (const line of text.split('\n')) {
    const row = h('div', {class: 'xl'});
    for (const t of tokens(line)) {
      const s = line.slice(t.a, t.b), name = t.c === 'id' || t.c === 'ty' ? nameAt(line, t.a, t.b) : null;
      if (name && obj(name)) row.append(h('button', name === self ? {class: 'lk place', type: 'button', 'data-name': name, title: 'Go to its cell', text: s} : {class: 'unf', type: 'button', 'data-unfold': name, text: s}));
      else row.append(h('span', {class: t.c && t.c !== 'ws' && t.c !== 'id' ? t.c : '', text: s}));
    }
    e.append(row);
  }
  return e;
}
function definitionText(id) {
  const o = obj(id);
  const t = (o.whole || o.statement + o.body).replace(/^\n+|\s+$/g, '');
  const lines = t.split('\n');
  const ind = Math.min(...lines.filter(l => l.trim()).map(l => l.match(/^ */)[0].length));
  return lines.map(l => l.slice(Math.min(ind, l.match(/^ */)[0].length))).join('\n');
}
function unfoldName(btn) {
  const row = btn.closest('.xl'), id = btn.dataset.unfold;
  const open = row.nextElementSibling?.classList.contains('unf-open') && row.nextElementSibling.dataset.of === id ? row.nextElementSibling : null;
  for (const b of $$(`[data-unfold="${CSS.escape(id)}"]`, row)) b.classList.toggle('open', !open);
  if (open) { open.remove(); frame(); return; }
  row.after(h('div', {class: 'unf-open', 'data-of': id}, exprView(definitionText(id), id)));
  frame();
}
function clauseOf(id, key) { return obj(id)?.clauses.find(c => c.key === key); }
function clauseText(id, c) {
  const t = obj(id).statement.slice(c.start, c.end);
  const lines = t.split('\n');
  const ind = Math.min(...lines.slice(1).filter(l => l.trim()).map(l => l.match(/^ */)[0].length), 99);
  return lines.map((l, i) => i ? l.slice(Math.min(ind, l.match(/^ */)[0].length)) : l).join('\n').trim();
}
// Phrases of the standard that point at an object (and clause).
function phrasesFor(id, key) {
  const out = [];
  for (const b of doc.blocks) {
    const p = obj(b);
    if (p?.kind !== 'passage') continue;
    p.phrases.forEach((f, n) => { if (f.to.some(t => t.object === id && (!key || t.clause === key))) out.push({p, n, f}); });
  }
  return out;
}
function messagesView(id, key) {
  if (stateOf(id) !== 'hollow') return [];
  return (live.messages[id] || []).filter(m => !key || !m.clause || m.clause === key).map(m => {
    const c = m.clause && clauseOf(id, m.clause);
    const here = key && m.clause === key;
    return h('div', {class: 'n-msg'},
      h('p', {class: 'n-state'}, h('span', {class: 'no', text: `Specification defect: ${m.text}`})), !here && c?.words ? h('p', {class: 'n-sent', text: c.words}) : null,
      m.detail ? h('p', {class: 'n-quiet', text: m.detail}) : null);
  });
}
// One failed clause: the counterexample, the clause's label, its expression, and Verus's own message.
function failureView(id, m) {
  const c = m.clause && clauseOf(id, m.clause), expr = c ? clauseText(id, c) : (m.line || '').trim(), ex = m.example, refuted = stateOf(id) === 'refuted';
  let said = (m.text || '').trim();
  if (c?.words && said.startsWith(c.words + ':')) said = said.slice(c.words.length + 1).trim();
  const example = ex?.sentence ? h('p', {class: 'n-example'}, ...ex.sentence.split('`').map((t, i) => i % 2 ? h('code', {text: t}) : t)) : null;
  const state = h('p', {class: 'n-state'}, h('span', {class: 'no', text: refuted ? VIOLATED : said ? 'Verus: ' + said : ex ? 'Violated when the code is executed on these inputs' : 'Verification failed. Verus reported no location.'}));
  return h('div', {class: 'n-fail'},
    ...(refuted ? [state, example] : [example]),
    c?.words ? h('p', {class: 'n-sent', text: c.words}) : null,
    expr ? exprView(expr) : null,
    refuted ? null : state,
    ex ? exampleView(ex) : null);
}
function exampleView(ex) {
  const rows = (o, title) => o && Object.keys(o).length ? [h('p', {class: 'n-ex-h', text: title}),
    h('dl', {class: 'n-ex'}, Object.entries(o).flatMap(([k, v]) => [h('dt', {text: k}), h('dd', {text: String(v)})]))] : [];
  const facts = ex.facts?.length ? [h('ul', {class: 'n-ex-facts'}, ex.facts.map(f => h('li', {text: f})))] : [];
  const d = h('details', {class: 'n-ex-box'}, h('summary', {text: 'Inputs and evaluated terms'}), ...rows(ex.inputs, 'Inputs'), ...rows(ex.values, 'Values'), ...facts);
  d.addEventListener('toggle', () => frame());
  return d;
}
function failures(id, except) {
  if (!FAILING.has(stateOf(id))) return [];
  return (live.messages[id] || []).filter(m => !except || m.clause !== except);
}
// A sentence may span several consecutive /// lines.
function firstDocParagraph(id) {
  const words = [];
  for (const l of (obj(id)?.statement || '').split('\n')) {
    const m = l.match(/^\s*\/\/\/\s?(.*)$/);
    if (m && m[1].trim()) words.push(m[1].trim());
    else if (words.length) break;
  }
  // Beside a name the paragraph says what the item is first. A leading sentence on how it is trusted ("`spec fn` in the trusted
  // closure of `u32::from_be_bytes`.") follows the rest. The cell shows the doc comment as it is stored.
  const m = words.join(' ').match(/^((?:`[^`]*`|[^.`])*\bin the trusted closure of (?:`[^`]*`|[^.`])*\.)\s+(\S.*)$/);
  return m ? `${m[2]} ${m[1]}` : words.join(' ');
}
function trustView(id) {
  const o = obj(id);
  if (!o || !o.assumes?.length || !OK.has(stateOf(id))) return [];
  return [h('ul', {class: 'n-list', 'data-trust-of': id}, o.assumes.map(a => {
    const words = firstDocParagraph(a);
    return h('li', {}, ...(words ? [h('span', {class: 'n-belief'}, ...prose(words)), ' ', nameLink(a, fullName(a), 'mono aside')] : [nameLink(a)]));
  }))];
}
function reviewView(id) {
  const box = h('div', {class: 'n-read'});
  const err = h('p', {class: 'n-quiet', hidden: true});
  const btn = h('button', {class: 'btn', type: 'button', text: 'Record review of this specification'});
  btn.addEventListener('click', () => withName(box, async () => {
    try { await api('/api/read', {object: id, by: me}); aboutCache.clear(); fill(); } catch (x) { err.hidden = false; err.textContent = x.message; }
  }));
  const who = h('div');
  const fill = async () => {
    const a = await about(id);
    const latest = new Map();
    for (const r of a.read || []) latest.set(r.by, r);
    who.replaceChildren(...[...latest.values()].map(r => h('p', {text: `Reviewed by ${r.by}, ${rel(r.at)}. ${r.current ? 'Specification unchanged since.' : 'Specification or clause labels changed since.'}`})));
    frame();
  };
  fill();
  box.append(who, btn, err);
  return box;
}
const VIOLATED = 'Counterexample: a run of the published function returns a value that does not satisfy this ensures clause.';
const RANK = ['failed', 'refuted', 'blocked', 'hollow', 'recheck', 'assumed', '', 'assumes', 'proved'];
const noteBy = row => [row.by, row.at && rel(row.at)].filter(Boolean).join(' · ');
function noteView(row, credit = true) {
  const old = row.stale || stale.has(row.object);
  const under = [credit && noteBy(row), old && 'written for an earlier text'].filter(Boolean).join(' · ');
  return h('div', {class: 'n-note', 'data-note': row.id},
    h('p', {}, ...prose(row.text)),
    under ? h('p', {class: 'n-note__by', text: under}) : null);
}
function phraseView(pid, n) {
  const p = obj(pid), f = p?.phrases[n];
  if (!f) return [h('p', {text: 'This version contains no such phrase.'})];
  // The standard's words first. Then one block for each clause or definition linked to them: the relation and the name, the clause's
  // own sentence, its expression, and the annotation that says why the two say the same thing.
  const out = [h('div', {class: 'bx-head'}, h('p', {class: 'bx-sec', text: `§${p.section}`}), h('p', {class: 'bx-phrase', text: f.text}))];
  const notes = (doc.notes || []).filter(r => r.passage === pid && r.phrase === n);
  const credits = [...new Set(notes.map(noteBy).filter(Boolean))], oneCredit = credits.length === 1;
  const to_ = t => h('p', {class: 'bx-to'}, t.relation ? h('span', {class: 'bx-rel', text: t.relation}) : null, t.relation ? ' ' : null, nameLink(t.object, shortName(t.object)), t.clause ? ' ' : null, t.clause ? h('code', {class: 'bx-key', text: t.clause}) : null);
  const said = t => [...notes.filter(r => r.object === t.object && r.clause === t.clause).map(r => noteView(r, !oneCredit)), ...(!doc.notes && t.note ? [h('div', {class: 'n-note'}, h('p', {}, ...prose(t.note)))] : [])];
  const link = (...kids) => out.push(h('section', {class: 'bx-link'}, ...kids));
  const to = f.to.filter(t => t.object && obj(t.object));
  const isClause = t => t.clause && clauseOf(t.object, t.clause);
  const clauses = to.filter(isClause), defs = [...new Set(to.filter(t => !isClause(t)).map(t => t.object))];
  // Each linked clause: its sentence and its expression, or what failed in it.
  let failedHere = false;
  for (const t of clauses) {
    const mine = FAILING.has(stateOf(t.object)) ? (live.messages[t.object] || []).filter(m => m.clause === t.clause) : [];
    if (mine.length) { failedHere = true; link(to_(t), ...mine.map(m => failureView(t.object, m)), ...said(t)); continue; }
    const c = clauseOf(t.object, t.clause);
    link(to_(t), c.words ? h('p', {class: 'n-sent', text: c.words}) : null, exprView(clauseText(t.object, c)), ...said(t));
  }
  // Then one state for all of them.
  const ids = [...new Set(clauses.map(t => t.object))];
  if (ids.length && !failedHere) {
    const other = ids.find(id => failures(id).length);
    const hollow = clauses.filter(t => stateOf(t.object) === 'hollow' && (live.messages[t.object] || []).some(m => m.clause === t.clause));
    out.push(h('hr', {class: 'bx-rule'}));
    if (other && stateOf(other) === 'refuted') out.push(h('p', {class: 'n-state'}, h('span', {class: 'no', text: VIOLATED})));
    else if (other) out.push(h('p', {class: 'n-state'}, nameLink(other, shortName(other)), h('span', {class: 'no', text: ' does not verify: another clause fails'})));
    else if (hollow.length) for (const t of hollow) out.push(...messagesView(t.object, t.clause));
    else {
      const worst = ids.reduce((a, b) => RANK.indexOf(stateOf(b) || '') < RANK.indexOf(stateOf(a) || '') ? b : a);
      const st = stateView(worst);
      if (st.length && stateOf(worst) === 'assumes') { const d = h('details', {class: 'trust'}, h('summary', {class: 'n-state', 'data-state-of': worst}, ...st), ...trustView(worst)); d.addEventListener('toggle', () => frame()); out.push(d); }
      else if (st.length) out.push(h('p', {class: 'n-state', 'data-state-of': worst}, ...st));
    }
  }
  // A linked definition shows the first doc paragraph and the name, which unfolds.
  for (const id of defs) {
    const t = to.find(t => t.object === id && !isClause(t)), words = firstDocParagraph(id);
    // The definition opens under its sentence, and closes again.
    const whole = h('div', {class: 'bx-whole', hidden: true});
    const more = h('button', {class: 'bx-more', type: 'button', 'aria-expanded': 'false', text: 'Show the definition', onclick: () => {
      whole.hidden = !whole.hidden;
      // Its doc comment is the sentence above, so the definition starts at its first line of code.
      if (!whole.hidden && !whole.firstChild) whole.append(exprView(definitionText(id).replace(/^(?:[ \t]*\/\/\/.*\n)+/, ''), id));
      more.textContent = whole.hidden ? 'Show the definition' : 'Hide the definition'; more.setAttribute('aria-expanded', String(!whole.hidden)); frame();
    }});
    link(to_(t), words ? h('p', {class: 'n-sent'}, ...prose(words)) : null, more, whole, ...said(t));
  }
  const loose = notes.filter(row => !to.some(t => t.object === row.object && t.clause === row.clause));
  if (loose.length) link(...loose.map(r => noteView(r, !oneCredit)));
  for (const t of f.to.filter(t => !obj(t.object))) {
    link(h('p', {class: 'bx-to'}, h('span', {class: 'bx-rel', text: t.relation === 'not stated' ? 'not stated' : 'unresolved link'}), t.name ? ' ' : null, t.name ? h('code', {text: t.name}) : null), t.note ? h('div', {class: 'n-note'}, h('p', {}, ...prose(t.note))) : null);
  }
  if (f.note) link(h('div', {class: 'n-note'}, h('p', {}, ...prose(f.note))));
  if (!to.length) link(h('p', {class: 'bx-none', text: 'No clause or definition is linked to this phrase.'}));
  if (oneCredit) out.push(h('p', {class: 'bx-by', text: credits[0]}));
  // Verus verifies the clause. Whether the clause states what the standard states is for a person to review.
  if (phraseGreen(f)) {
    // The line has its room from the start, so the box is the same height when the answer arrives.
    const line = h('p', {class: 'n-unread'}, '\u00a0');
    Promise.all(ids.map(about)).then(as => {
      const left = ids.filter((_, i) => !(as[i].read || []).some(r => r.current));
      if (left.length) line.replaceChildren('No current review recorded for the specification of ', ...joinNodes(left.map(i => nameLink(i, shortName(i)))));
      else line.hidden = true;
      frame();
    });
    out.push(line);
  }
  return out;
}
// What the database records about an item. The specification is its signature, requires and ensures, or the definition
// of a spec function. References from a body are listed apart, since they cannot change what the item states.
const FACTS = [
  ['Specification dependencies', a => levels(a.specification)],
  ['Referenced in the body', a => levels([a.body || []])],
  ['Trusted items and assumptions', a => levels([a.assumes || []])],
  ['Referenced by', a => levels([a.used_by || [], (a.all_used_by || []).filter(x => !(a.used_by || []).includes(x))])],
  ['Specification history', a => changes(a.changed)],
  ['Identity in the store', a => identity(a)],
];
// The store keys an item by an id that survives renaming, and by a hash of what it states.
function identity(a) {
  const o = obj(a.id);
  if (!o) return [h('p', {class: 'n-quiet', text: 'None.'})];
  const err = h('p', {class: 'no', hidden: true}), input = h('input', {'aria-label': 'New name', value: shortName(a.id), spellcheck: 'false', autocomplete: 'off'});
  const go = () => withName(err.parentNode, async () => {
    const to = input.value.trim();
    if (!to || to === shortName(a.id)) return;
    err.hidden = false; err.className = 'n-quiet'; err.textContent = 'Verus is checking the renamed text';
    try { await api('/api/rename', {object: a.id, to, by: me}); await refresh(); dismiss(); } catch (x) { err.className = 'no'; err.textContent = x.message; }
  });
  input.addEventListener('keydown', e => { if (e.key === 'Enter') go(); });
  return [
    h('p', {}, h('code', {text: '#' + a.id}), ' · the id, kept when the item is renamed or moved'),
    a.hash ? h('p', {}, h('code', {text: '@' + a.hash}), ' · hash of the resolved statement and its specification dependencies. Renaming a bound variable, a comment or a proof body does not change it.') : null,
    o.same_as && obj(o.same_as) ? h("p", {}, "Same meaning as ", nameLink(o.same_as)) : null,
    o.last ? h('p', {class: 'n-quiet', text: `Last changed in version ${o.last.version} by ${o.last.by}, ${rel(o.last.at)} · ${o.revisions} ${o.revisions === 1 ? 'revision' : 'revisions'}`}) : null,
    snapshot ? null : h('div', {class: 'ask'}, input, h('button', {class: 'btn', type: 'button', onclick: go, text: 'Rename everywhere'})), err];
}
function levels(ls) {
  const [direct = [], ...more] = ls || [], rest = more.flat();
  if (!direct.length) return [h('p', {class: 'n-quiet', text: 'None.'})];
  return [h('p', {}, ...joinNodes(direct.map(x => nameLink(x)))), rest.length ? h('p', {class: 'n-quiet'}, 'Transitively: ', ...joinNodes(rest.map(x => nameLink(x)))) : null].filter(Boolean);
}
function changes(cs) {
  if (!cs || !cs.length) return [h('p', {class: 'n-quiet', text: 'No recorded change.'})];
  return cs.slice(-6).reverse().map(c => h('p', {text: `Version ${c.version}, ${c.by}, ${rel(c.at)}: ${c.why || 'edited'}.${c.itself ? '' : ' This item’s own specification is unchanged; a specification dependency changed.'}`}));
}
function askView() {
  const id = sel.p || sel.o;
  const out = [];
  if (sel.p) out.push(h('p', {class: 'n-name', text: [obj(sel.p)?.section, obj(sel.p)?.phrases[sel.n]?.text].filter(Boolean).join(' · ')}));
  else out.push(h('p', {class: 'n-name', text: sel.c ? `${fullName(sel.o)}, ${clauseOf(sel.o, sel.c)?.words || sel.c}` : fullName(sel.o)}));
  // A phrase is asked about through what states it.
  const target = sel.p && sel.n != null ? obj(sel.p)?.phrases[sel.n]?.to.find(t => t.object)?.object : null;
  const asked = target || id;
  const clause = sel.c || (target ? obj(sel.p).phrases[sel.n].to.find(t => t.object === target)?.clause : null);
  const at = {object: asked, clause, version: doc.version};
  if (target) Object.assign(at, {passage: sel.p, phrase: sel.n});
  for (const r of doc.notes || []) {
    if (r.object !== asked || r.clause !== clause) continue;
    if (target ? r.passage !== sel.p || r.phrase !== sel.n : r.passage && !clause) continue;
    if (r.passage && !target) {
      const phrase = obj(r.passage)?.phrases[r.phrase];
      const link = phrase?.to.find(t => t.object === asked && t.clause === clause);
      out.push(h('p', {class: 'n-quote', text: [r.quote || phrase?.text, link?.relation].filter(Boolean).join(' · ')}));
    }
    out.push(noteView(r));
  }
  // One line each; one is open at a time.
  const qs = FACTS.map(([q]) => {
    const d = h('details', {class: 'qa'}, h('summary', {class: 'qa__q', text: q}), h('div', {class: 'qa__a'}, h('p', {class: 'n-quiet', text: 'Loading'})));
    d.addEventListener('toggle', () => { if (d.open) for (const x of qs) if (x !== d) x.open = false; frame(); });
    return d;
  });
  const st = sel.o && !sel.c ? stateView(sel.o) : [];
  if (st.length) out.push(h('p', {class: 'n-state', 'data-state-of': sel.o}, ...st));
  if (obj(asked)?.kind !== 'passage') out.push(h('div', {class: 'qas'}, ...qs));
  about(asked).then(a => { FACTS.forEach(([, f], i) => $('.qa__a', qs[i]).replaceChildren(...f(a).filter(k => k != null && k !== false))); frame(); });
  if (snapshot) return out;
  const input = h('input', {'aria-label': 'Question for Claude', placeholder: 'Question for Claude', value: sel.question || ''});
  const answer = h('div', {class: 'answer', 'aria-live': 'polite'});
  const go = async () => {
    const q = input.value.trim();
    if (!q) return;
    const id = crypto.randomUUID?.() || String(Date.now()), words = h('p', {class: 'n-quiet', text: 'Waiting for Claude'});
    answer.replaceChildren(words);
    // The words as they are written; the finished answer replaces them.
    let got = '';
    streams.set(id, a => { got = a.reset ? '' : got + (a.delta || ''); if (got) { words.className = ''; words.textContent = got; frame(); } });
    frame();
    try {
      const r = await api('/api/ask', {object: asked, clause: clause || null, question: q, id});
      answer.replaceChildren(h('p', {text: r.answer}));
      if (r.used?.length) answer.append(h('p', {class: 'n-quiet'}, 'Items cited: ', ...joinNodes(r.used.map(u => nameLink(u)))));
      if (obj(asked)?.kind !== 'passage') {
        const save = h('button', {class: 'btn', type: 'button', text: 'Keep as a note', onclick: async () => {
          save.disabled = true;
          try {
            const row = await api('/api/note', {...at, text: r.answer, by: r.model || 'Claude'});
            save.replaceWith(noteView(row));
            await refresh();
          } catch (err) { save.disabled = false; answer.append(h('p', {class: 'no', text: err.message})); }
          frame();
        }});
        answer.append(save);
      }
    } catch (x) { answer.replaceChildren(h('p', {text: x.message})); }
    streams.delete(id);
    frame();
  };
  input.addEventListener('keydown', e => { if (e.key === 'Enter') go(); });
  out.push(h('div', {class: 'ask'}, input, h('button', {class: 'btn', type: 'button', onclick: go, text: 'Ask'})), answer);
  if (sel.o && !sel.c && ['function', 'lemma', 'definition'].includes(obj(sel.o)?.kind)) { const of = sel.o; out.push(h('button', {class: 'btn', type: 'button', onclick: () => { setView({kind: 'spec', of}); goTo(of); }, text: 'Show only its specification'})); }
  if (sel.o && !sel.c) out.push(reviewView(sel.o));
  return out;
}
const streams = new Map();  // question id -> where its words go as they arrive
const point = a => a ? ['after ', h('code', {text: a})] : ['at the start of the body'];
const HOLDS = {
  true: a => ['Verified ', ...point(a)],
  false: a => ['Negation verified ', ...point(a)],
  unproved: a => ['Neither the assertion nor its negation verifies ', ...point(a)],
  unreachable: a => ['Both the assertion and its negation verify ', ...point(a), ': the context there is contradictory'],
};

function box(show) { const el = $('#box'); el.hidden = !show; if (!show) el.replaceChildren(); }
function renderBox() {
  const el = $('#box');
  // Never rebuild under someone typing in the box.
  const key = JSON.stringify([sel, doc?.version, live.states, live.messages, sel?.p && doc.notes?.filter(r => r.passage === sel.p)]);
  if (!el.hidden && (key === renderBox.key || sel && el.contains(document.activeElement) && document.activeElement.tagName === 'INPUT')) { light(); frame(); return; }
  renderBox.key = key;
  const body = !doc || !sel ? null : sel.ask ? askView() : sel.p && sel.n != null ? phraseView(sel.p, sel.n) : null;
  box(!!body?.length);
  if (body?.length) el.replaceChildren(h('div', {class: 'box__top'}, h('button', {class: 'box__home', type: 'button', text: sel.p ? 'Back to this phrase' : sel.c ? 'Back to this clause' : `Back to ${shortName(sel.o)}`, onclick: () => showSel()})), ...body);
  el.classList.remove('is-away', 'is-cut');
  light(); placeBox(); cutMark(); drawLines();
}

document.addEventListener('click', e => {
  const u = e.target.closest('[data-unfold]');
  if (u) { unfoldName(u); return; }
  const n = e.target.closest('[data-name]');
  if (n) { if (view?.kind === 'reqs') openFromReqs(n.dataset.name); else goTo(n.dataset.name, null, !!n.closest('#box') && !!sel?.p && !sel.ask); return; }
  const ph = e.target.closest('#box [data-phrase]');
  if (ph) { const [p, k] = ph.dataset.phrase.split('|'); choose({p, n: +k}, phraseEl(p, k)); settle(() => { const r = phraseEl(p, k).getBoundingClientRect(); return r.top < 60 || r.bottom > innerHeight ? r.top - innerHeight / 3 : 0; }); return; }
  // A click anywhere that is not text to work with closes the box.
  if (!e.target.closest('#box, #ends, .ph, .cm-editor, button, input, a, summary')) dismiss();
});
document.addEventListener('mouseover', e => {
  const ph = e.target.closest?.('#doc .ph'), cl = !ph && e.target.closest?.('#doc [data-clause]');
  const next = ph ? {p: ph.dataset.p, n: +ph.dataset.n} : cl ? {o: cl.closest('.cell').dataset.cell, c: cl.dataset.clause} : null;
  if (JSON.stringify(next) === JSON.stringify(hover)) return;
  hover = next;
  light(); drawLines();
});

addEventListener('popstate', e => {
  sel = e.state?.sel !== undefined ? e.state.sel : readAddress();
  setView(e.state && 'view' in e.state ? e.state.view : readView(), 'quiet');
  anchor = null; boxAt = null;
  $('#back').hidden = true;
  if (e.state?.y != null) { const y = e.state.y; settle(() => y - scrollY, 2); } else showSel();
  if (e.state?.active && $(`.cell[data-cell="${CSS.escape(e.state.active)}"]`)) { const y = e.state.y ?? scrollY; activate(e.state.active); scrollTo({top: y, behavior: 'instant'}); }
  renderBox();
});
function showSel() {
  const to = findAnchor(), selected = sel;
  if (sel?.o && !sel.c) activate(sel.o);
  if (to) settle(() => {
    const r = rectsOf(to)[0];
    if (!r || sel !== selected) return 0;
    // Returning from Requirements reflows all the editors. Place the card against the newly measured phrase.
    if (sel?.p) { boxAt = null; frame(); return r.top - innerHeight / 3; }
    return r.top < 60 || r.bottom > innerHeight - 8 ? r.top - innerHeight / 3 : 0;
  });
}
let resizing = 0;
addEventListener('resize', () => { fitMaths($('#doc')); clearTimeout(resizing); resizing = setTimeout(() => { boxAt = null; placeBox(); drawLines(); }, 120); });

// ---- Versions arriving ------------------------------------------------------------------------------------------------------

let fetching = null, again = false;
async function refresh() {
  if (fetching) { again = true; return fetching; }
  fetching = (async () => {
    do {
      again = false;
      const d = await api('/api/document');
      if (!doc || d.version >= doc.version) apply(d);
    } while (again);
    fetching = null;
  })();
  return fetching;
}
let rendered = '';  // the order the cells on screen were built from
function apply(d) {
  const first = !doc;
  if (first && snapshot) $('#doc').replaceChildren();
  doc = d;
  phrasesOf.at = null;
  aboutCache.clear();
  live = {states: d.states || {}, messages: d.messages || {}, working: d.working || {}, compiles: d.compiles !== false, proposals: d.proposals || []};
  indexNames();
  const root = obj(rootOf());
  const now = JSON.stringify([doc.blocks, doc.rest, doc.blocks.map(b => obj(b)?.kind === 'passage' ? obj(b) : 0), root?.statement, root?.assumes]);
  if (now !== rendered) { rendered = now; renderDoc(); }
  for (const ed of eds.values()) ed.sync();
  refreshGreen();
  if (first) {
    const title = doc.title || (doc.source || '').replace(/\.?\s*https?:\S+$/, '');
    const link = (doc.source || '').match(/https?:\S+$/)?.[0];
    document.title = title || 'Notebook'; $('#title').replaceChildren(link ? h('a', {href: link, target: '_blank', rel: 'noopener', title: link, text: title}) : title);
    sel = readAddress(); view = readView();
    if (view?.kind === 'spec' && !obj(view.of)) view = null;
    history.replaceState({sel, view}, '', location.href);
    paintTop.key = null; paintTop();
    showSel();
  }
  renderBox();
}
function onNews(n) {
  if (n?.answer) streams.get(n.answer.id)?.(n.answer);
  if (!n || !n.version || !doc || !n.states && (n.answer || n.step)) return;
  if (n.version > doc.version) return refresh();
  if (n.version < doc.version) return;
  // The same version, read further by the store since: fetch it again.
  if (n.removed?.length || Object.entries(n.states || {}).some(([id, s]) => !doc.objects[id] || s == null)) return refresh();
  const resolved = Object.entries(n.states || {}).some(([id, s]) => live.states[id] === 'recheck' && s !== 'recheck');
  const states = n.delta ? {...live.states, ...n.states} : n.states || {};
  const messages = n.delta ? {...live.messages, ...n.messages} : n.messages || {};
  if (n.delta) for (const [id, ms] of Object.entries(n.messages || {})) if (!ms?.length) delete messages[id];
  if ('run' in n) doc.run = n.run;
  live = {states, messages, working: n.working ?? live.working, compiles: n.compiles ?? live.compiles, proposals: n.proposals ?? live.proposals};
  for (const ed of eds.values()) ed.sync();
  aboutCache.clear();
  refreshGreen();
  renderBox();
  // Refresh ranges, dependencies, notes and last accepted text after Verus has read the edit.
  if (resolved || n.refresh) refresh();
}

async function open() {
  for (const k of snapshot ? ['ask'] : ['run', 'add', 'remove', 'ask']) ICON[k] = await (await fetch(`borrowed/jupyterlab/${k}.svg`)).text();
  ICON.assert = '<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M7 4v16M7 12h10" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"/></svg>';  // the turnstile
  const health = () => api('/api/status').then(status => {
    const error = status.verus?.ok === false ? status.verus.error || 'Check the Verus installation.' : null;
    if (error !== verifierError) { verifierError = error; if (doc) paintTop(); }
  }).catch(() => {});
  if (snapshot) $('#doc').textContent = 'Loading the SHA-256 notebook…';
  else health();
  try { await refresh(); }
  catch (e) {
    if (snapshot) {
      $('#doc').replaceChildren(h('p', {class: 'error'}, 'Could not open the notebook. ', h('a', {href: repository, text: 'Read the proof on GitHub'})));
      throw e;
    }
    if (e.status !== 503) throw e;
    $('#kernel').textContent = 'Verus unavailable';
    $('#top').classList.add('cut');
    $('#doc').replaceChildren(h('p', {class: 'error', text: e.message}));
    return;
  }
  if (!snapshot) {
    window.addEventListener('focus', health);
    const events = new EventSource('/api/events');
    events.onmessage = e => { if (cut) { cut = false; refresh().then(paintTop); } onNews(JSON.parse(e.data)); };
    events.onerror = () => { cut = true; paintTop(); };
  }
  await document.fonts.ready;
  fitMaths($('#doc')); for (const ed of eds.values()) measureSoon(ed);
  frame();
}
open();

// For the tests in page/test.
window.__page = {get doc() { return doc; }, get live() { return live; }, get stale() { return stale; }, eds, split, get sel() { return sel; }, get lines() { return drawn; }, get active() { return active; }, get view() { return view; }, setView, rootOf, specClosure, news: onNews, stateOf};
