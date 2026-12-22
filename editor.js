// One code cell's editor: CodeMirror 6 (borrowed/codemirror), taught Verus and what the store knows about the text.
import {EditorView, keymap, lineNumbers, highlightActiveLine, highlightActiveLineGutter, highlightSpecialChars, drawSelection, dropCursor, hoverTooltip, Decoration, tooltips,
  EditorState, StateField, StateEffect, Annotation, Transaction, Prec,
  StreamLanguage, HighlightStyle, syntaxHighlighting, bracketMatching, matchBrackets, indentOnInput, indentUnit, codeFolding, foldGutter, foldService, foldEffect, unfoldEffect, foldedRanges,
  defaultKeymap, history, historyKeymap, indentWithTab,
  autocompletion, closeBrackets, closeBracketsKeymap, completionKeymap, completionStatus, highlightSelectionMatches, setDiagnostics, lintGutter, simpleMode, tags} from './borrowed/codemirror/codemirror.js';

// ---- Verus, starting from CodeMirror's Rust mode (@codemirror/legacy-modes, mode/rust.js, MIT) -----------------
// Added: Verus's own words, spec operators (==>, =~=), the property! macro's headings, and "key: sentence" labels.
// The token classes are the ones VS Code's Light+ and Dark+ themes tell apart with rust-analyzer running: control flow, declarations,
// functions, types and namespaces, constants, variables.

const VERUS = 'spec proof exec open closed uninterp broadcast tracked ghost requires ensures invariant invariant_except_break decreases recommends returns opens_invariants no_unwind via when by assert assume reveal reveal_with_fuel hide forall exists choose implies old final is has'.split(' ');
const FLOW = 'break continue do else for if in loop match return while yield await'.split(' ');
const CLAUSE = 'requires ensures invariant invariant_except_break decreases recommends returns'.split(' ');
export const WORDS = 'as async await box break const continue crate do dyn else enum extern fn for final if impl in loop macro match mod move mut pub ref return self static struct super trait type union unsafe use where while yield let true false'.split(' ').concat(VERUS);
const LABEL = /"[a-z0-9_]+: (?:[^"\\]|\\.)*"/;
const verus = StreamLanguage.define({...simpleMode({
  start: [
    {regex: /[ \t]*(?:on entry|on return|requires|ensures|implementation)(?= \{)/, sol: true, token: 'flow'},
    {regex: LABEL, token: 'labelName'},
    {regex: /b?"/, token: 'string', next: 'string'},
    {regex: /b?r"/, token: 'string', next: 'string_raw'},
    {regex: /b?'(?:[^'\\]|\\(?:[nrt0'"\\]|x[\da-fA-F]{2}|u\{[\da-fA-F_]{1,6}\}))'/, token: 'string'},
    {regex: /'[a-z_]\w*/, token: 'typeName'},
    {regex: /0(?:b[01_]+|o[0-7_]+|x[0-9a-fA-F_]+)(?:[ui](?:8|16|32|64|128|size)|int|nat)?|[0-9][0-9_]*(?:\.[0-9_]+)?(?:[ui](?:8|16|32|64|128|size)|int|nat|f32|f64)?/, token: 'number'},
    {regex: /\b(fn|mod)(\s+)([a-zA-Z_]\w*)/, token: ['keyword', null, 'named']},
    {regex: new RegExp(`(?:${FLOW.concat(CLAUSE).join('|')})\\b`), token: 'flow'},
    {regex: new RegExp(`(?:${WORDS.join('|')})\\b`), token: 'keyword'},
    {regex: /#!?\[[^\]]*\]/, token: 'meta'},
    {regex: /\/\/\/.*/, token: 'docComment'},
    {regex: /\/\/.*/, token: 'comment'},
    {regex: /\/\*/, token: 'comment', next: 'comment'},
    {regex: /[a-zA-Z_]\w*!(?!=)/, token: 'macroName'},
    {regex: /(?:[ui](?:8|16|32|64|128|size)|int|nat|bool|char|str|f32|f64)\b/, token: 'typeName'},
    {regex: /[A-Z]\w*[a-z]\w*/, token: 'typeName'},
    {regex: /[A-Z][A-Z0-9_]+\b/, token: 'constant'},
    {regex: /[A-Z]\b/, token: 'typeName'},
    {regex: /[a-z_]\w*(?=::<|\()/, token: 'call'},
    {regex: /[a-z_]\w*(?=::)/, token: 'typeName'},
    {regex: /[a-zA-Z_]\w*/, token: 'variableName'},
    {regex: /[-+\/*=<>!&|^~%@]+/, token: 'operator'},
    {regex: /[\{\[\(]/, indent: true},
    {regex: /[\}\]\)]/, dedent: true},
  ],
  string: [{regex: /"/, token: 'string', next: 'start'}, {regex: /(?:[^\\"]|\\(?:.|$))*/, token: 'string'}],
  string_raw: [{regex: /"/, token: 'string', next: 'start'}, {regex: /[^"]*/, token: 'string'}],
  comment: [{regex: /.*?\*\//, token: 'comment', next: 'start'}, {regex: /.*/, token: 'comment'}],
  languageData: {name: 'verus', dontIndentStates: ['comment'], indentOnInput: /^\s*[\}\]\)]$/, commentTokens: {line: '//', block: {open: '/*', close: '*/'}}, closeBrackets: {brackets: ['(', '[', '{', '"']}},
}), tokenTable: {named: tags.definition(tags.variableName), call: tags.function(tags.variableName), docComment: tags.docComment, flow: tags.controlKeyword, constant: tags.constant(tags.variableName)}});
const colours = HighlightStyle.define([
  {tag: tags.keyword, class: 't-key'}, {tag: tags.controlKeyword, class: 't-flow'}, {tag: tags.typeName, class: 't-type'}, {tag: tags.definition(tags.variableName), class: 't-def'}, {tag: tags.function(tags.variableName), class: 't-call'},
  {tag: tags.constant(tags.variableName), class: 't-const'}, {tag: tags.variableName, class: 't-var'},
  {tag: tags.number, class: 't-num'}, {tag: tags.string, class: 't-str'}, {tag: tags.labelName, class: 't-label'}, {tag: tags.macroName, class: 't-mac'},
  {tag: tags.meta, class: 't-meta'}, {tag: tags.docComment, class: 't-doc'}, {tag: tags.comment, class: 't-com'}, {tag: tags.operator, class: 't-op'},
]);

// ---- What the store knows, drawn on the text -----------------------------------------------------------------------

export const remote = Annotation.define();      // this change came from the server
const setFacts = StateEffect.define();          // {clauses: [{key, from, to}]}
const setLit = StateEffect.define();            // {lit: Set, hov: Set} of "c:key" and "o:id"
const setUnneeded = StateEffect.define();      // [{from, to}]: ranges of the body Verus verifies the item without
const setVerified = StateEffect.define();       // the text Verus last verified for this item, or null when the page has not seen one
const PIECE = /(\/\/[^\n]*)|("(?:[^"\\]|\\.)*")|('(?:[^'\\]|\\.)')|([A-Za-z_]\w*)|([{}()[\]])/g;

// Which lines of `now` are not in `was`, and how many lines of `was` are gone: a longest common subsequence over whole lines.
function linesChanged(was, now) {
  const a = was.split('\n'), b = now.split('\n'), changed = new Set();
  let head = 0, tail = 0;
  while (head < a.length && head < b.length && a[head] === b[head]) head++;
  while (tail < a.length - head && tail < b.length - head && a[a.length - 1 - tail] === b[b.length - 1 - tail]) tail++;
  const n = a.length - head - tail, m = b.length - head - tail, L = Array.from({length: n + 1}, () => new Int32Array(m + 1));
  for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--) L[i][j] = a[head + i] === b[head + j] ? L[i + 1][j + 1] + 1 : Math.max(L[i + 1][j], L[i][j + 1]);
  // Within one run of differing lines, a line that is gone pairs with a line that is new: that is one line that differs.
  let i = 0, j = 0, removed = 0, gone = 0, fresh = 0;
  const close = () => { removed += Math.max(0, gone - fresh); gone = fresh = 0; };
  while (i < n || j < m) {
    if (i < n && j < m && a[head + i] === b[head + j]) { close(); i++; j++; }
    else if (i < n && (j === m || L[i + 1][j] >= L[i][j + 1])) { gone++; i++; }
    else { fresh++; changed.add(head + j++); }
  }
  close();
  return {changed, removed};
}

const factsField = nameAt => {
  const draw = (state, v) => {
    const out = [], text = state.doc.toString(), depth = [];
    const add = (from, to, spec) => { if (from < to) out.push(Decoration.mark(spec).range(from, to)); };
    const cls = k => (v.lit.has(k) ? ' lit' : '') + (v.hov.has(k) ? ' hov' : '');
    for (const c of v.clauses) add(c.from, c.to, {class: 'clause' + cls('c:' + c.key), attributes: {'data-clause': c.key}});
    // Faded as VS Code fades code a diagnostic tags unnecessary.
    for (const r of v.unneeded) add(r.from, Math.min(r.to, text.length), {class: 'unneeded', attributes: {title: 'Verus verifies this item with this range deleted. Each range was checked alone.'}});
    for (const m of text.matchAll(PIECE)) {
      if (m[2]) {
        // A clause's label is the string "key: sentence". The key is the clause's name, so it takes the colour of a property name.
        const l = /^"([a-z0-9_]+): /.exec(m[2]);
        if (l) add(m.index + 1, m.index + 1 + l[1].length, {class: 'lb-key'});
        continue;
      }
      if (m[5]) {
        // Bracket pairs take three colours in turn by depth, as VS Code's editor.bracketPairColorization does.
        const open = '([{'.includes(m[5]);
        if (open) depth.push(m[5]);
        const fits = open || depth.length && '([{'.indexOf(depth[depth.length - 1]) === ')]}'.indexOf(m[5]);
        if (!open && fits) depth.pop();
        add(m.index, m.index + 1, {class: fits ? `bp${(open ? depth.length - 1 : depth.length) % 3}` : 'bp-none'});
        continue;
      }
      if (!m[4]) continue;
      const id = nameAt(text, m.index, m.index + m[4].length);
      if (id) add(m.index, m.index + m[4].length, {class: 'nm' + cls('o:' + id), attributes: {'data-obj': id}});
    }
    // Each line carries its indent: a wrapped line continues at the same indent, and an indent guide stands at every four columns of it.
    // An empty line takes the smaller indent of the lines round it, so a guide runs unbroken through a block.
    // A line that differs from the text Verus last verified is marked at its left edge, as an editor marks a line changed since the last commit.
    const diff = v.verified != null && v.verified !== text ? linesChanged(v.verified, text) : {changed: new Set(), removed: 0};
    const leads = [];
    for (let n = 1; n <= state.doc.lines; n++) { const t = state.doc.line(n).text; leads.push(t.trim() ? t.match(/^ */)[0].length : -1); }
    for (let n = 0; n < leads.length; n++) {
      let lead = leads[n];
      if (lead < 0) {
        let a = n, b = n;
        while (a >= 0 && leads[a] < 0) a--;
        while (b < leads.length && leads[b] < 0) b++;
        lead = a < 0 || b >= leads.length ? 0 : Math.min(leads[a], leads[b]);
        out.push(Decoration.line({attributes: {style: `--lead:0ch;--guides:${lead - lead % 4}ch`}, ...(diff.changed.has(n) ? {class: 'chg'} : {})}).range(state.doc.line(n + 1).from));
      }
      else out.push(Decoration.line({attributes: {style: `--lead:${lead}ch;--guides:${lead - lead % 4}ch`}, ...(diff.changed.has(n) ? {class: 'chg'} : {})}).range(state.doc.line(n + 1).from));
    }
    return {...v, differs: {changed: diff.changed.size, removed: diff.removed}, marks: Decoration.set(out, true)};
  };
  return StateField.define({
    create: state => draw(state, {clauses: [], unneeded: [], lit: new Set(), hov: new Set(), verified: null}),
    update(v, tr) {
      let next = v;
      if (tr.docChanged) next = {...next, clauses: v.clauses.map(c => ({...c, from: tr.changes.mapPos(c.from, 1), to: tr.changes.mapPos(c.to, -1)})).filter(c => c.from < c.to), unneeded: []};
      for (const e of tr.effects) { if (e.is(setFacts)) next = {...next, clauses: e.value.clauses}; if (e.is(setLit)) next = {...next, ...e.value}; if (e.is(setVerified)) next = {...next, verified: e.value}; if (e.is(setUnneeded)) next = {...next, unneeded: e.value}; }
      return next === v ? v : draw(tr.state, next);
    },
    provide: f => EditorView.decorations.from(f, v => v.marks),
  });
};

// ---- Folding -------------------------------------------------------------------------------------------------------

const braces = foldService.of((state, from, to) => {
  const line = state.doc.lineAt(from), end = line.text.trimEnd();
  if (!/[{[(]$/.test(end)) return null;
  const at = line.from + end.length - 1, m = matchBrackets(state, at, 1);
  return m?.matched && m.end && state.doc.lineAt(m.end.from).number > line.number + 1 ? {from: at + 1, to: m.end.from} : null;
});
// Deleting beside a fold opens it and removes nothing, so no unseen text goes.
const foldsAreKept = EditorState.transactionFilter.of(tr => {
  if (!tr.isUserEvent('delete')) return tr;
  const open = [], folds = foldedRanges(tr.startState);
  tr.changes.iterChangedRanges((a, b) => folds.between(a, b, (from, to) => { if (a < to && b > from) open.push(unfoldEffect.of({from, to})); }));
  return open.length ? {effects: open} : tr;
});

// ---- The editor -----------------------------------------------------------------------------------------------------

export function makeView({parent, text, label, readOnly = false, nameAt, isHint, describe, complete, keys, margins, onChange, onMove, onFocus, onBlur}) {
  const facts = factsField(nameAt);
  const chevron = open => { const e = document.createElement('span'); e.className = open ? 'chev open' : 'chev'; e.title = open ? 'Fold' : 'Unfold'; return e; };
  const view = new EditorView({parent, state: EditorState.create({doc: text, extensions: [
    EditorState.readOnly.of(readOnly), EditorView.editable.of(!readOnly),
    readOnly ? EditorView.contentAttributes.of({tabindex: '0'}) : [],
    Prec.highest(keymap.of(keys)),
    lineNumbers(), foldGutter({markerDOM: chevron}), lintGutter(), highlightSpecialChars(), history(), drawSelection(), dropCursor(),
    codeFolding({
      preparePlaceholder: (state, range) => isHint(range) ? 'proof …' : '…',
      placeholderDOM: (view, onclick, words) => { const e = document.createElement('span'); e.className = 'fold'; e.textContent = words; e.title = 'Unfold'; e.onclick = onclick; return e; },
    }), braces, foldsAreKept,
    verus, syntaxHighlighting(colours), facts, indentUnit.of('    '), EditorState.tabSize.of(4), indentOnInput(), bracketMatching(), closeBrackets(), EditorView.lineWrapping,
    highlightActiveLine(), highlightActiveLineGutter(), highlightSelectionMatches({minSelectionLength: 2}),
    autocompletion({override: [complete], icons: false}),
    hoverTooltip((view, pos) => {
      const word = view.state.wordAt(pos);
      const id = word && nameAt(view.state.doc.toString(), word.from, word.to);
      const dom = id && describe(id);
      return dom ? {pos: word.from, end: word.to, above: false, create: () => ({dom})} : null;
    }, {hoverTime: 450}),
    EditorView.scrollMargins.of(margins), tooltips({position: 'fixed', parent: document.body}),
    EditorView.contentAttributes.of({'aria-label': label, spellcheck: 'false', autocapitalize: 'off', autocorrect: 'off', translate: 'no'}),
    keymap.of([...closeBracketsKeymap, ...completionKeymap, ...historyKeymap, ...defaultKeymap, indentWithTab]),
    EditorView.updateListener.of(u => {
      if (u.docChanged && !u.transactions.some(t => t.annotation(remote))) onChange();
      if (u.selectionSet || u.docChanged) onMove();
      if (u.focusChanged) (u.view.hasFocus ? onFocus : onBlur)();
    }),
  ]})});
  return Object.assign(view, {facts});
}

export const completing = view => completionStatus(view.state) != null;
export const clausesOf = view => view.state.field(view.facts).clauses;
// The text Verus last verified, and how far the text in the editor is from it: {changed, removed} in whole lines.
export const tellVerified = (view, text) => { if (view.state.field(view.facts).verified !== text) view.dispatch({effects: setVerified.of(text)}); };
export const differs = view => view.state.field(view.facts).differs;
export const tellUnneeded = (view, ranges) => { if (JSON.stringify(view.state.field(view.facts).unneeded) !== JSON.stringify(ranges)) view.dispatch({effects: setUnneeded.of(ranges)}); };
export const tellFacts = (view, clauses) => view.dispatch({effects: setFacts.of({clauses: clauses.map(c => ({key: c.key, from: c.start, to: c.end}))})});
export function tellLit(view, lit, hov) {
  const now = view.state.field(view.facts), same = (a, b) => a.size === b.size && [...a].every(x => b.has(x));
  if (!same(now.lit, lit) || !same(now.hov, hov)) view.dispatch({effects: setLit.of({lit, hov})});
}
// Verus's rejections as the editor's own problems: a red underline, a mark in the gutter, the words on hover.
export const tellProblems = (view, problems) => view.dispatch(setDiagnostics(view.state, problems.map(p => ({from: p.from, to: Math.max(p.from, p.to), severity: 'error', message: p.text, source: 'Verus'}))));
// CodeMirror draws and measures only the lines near the window and guesses the height of the rest, so a cell changed height the first
// time it came on screen. Its print mode draws and measures every line; one pass in that mode leaves the true height of each line in
// its height map.
export function measureWhole(view) {
  const s = view.viewState;
  if (!s || !view.dom.isConnected) return;
  s.printing = true;
  try { view.measure(); } finally { s.printing = false; }
}
export function fold(view, ranges) {
  if (ranges.length) view.dispatch({effects: ranges.map(r => foldEffect.of(r))});
}
export function unfold(view, ranges, exact) {
  const open = [];
  for (const r of ranges) foldedRanges(view.state).between(r.from, r.to, (from, to) => { if (!exact || from === r.from && to === r.to) open.push(unfoldEffect.of({from, to})); });
  if (open.length) view.dispatch({effects: open});
}
export function foldsIn(view) { const out = []; foldedRanges(view.state).between(0, view.state.doc.length, (from, to) => { out.push({from, to}); }); return out; }
// The server's text, put in as the smallest change, so the caret and anything folded stay where they are.
export function takeText(view, text) {
  const old = view.state.doc.toString();
  if (old === text) return;
  let a = 0, b = 0;
  while (a < old.length && a < text.length && old[a] === text[a]) a++;
  while (b < old.length - a && b < text.length - a && old[old.length - 1 - b] === text[text.length - 1 - b]) b++;
  view.dispatch({changes: {from: a, to: old.length - b, insert: text.slice(a, text.length - b)}, annotations: [remote.of(true), Transaction.addToHistory.of(false)]});
}

// A stretch of a cell's text as something a line or a box can stand beside, whether or not it is drawn just now.
export class Spot {
  constructor(view, from, to) { Object.assign(this, {view, from, to}); }
  get isConnected() { return this.view.dom.isConnected; }
  getClientRects() {
    const {view} = this, doc = view.state.doc, out = [], end = Math.min(this.to, doc.length);
    for (let line = doc.lineAt(Math.min(this.from, doc.length)); ; line = doc.line(line.number + 1)) {
      const lead = line.text.match(/^\s*/)[0].length;
      const a = Math.max(this.from, line.from + lead), b = Math.min(end, line.from + line.text.trimEnd().length);
      if (a <= b) {
        const p = view.coordsAtPos(a, 1), q = view.coordsAtPos(b, -1);
        if (p && q && Math.abs(p.top - q.top) < 3) out.push(new DOMRect(p.left, p.top, Math.max(1, q.right - p.left), p.bottom - p.top));
        else if (p && q) { const r = view.contentDOM.getBoundingClientRect().right; out.push(new DOMRect(p.left, p.top, Math.max(1, r - p.left), p.bottom - p.top), new DOMRect(p.left, q.top, Math.max(1, q.right - p.left), q.bottom - q.top)); }
        else { const block = view.lineBlockAt(a), r = view.contentDOM.getBoundingClientRect(); out.push(new DOMRect(r.left, view.documentTop + block.top, 40, view.defaultLineHeight)); }
      }
      if (line.to >= end || line.number === doc.lines) break;
    }
    return out;
  }
}
