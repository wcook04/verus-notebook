// Drives the notebook in a real Chrome against a running server.py with a scratch store (it edits the store).
//   npm install --prefix page/test        once, for Playwright; the checks use the installed Google Chrome
//   SHOTS=folder node page/test/run.mjs [http://localhost:8741]
// SECTIONS=1,1b,13 runs only those sections. Parts run at the same time need a server and a store each.
// PLAYWRIGHT_FROM names a package.json whose node_modules already has Playwright, in place of the install.
// Exit 1 if any check fails.
import {createRequire} from 'node:module';
const {chromium} = process.env.PLAYWRIGHT_FROM ? createRequire(process.env.PLAYWRIGHT_FROM)('playwright') : await import('playwright');

const URL = process.argv[2] || 'http://localhost:8741', SHOTS = process.env.SHOTS;
const results = [];
const check = (name, ok, detail = '') => { results.push({name, ok: !!ok}); console.log(`${ok ? 'pass' : 'FAIL'}  ${name}${detail ? '  ' + detail : ''}`); };
const sleep = ms => new Promise(r => setTimeout(r, ms));
async function api(path, body) {
  const r = await fetch(URL + path, body ? {method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify(body)} : {});
  return {status: r.status, json: await r.json().catch(() => ({}))};
}
const current = async () => (await api('/api/document')).json;
async function settled(timeout = 150000) {
  for (const t = Date.now(); Date.now() - t < timeout; await sleep(250)) { const d = await current(); if (!Object.values(d.states).includes('recheck')) return d; }
  throw new Error('Verus did not settle');
}
const byName = (d, name) => Object.values(d.objects).find(o => o.name === name);
const OK = ['proved', 'assumes'];

const browser = await chromium.launch({channel: 'chrome'});
const ctx = await browser.newContext({viewport: {width: 1440, height: 900}});
await ctx.addInitScript(() => localStorage.setItem('reader-name', 'Test'));
const page = await ctx.newPage();
const errors = [], sent = [];
page.on('pageerror', e => errors.push(String(e.stack || e)));
page.on('console', m => { if (m.type() === 'error' && !/409/.test(m.text())) errors.push(m.text()); });
page.on('request', r => { if (r.method() === 'POST' && r.url().endsWith('/api/edit')) sent.push(JSON.parse(r.postData())); });
const shot = async name => { if (SHOTS) await page.screenshot({path: `${SHOTS}/${name}.png`}); };

const cell = id => page.locator(`.cell[data-cell="${id}"]`);
const textOf = id => page.evaluate(id => __page.eds.get(id).text, id);
const stateOf = id => page.evaluate(id => document.querySelector(`.cell[data-cell="${id}"]`).dataset.state, id);
const green = async id => OK.includes(await stateOf(id));
const caret = async (id, at) => { await page.evaluate(([id, at]) => { const v = __page.eds.get(id).view; v.focus(); v.dispatch({selection: {anchor: at}, scrollIntoView: true}); }, [id, at]); await sleep(60); };
const rest = async () => { await page.evaluate(() => document.activeElement?.blur()); await page.keyboard.press('Escape'); await sleep(250); };
const waitState = (id, s) => page.waitForFunction(([id, s]) => s.includes(__page.live.states[id]) && !__page.stale.has(id), [id, s], {timeout: 120000});
const load = async (path = '/') => { await page.goto(URL + path); await page.waitForFunction(() => window.__page?.eds.size > 50); await page.evaluate(() => document.fonts.ready); await sleep(500); };
// A press on the page itself, clear of the text and the explanation: what a reader does to put the explanation away.
const pressPage = async () => {
  const at = await page.evaluate(() => { for (let y = innerHeight - 40; y > 80; y -= 24) for (const x of [document.querySelector('#doc').getBoundingClientRect().left - 6, 5, innerWidth - 6, innerWidth / 2]) { const e = document.elementFromPoint(x, y); if (e && !e.closest('#top, #back, #side, .ph, .cm-editor, .repl, button, input, a, summary, dialog, .toc')) return [x, y]; } return null; });
  if (!at) throw new Error('no empty place on the page to press');
  await page.mouse.click(at[0], at[1]); await sleep(200);
};
// Each section runs whatever became of the ones before it. One that stops is a failed check; the store then goes back to the first text.
const wanted = process.env.SECTIONS?.split(',');
async function section(name, run) {
  if (wanted && !wanted.includes(name.split(' ')[0])) return;
  try { await run(); }
  catch (e) {
    check(`${name}: the section runs to its end`, false, String(e.stack || e).split('\n').slice(0, 4).join(' | ')); await shot('stopped-' + name.replace(/\W+/g, '-'));
    await page.unrouteAll({behavior: 'ignoreErrors'}); await page.setViewportSize({width: 1440, height: 900});
    await api('/api/go-to', {version: 1, by: 'test'}); d = await settled(); await load();
  }
}
function applySent(base, edits) { const now = {statement: base.statement, body: base.body}; for (const e of edits) now[e.field] = e.text; return now.statement + now.body; }

let d;
try {
  await api('/api/go-to', {version: 1, by: 'test'});
  d = await settled();
  await load();
  const pad = byName(d, 'BlockBuffer::len64_padding_be'), bigEndian = byName(d, 'big_endian'), digest = byName(d, 'BlockBuffer::digest_pad'), getPos = byName(d, 'BlockBuffer::get_pos');

  // 1. A notebook: every object in the database is one cell, in the standard's order, with its prompt and its output.
  await section('1 notebook', async () => {
    const r = await page.evaluate(() => {
      const ids = [...document.querySelectorAll('.cell--code')].map(e => e.dataset.cell), D = __page.doc, code = [...D.blocks, ...D.rest].filter(b => D.objects[b].kind !== 'passage');
      const wrong = ids.filter(id => { const e = document.querySelector(`.cell[data-cell="${id}"]`), s = D.states[id] || '', p = e.querySelector('.prompt').innerText.trim();
        return p !== ({proved: '[✓]', assumes: '[✓]', assumed: '[ ]'}[s] ?? '') || e.querySelector('.cm-content') == null; });
      const passages = [...document.querySelectorAll('.passage[data-passage]')].map(e => e.dataset.passage);
      return {n: ids.length, all: code.length, each: code.every(c => ids.filter(i => i === c).length === 1), order: JSON.stringify(passages) === JSON.stringify(D.blocks.filter(b => D.objects[b].kind === 'passage')), wrong,
        quiet: !document.querySelector('#doc .ph.lit, .clause.lit, #box:not([hidden]), .repl:not([hidden])'), guide: document.querySelectorAll('#guide:not([hidden]) .starts button').length, explaining: document.body.classList.contains('is-explaining'), texts: ids.every(id => __page.eds.get(id).text === D.objects[id].statement + D.objects[id].body)};
    });
    check('every object in the database has exactly one cell, and the passages keep their order', r.each && r.order, `${r.n} cells, ${r.all} objects`);
    check('each prompt shows what Verus said: [✓] verified, [ ] trusted, none for a definition', !r.wrong.length, r.wrong.join(' '));
    check('each cell holds its object’s text exactly', r.texts);
    check('at rest nothing is chosen, no question row shows, and the column says how to read the page and where to start', r.quiet && r.guide > 0 && !r.explaining, JSON.stringify({quiet: r.quiet, starts: r.guide}));
    const head = await page.evaluate(() => {
      const {doc, rootOf} = __page, root = doc.objects[rootOf()];
      return {root: root.id, roles: [...document.querySelectorAll('.claimed .clauses h3 code')].map(h => h.textContent),
        count: document.querySelectorAll('[data-claim-clause]').length, expected: root.clauses.length,
        trusted: Number(document.querySelector('#views .view:last-child .num')?.textContent),
        expectedTrusted: Object.values(doc.objects).filter(o => o.trusted || o.gap || o.kind === 'assumption').length};
    });
    check('the named root shows every clause under its Verus role', head.root === d.root[0] && head.count === head.expected && ['requires', 'ensures', 'let'].every(role => head.roles.includes(role)), JSON.stringify(head));
    check('the Trusted count includes the whole trusted base', head.trusted === head.expectedTrusted, JSON.stringify(head));
    // What was run on an item is one line under its cell; a press opens one part at a time.
    const part = (id, kind) => cell(id).locator(`.ev__seg[data-evidence="${kind}"]`);
    const evidence = async (id, kind) => { const b = part(id, kind); if (await b.getAttribute('aria-expanded') !== 'true') { await b.click(); await sleep(150); } return cell(id).locator(`.ev__panel[data-evidence="${kind}"]`); };
    const closed = await part(digest.id, 'macro').count() === 1 && await cell(digest.id).locator('.ev__panel').count() === 0;
    const macro = await evidence(digest.id, 'macro');
    check('the macro expansion is closed at rest and contains the function and module exactly as expanded', closed &&
      await macro.locator('pre').textContent() === digest.expanded.fn + '\n\n' + digest.expanded.module);
    check('the expansion is set as code, in the typeface of the cells', await macro.locator('pre.n-code span').count() > 20 &&
      await macro.locator('pre').evaluate(e => getComputedStyle(e).fontFamily === getComputedStyle(document.querySelector('.cm-content')).fontFamily));
    const bugs = await (await evidence(digest.id, 'bugs')).textContent();
    check('the postconditions name the planted bugs they reject', bugs.includes('one_block · two blocks when one is enough') && bugs.includes('No planted bug rejected by this clause.'));
    check('one part is open at a time', await cell(digest.id).locator('.ev__panel').count() === 1 && await part(digest.id, 'macro').getAttribute('aria-expanded') === 'false');
    await part(digest.id, 'bugs').click(); await sleep(150);
    check('a second press closes the part', await cell(digest.id).locator('.ev__panel').count() === 0);
    const tested = await evidence(getPos.id, 'tested');
    check('the published function shows the trial count and changes', (await part(getPos.id, 'tested').innerText()).includes('No counterexample in 400 runs of the published get_pos') &&
      await tested.locator('li').count() === getPos.tested.changes.length);
    await part(getPos.id, 'tested').click();
    const answers = await evidence(byName(d, 'digest').id, 'kats');
    check('all known answers are available under digest', await answers.locator('tbody tr').count() === 9 && (await answers.textContent()).includes('ba7816bf8f01cfea'));
    await part(byName(d, 'digest').id, 'kats').click(); await sleep(150);
    // The store-wide results and the standard's sections stand beside the contract of the root.
    {
      const rows = await page.locator('#evidence .evr').allInnerTexts(), all = rows.join(' | ').replace(/\s+/g, ' ');
      check('the contract cell lists what was run on the whole store', ['verus --no-cheating', 'known-answer tests', 'planted bugs'].every(k => all.includes(k)) && all.includes(`${d.kats.passed} of ${d.kats.of} match`) && all.includes(`${d.mutants.filter(m => m.verus === 'rejected').length} of ${d.mutants.length} rejected`), all);
      const chip = page.locator('.claimed .sec-chip').first(), want = await chip.innerText(); await page.evaluate(() => scrollTo(0, 0)); await sleep(200); const y0 = await page.evaluate(() => scrollY);
      await chip.click(); await sleep(700);
      const lit = await page.evaluate(() => { const e = document.querySelector('#doc .ph.lit'); const r = e?.getBoundingClientRect(); return e && r.top > 0 && r.bottom < innerHeight ? e.closest('.passage')?.dataset.passage : null; });
      check('a section number on a clause goes to that sentence of the standard, with a way back', /^§\d/.test(want) && lit && await page.locator('#back').isVisible(), `${want} → ${lit}`);
      await page.locator('#back').click(); await sleep(500);
      check('Back returns to the contract', Math.abs(await page.evaluate(() => scrollY) - y0) < 4);
      await page.locator('#kernel').click(); await sleep(500);
      const runs = page.locator('#runs'), said = await runs.innerText();
      check('the status opens the run and the versions', await runs.evaluate(e => e.open) && said.includes('--no-cheating') && await runs.locator('.ver').count() >= 1, said.slice(0, 120).replace(/\n+/g, ' | '));
      await page.keyboard.press('Escape'); await sleep(200);
    }
    check('step, answer and partial state events leave other items unchanged', await page.evaluate(id => {
      const p = __page, version = p.doc.version, before = JSON.stringify(p.live);
      p.news({version, step: {kind: 'asked'}});
      p.news({version, answer: {id: 'test', delta: 'text'}});
      p.news({version, delta: true, states: {[id]: p.live.states[id]}, messages: {[id]: []}});
      return JSON.stringify(p.live) === before;
    }, pad.id));
    // Green is said of verified things only, and no part of the code is drawn in it. Yellow is what is chosen (section 13).
    const colours = await page.evaluate(() => {
      const P = __page, OK = ['proved', 'assumes'], ink = e => getComputedStyle(e).color, green = ink(document.querySelector('.cell--code .mark[data-state=proved] b'));
      const marks = [...document.querySelectorAll('#doc .mark')].filter(e => (ink(e.querySelector('b')) === green) !== OK.includes(e.dataset.state)).length;
      const code = new Set([...document.querySelectorAll('.cm-content span, .n-code span')].map(ink));
      const wash = getComputedStyle(document.querySelector('#doc .ph.green:not(.ph--eq)')).backgroundColor, washed = [...document.querySelectorAll('#doc .ph:not(.green)')].filter(e => getComputedStyle(e).backgroundColor === wash).length;
      return {green, marks, code: code.size, inCode: code.has(green), washed};
    });
    check('green is on what Verus verified and on nothing else: no other sign, no other phrase, no code', !colours.marks && !colours.washed && !colours.inCode && colours.code > 4, JSON.stringify(colours));
    await shot('top');
  });

  // 1b. A code cell is one line until it is opened. The local notebook starts with every cell open, and the choice is kept.
  await section('1b rows', async () => {
    const first = page.locator('.sample .ph', {hasText: 'smallest'}), sample = await page.evaluate(() => { const D = __page.doc.objects, e = [...document.querySelectorAll('.sample .ph')], f = x => D[x.dataset.sample.split('|')[0]].phrases[+x.dataset.sample.split('|')[1]];
      return {n: e.length, green: e.every(x => x.classList.contains('green') === f(x).to.some(t => ['proved', 'assumes'].includes(__page.live.states[t.object])))}; });
    await first.click(); await sleep(400);
    const at = await page.evaluate(() => { const e = document.querySelector('#doc .ph.lit'), q = e?.getBoundingClientRect(); return {sel: __page.sel, own: !!e?.dataset.p, on: !!q && q.top > 30 && q.bottom < innerHeight, back: !!document.querySelector('#back')}; });
    check('the sentence on the opening has the results of its own phrases, and each goes to its place in the standard', sample.n > 2 && sample.green && at.sel?.p === '5.1.1-b' && at.own && at.on && !at.back, JSON.stringify([sample, at]));
    await rest(); await page.evaluate(() => scrollTo(0, 0)); await sleep(200);
    const n = await page.evaluate(() => ({open: __page.open.length, all: __page.eds.size, says: document.querySelector('[data-code-all]').textContent}));
    check('the local notebook starts with every cell open', n.open === n.all && n.all > 50 && n.says === 'Hide all code', JSON.stringify(n));
    const rows = () => page.evaluate(() => [...document.querySelectorAll('.cell--code')].map(e => { const q = s => e.querySelector(s), id = e.dataset.cell, P = __page, r = q('.row'), body = q('.body'); return {
      id, name: q('.row__name').textContent, want: P.doc.objects[id].name.split('::').pop(), words: q('.row__words').innerText.trim(), sign: q('.prompt').innerText.trim(), state: P.live.states[id] || '',
      shut: !e.classList.contains('is-open') && r.getAttribute('aria-expanded') === 'false' && !body.offsetHeight, h: e.offsetHeight, line: parseFloat(getComputedStyle(q('.row__words')).lineHeight) || 24, wide: e.scrollWidth - e.clientWidth}; }));
    await page.locator('[data-code-all]').click(); await sleep(400);
    const shut = await rows(), bad = shut.filter(r => !r.shut || !(r.name === r.want || r.name.endsWith('::' + r.want)) || r.sign !== ({proved: '[✓]', assumes: '[✓]', assumed: '[ ]'}[r.state] ?? '') || r.wide > 14 || r.h > 130);
    check('Hide all code leaves each cell as its sign, its name and a sentence, with the editor shut', !bad.length && shut.filter(r => r.words).length > shut.length / 2 && await page.locator('[data-code-all]').innerText() === 'Show all code', JSON.stringify({rows: shut.length, worded: shut.filter(r => r.words).length, bad: bad.slice(0, 3)}));
    await shot('rows');
    const row = cell(pad.id).locator('.row'); await row.scrollIntoViewIfNeeded(); await row.click(); await sleep(300);
    const o = await page.evaluate(id => ({open: __page.open, shown: document.querySelector(`.cell[data-cell="${id}"] .cm-content`).offsetHeight > 100, exp: document.querySelector(`.cell[data-cell="${id}"] .row`).getAttribute('aria-expanded'), box: document.querySelector('#box').innerText, sel: __page.sel?.o}), pad.id);
    check('a press on a row opens that cell alone and explains it in the column', o.open.length === 1 && o.open[0] === pad.id && o.shown && o.exp === 'true' && o.sel === pad.id && o.box.replace(/\s/g, '').includes(pad.name), JSON.stringify({...o, box: o.box.slice(0, 80)}));
    await row.click(); await sleep(200);
    check('a second press shuts it and puts the explanation away', await page.evaluate(() => !__page.open.length && !__page.sel && document.querySelector('#box').hidden));
    await load();
    check('the choice is kept over a reload', await page.evaluate(() => !__page.open.length));
    await page.evaluate(() => __page.setCodeOpen(true)); await sleep(400);
    check('Show all code opens every cell again', await page.evaluate(() => __page.open.length === __page.eds.size && localStorage.getItem('code') === 'open'));
    await load();
  });

  // 2. The editor: folded hints, exact sending, indents, undo, deleting beside a fold.
  await section('2 editor', async () => {
    const full = pad.statement + pad.body;
    await cell(pad.id).scrollIntoViewIfNeeded(); await sleep(300);
    const folds = await cell(pad.id).locator('.fold').count();
    check('what only the prover reads is folded', folds >= 2, `${folds} folds`);
    const S = pad.statement.length, off = S + pad.hints[0][1] + 9;
    sent.length = 0;
    await caret(pad.id, off); await page.keyboard.type('/*a*/'); await page.keyboard.press('Meta+Enter'); await sleep(500);
    const mine = sent.filter(e => e.object === pad.id);
    check('what is sent is the text plus the typed change, and only the body', mine.length && applySent(pad, mine) === full.slice(0, off) + '/*a*/' + full.slice(off) && mine.every(e => e.field === 'body'));
    d = await current();
    const p2 = d.objects[pad.id], full2 = p2.statement + p2.body, off2 = p2.statement.indexOf('\n', p2.statement.indexOf('///'));
    sent.length = 0;
    await caret(pad.id, off2); await page.keyboard.press('Enter'); await page.keyboard.type('/// and more.'); await page.keyboard.press('Meta+Enter'); await sleep(500);
    const indent = full2.slice(0, off2).split('\n').pop().match(/^\s*/)[0], mine2 = sent.filter(e => e.object === pad.id);
    check('Enter keeps the indent, and a change above the body is sent as the statement', applySent(p2, mine2) === full2.slice(0, off2) + '\n' + indent + '/// and more.' + full2.slice(off2) && mine2.every(e => e.field === 'statement'), JSON.stringify(applySent(p2, mine2).slice(off2, off2 + 30)));
    await rest(); await sleep(300);
    const t3 = await textOf(pad.id), f = await page.evaluate(id => __page.eds.get(id).hintRanges()[0], pad.id);
    await page.evaluate(id => __page.eds.get(id).foldHints(), pad.id);
    const n0 = await cell(pad.id).locator('.fold').count();
    await caret(pad.id, f.to + 1); await page.keyboard.press('Backspace'); await page.keyboard.press('Backspace'); await sleep(100);
    const t4 = await textOf(pad.id);
    check('Backspace into a fold opens it and removes nothing inside it', t4.includes(f.text) && await cell(pad.id).locator('.fold').count() < n0, `${n0} folds before`);
    await page.keyboard.press('Meta+z'); await sleep(100);
    check('undo works', await textOf(pad.id) === t3);
    await rest();
    await api('/api/edit', {object: pad.id, field: 'statement', text: pad.statement, by: 'test'}); await api('/api/edit', {object: pad.id, field: 'body', text: pad.body, by: 'test'});
    d = await settled(); await sleep(500);
  });

  // 3. Editing aids: completing a name, seeing a definition under the pointer, going to it and back.
  await section('3 names', async () => {
    await cell(digest.id).scrollIntoViewIfNeeded();
    const t = await textOf(digest.id), at = t.indexOf('starts_with(') + 4;
    await caret(digest.id, at);
    const nm = cell(digest.id).locator(`.nm[data-obj="${byName(d, 'starts_with').id}"]`).first();
    await nm.hover(); await sleep(900);
    const peek = await page.locator('.peek').innerText().catch(() => '');
    check('resting on a name shows its definition', peek.includes('spec fn starts_with'), peek.slice(0, 60));
    await page.mouse.move(5, 500); await sleep(400);
    const y = await page.evaluate(() => scrollY);
    await nm.click({modifiers: ['Meta']}); await sleep(500);
    const there = await page.evaluate(() => { const e = document.querySelector('.cell.is-on'), r = e.getBoundingClientRect(); return {id: e.dataset.cell, on: r.top > 30 && r.bottom < innerHeight, back: document.querySelector('#back')?.innerText}; });
    check('⌘-click goes to the definition, with a button naming the way back', there.id === byName(d, 'starts_with').id && there.on && there.back === 'Back to digest_pad', JSON.stringify(there));
    await page.locator('#back').click(); await sleep(500);
    check('the way back returns to the same place', Math.abs(await page.evaluate(() => scrollY) - y) < 3 && await page.locator('#back').isHidden());
    await caret(digest.id, t.length); await page.keyboard.type(' few'); await sleep(500);
    const list = await page.locator('.cm-tooltip-autocomplete').innerText().catch(() => '');
    check('typing offers the names in the database', list.includes('fewest_zeros'), list.split('\n')[0]);
    await page.keyboard.press('Escape'); for (let i = 0; i < 4; i++) await page.keyboard.press('Backspace');
    check('Escape closes the list before it leaves the cell', await page.evaluate(() => !!document.activeElement.closest('.cm-editor')));
    await rest(); d = await settled();
    await page.keyboard.press('Meta+p'); await page.keyboard.type('round'); await sleep(150);
    const first = await page.locator('#find li b').first().innerText(); await shot('go-to');
    await page.keyboard.press('Enter'); await sleep(400);
    check('⌘P goes to anything by name', first === 'round' && await page.evaluate(() => __page.doc.objects[__page.active].name) === 'round', first);
  });

  // 4. Keys, as in Jupyter: Escape, the arrows, Enter, Shift-Enter.
  await section('4 keys', async () => {
    const ids = d.blocks.filter(b => d.objects[b].kind !== 'passage');
    const i = ids.findIndex((x, k) => ids[k + 1] && d.blocks.indexOf(ids[k + 1]) === d.blocks.indexOf(x) + 1);
    await caret(ids[i], 0); await page.keyboard.press('Escape');
    const a = await page.evaluate(() => [document.activeElement.dataset.cell, document.querySelector('.cell.is-on').classList.contains('editing')]);
    await page.keyboard.press('ArrowDown'); const b = await page.evaluate(() => document.activeElement.dataset.cell);
    await page.keyboard.press('Enter'); const c = await page.evaluate(() => document.activeElement.closest('.cm-editor') && document.activeElement.closest('.cell').dataset.cell);
    check('Escape leaves the text, the arrow picks the next cell, Enter edits it', a[0] === ids[i] && !a[1] && b === ids[i + 1] && c === ids[i + 1], JSON.stringify([a, b, c]));
    await caret(ids[i], 0); await page.keyboard.press('Shift+Enter'); await sleep(150);
    check('Shift-Enter runs the cell and moves to the next', await page.evaluate(() => document.activeElement.closest('.cell').dataset.cell) === ids[i + 1]);
    await page.evaluate(id => { const v = __page.eds.get(id).view; v.focus(); v.dispatch({selection: {anchor: v.state.doc.length}}); }, ids[i]);
    await page.keyboard.press('ArrowDown'); await sleep(150);
    check('the down arrow runs on from the last line into the next cell', await page.evaluate(() => document.activeElement.closest('.cell').dataset.cell) === ids[i + 1]);
    await rest();
  });

  // 5. Green goes at the first keystroke, from the object and from everything that uses it.
  await section('5 keystroke', async () => {
    const all = new Set(), walk = i => { for (const u of d.objects[i]?.used_by || []) if (!all.has(u)) { all.add(u); walk(u); } };
    walk(bigEndian.id);
    const users = [...all].filter(u => OK.includes(d.states[u])), before = await Promise.all(users.map(green));
    await caret(bigEndian.id, bigEndian.statement.indexOf('256') + 3); await page.keyboard.type(' ');
    const after = await Promise.all(users.map(green));
    check('one keystroke takes the green off everything that uses big_endian', users.length && before.every(Boolean) && after.every(x => !x), `${users.length} objects`);
    const top = await page.locator('#kernel').innerText();
    check('the bar counts the items being verified', /^\[\*\]\s*Verifying \d+/.test(top), top.replace(/\s+/g, ' '));
    await page.keyboard.press('Backspace'); await rest(); d = await settled(); await sleep(1200);
  });

  // 6. Green is never on text the server has not accepted, while edits come faster than checks.
  await section('6 green', async () => {
    const id = digest.id; let samples = 0, bad = [], seen = 0;
    const sampler = (async () => {
      for (let i = 0; i < 110; i++, await sleep(90)) {
        const r = await page.evaluate(() => { const P = __page, g = [...P.eds].filter(([id, ed]) => ['proved', 'assumes'].includes(ed.wrap.dataset.state));
          return {n: g.length, bad: g.filter(([id, ed]) => { const o = P.doc.objects[id]; return !['proved', 'assumes'].includes(P.live.states[id]) || !o || o.statement + o.body !== ed.text || P.stale.has(id); }).map(([id]) => id)}; });
        samples++; bad.push(...r.bad); seen += r.n;
      }
    })();
    for (let k = 0; k < 5; k++) { await caret(id, d.objects[id].statement.length + 1); await page.keyboard.type(`/*${k}*/`, {delay: 20}); await page.keyboard.press('Meta+Enter'); await sleep(700); }
    await rest(); await sampler;
    check('green never sits on text the server has not accepted', !bad.length && seen > 0, `${samples} samples`);
    await api('/api/edit', {object: id, field: 'body', text: digest.body, by: 'test'}); d = await settled(); await sleep(800);
    check('green comes back when Verus says so', await green(id));
  });

  // 7. A planted bug: the output under the cell says what failed, on screen, while the typing goes on.
  await section('7 planted bug', async () => {
    const o = d.objects[digest.id], at = (o.statement + o.body).indexOf('- pos - 1 < suffix.len()') + 11;
    const phrase = await page.evaluate(id => { const e = [...document.querySelectorAll('.ph.green[data-p]')].find(e => __page.doc.objects[e.dataset.p].phrases[+e.dataset.n].to.some(t => t.object === id && t.clause)); return e && [e.dataset.p, e.dataset.n]; }, digest.id);
    const phGreen = () => page.evaluate(([p, n]) => document.querySelector(`.ph[data-p="${p}"][data-n="${n}"]`).classList.contains('green'), phrase);
    check('the phrase of the standard this function proves starts green', phrase && await phGreen(), phrase?.join(' '));
    await caret(digest.id, at); await page.keyboard.type('='); await sleep(50);
    check('one keystroke takes the green off the function and off its phrase', !(await green(digest.id)) && !(await phGreen()));
    check('a changed function cannot show the previous test results or expansion', await cell(digest.id).locator('[data-evidence]').count() === 0);
    const y0 = await page.evaluate(() => scrollY);
    await waitState(digest.id, ['failed']); await sleep(400);
    const look = () => page.evaluate(id => {
      const e = document.querySelector(`.cell[data-cell="${id}"]`), f = e.querySelector('.n-fail'), r = f?.getBoundingClientRect(), P = __page, m = P.live.messages[id][0], v = P.eds.get(id).view, c = v.coordsAtPos(v.state.selection.main.head), foot = e.querySelector('.foot').getBoundingClientRect();
      return {said: f?.innerText || '', words: P.doc.objects[id].clauses.find(c => c.key === m.clause)?.words, on: r && r.top >= 0 && r.top < innerHeight - 40, caret: c.top > 40 && c.bottom <= foot.top + 1, y: scrollY, focus: !!document.activeElement.closest('.cm-editor'), prompt: e.querySelector('.prompt').innerText.trim(),
        example: m.example?.sentence, first: f?.firstElementChild?.innerText, closed: !f?.querySelector('details')?.open, marks: e.querySelectorAll('.cm-lintRange-error, .cm-lint-marker').length, key: m.clause};
    }, digest.id);
    let r = await look();
    await shot('rejected');
    check('the rejected guarantee is said under the cell, on screen, with the typed line still in view', r.on && r.caret && r.focus && r.prompt === '[✗]' && r.words && r.said.includes(r.words) && r.said.includes('Verus: postcondition not satisfied'), JSON.stringify({...r, said: r.said.slice(0, 50), y0}));
    await page.waitForFunction(id => __page.live.messages[id]?.some(m => m.example?.sentence), digest.id, {timeout: 60000}).catch(() => {}); await sleep(300);
    r = await look(); await shot('planted-bug');
    check('then the counterexample comes first, as evaluated terms, with its inputs closed', /^Counterexample: `[^`]+ = /.test(r.example) && r.first === r.example.replaceAll('`', '') && r.closed && r.caret && r.focus, r.first);
    await page.evaluate(([id, key]) => { const ed = __page.eds.get(id); ed.view.dom.scrollIntoView(); }, [digest.id, r.key]); await sleep(400);
    check('the rejected line is underlined in red in the text', await cell(digest.id).locator('.cm-lintRange-error').count() > 0 && (await look()).marks > 1);
    await shot('planted-bug-line');
    await load();
    check('a reload restores the comparison to the last verified text', (await cell(digest.id).locator('.differs').innerText()).includes('Restore the verified text'));
    await caret(digest.id, at + 1); await page.keyboard.press('Backspace'); await rest(); d = await settled(); await waitState(digest.id, OK); await sleep(400);
    check('taking the bug out brings back the green, on the function and the phrase', await textOf(digest.id) === o.statement + o.body && await green(digest.id) && await phGreen());
    const greys = await page.evaluate(() => [...document.querySelectorAll('.ph[data-p]')].filter(e => __page.doc.objects[e.dataset.p].phrases[+e.dataset.n].to.every(t => !t.object || !__page.live.states[t.object])).map(e => e.classList.contains('green')));
    check('a phrase linked only to a definition, or to nothing, stays grey', greys.length && greys.every(g => !g), `${greys.length} phrases`);
  });

  // 8. Text Verus can't read: said as it is, and nothing is green because of it.
  await section('8 typing mistake', async () => {
    const o = d.objects[digest.id];
    await caret(digest.id, (o.statement + o.body).length - 1); await page.keyboard.type('let x = ;'); await page.keyboard.press('Meta+Enter');
    await page.waitForFunction(id => document.querySelector(`.cell[data-cell="${id}"] .out .no`), digest.id, {timeout: 60000}).catch(() => {});
    const said = await cell(digest.id).locator('.out').innerText(), top = await page.locator('#kernel').innerText();
    check('a typing mistake gives Verus’s own words under the cell', /expected/.test(said) && !(await green(digest.id)), `${said} | ${top}`);
    for (let i = 0; i < 9; i++) await page.keyboard.press('Backspace');
    await rest(); await sleep(1500); d = await settled(); await sleep(500);
    const back = d.objects[digest.id], kept = back.statement + back.body === o.statement + o.body && await textOf(digest.id) === o.statement + o.body;
    check('taking the mistake out and leaving the cell sends the text without it', kept, JSON.stringify((back.statement + back.body).slice(-24)));
    if (!kept) { await api('/api/edit', {object: digest.id, field: 'body', text: o.body, by: 'test'}); d = await settled(); await load(); }
  });

  // 9. "Is this true here?", in the cell.
  await section('9 assertions', async () => {
    const o = d.objects[digest.id], t = o.statement + o.body, v0 = d.version;
    await caret(digest.id, t.indexOf('buf[pos] = delim;') + 17); await sleep(100);
    const row = cell(digest.id).locator('.repl');
    check('a cursor in a body offers the question, naming the statement before it', (await row.locator('.repl__after').innerText()) === 'after buf[pos] = delim;' && await row.isVisible());
    // On a wide window the context and the assertion box take the column where the explanation stands, whole and clear of the code.
    const col = await page.evaluate(id => { const R = e => { const r = e.getBoundingClientRect(); return {l: Math.round(r.left), r: Math.round(r.right), t: Math.round(r.top), b: Math.round(r.bottom)}; }, c = document.querySelector(`.cell[data-cell="${id}"]`);
      return {at: c.classList.contains('at-cursor'), repl: R(c.querySelector('.repl')), side: R(document.querySelector('#side')), input: R(c.querySelector('.input')), box: R(c.querySelector('.repl__in')), top: document.querySelector('#top').offsetHeight, h: innerHeight,
        hit: (() => { const q = c.querySelector('.repl__in').getBoundingClientRect(); return document.elementFromPoint(q.left + 20, q.top + q.height / 2) === c.querySelector('.repl__in'); })()}; }, digest.id);
    check('on a wide window the question takes the right-hand column, clear of the code, with its box in the window', col.at && Math.abs(col.repl.l - col.side.l) <= 1 && Math.abs(col.repl.r - col.side.r) <= 1 && col.repl.t === col.top && col.repl.b === col.h && col.input.r <= col.repl.l && col.box.b <= col.h && col.hit, JSON.stringify(col));
    // The proof context at the cursor: what is in scope and what the source has stated by this point.
    await page.waitForFunction(id => document.querySelector(`.cell[data-cell="${id}"] .ctx__fact`), digest.id, {timeout: 90000});
    if (!await row.locator('.ctx').evaluate(e => e.open)) await row.locator('.ctx > summary').click();
    const ctxSaid = (await row.locator('.ctx').innerText()).replace(/\s+/g, ' ');
    check('the context lists the bindings in scope and the facts stated before the cursor, by source', ['pos : usize', 'buf : [u8; 64]', 'ensures of get_pos', 'pos < 64', 'ensures of pad_with_zeros'].every(q => ctxSaid.includes(q)) && !ctxSaid.includes('let n'), ctxSaid.slice(0, 260));
    check('the context lists every ensures clause with what Verus said of it', await row.locator('.ctx__goal').count() === o.clauses.filter(c => c.role === 'ensures').length);
    await row.locator('.ctx__fact', {hasText: 'pos < 64'}).click();
    check('a fact goes into the assertion box, and the cursor stays where it was', await row.locator('.repl__in').inputValue() === 'pos < 64' && (await row.locator('.repl__after').innerText()) === 'after buf[pos] = delim;');
    await row.locator('.repl__in').fill('zeros(3)'); await page.keyboard.press('Shift+Enter');
    await page.waitForFunction(id => /seq!/.test(document.querySelector(`.cell[data-cell="${id}"] .held-claim.term`)?.innerText || ''), digest.id, {timeout: 60000}).catch(() => {});
    const term = await row.locator('.held-claim.term').last().innerText().catch(() => '');
    check('shift-enter evaluates a specification expression by compute', term.replace(/\s+/g, ' ').includes('seq![0, 0, 0]') && term.includes('compute'), term.replace(/\n+/g, ' | '));
    await page.evaluate(id => { const ed = __page.eds.get(id); ed.claims = ed.claims.filter(c => !c.term); ed.showRepl?.(); }, digest.id);
    const ask = async (claim, n) => { await row.locator('input').fill(claim); await page.keyboard.press('Enter'); await page.waitForFunction(([id, n]) => { const c = __page.eds.get(id).claims; return c.length === n && !c[n - 1].pending; }, [digest.id, n], {timeout: 90000}); };
    await ask('buf[pos as int] == delim', 1); await ask('pos == 64', 2); await sleep(100);
    const said = await row.locator('.repl__list').innerText(); await shot('question');
    check('Verus answers about that point, and earlier answers stay', /(^|\n)Verified after/.test(said) && said.includes('Negation verified after'), said.replace(/\n+/g, ' | '));
    await caret(digest.id, t.trimEnd().length); await sleep(100);
    const end = await row.locator('.repl__after').innerText(); await row.locator('input').click();
    await ask('self.data().len() == 0', 3); const last = await row.locator('.held-claim').last().innerText();
    check('at the very end of a body it asks about the end', /^after /.test(end) && /(^|\n)Verified after/.test(last), `${end} | ${last.replace(/\n+/g, ' ')}`);
    check('asking never changes the text', (await current()).version === v0);
    await rest();
    check('leaving the body gives the column back to the explanation, and the answers stay under the cell', await page.evaluate(id => { const c = document.querySelector(`.cell[data-cell="${id}"]`), r = c.querySelector('.repl').getBoundingClientRect(), i = c.querySelector('.input').getBoundingClientRect(); return !c.classList.contains('at-cursor') && r.height > 0 && Math.abs(r.left - i.left) < 30 && r.top >= i.bottom - 1; }, digest.id));
    await load();
    check('a reload keeps all three answers and their insertion points', await row.locator('.held-claim').count() === 3 && await row.locator('.held-claim.true button', {hasText: 'Insert'}).count() === 2);
  });

  // 9b. The text against what Verus last verified, and answers that are about an earlier text.
  await section('9b differs', async () => {
    const o = d.objects[digest.id], t = o.statement + o.body, at = t.indexOf('buf[pos] = delim;') + 17, row = cell(digest.id).locator('.repl');
    const indent = t.slice(0, at).split('\n').pop().match(/^\s*/)[0], c = cell(digest.id);
    await caret(digest.id, at); await sleep(150);
    await row.locator('.held-claim.true button', {hasText: 'Insert'}).first().click(); await sleep(400);
    check('Insert puts a verified assertion into the body after that statement, at its indent', await textOf(digest.id) === t.slice(0, at) + '\n' + indent + 'assert(buf[pos as int] == delim);' + t.slice(at));
    const note = await c.locator('.differs').innerText();
    check('the new line is marked, and the cell says how far it is from the text Verus last verified', await c.locator('.cm-line.chg').count() === 1 && /^1 line differs from the text Verus last verified/.test(note), note.replace(/\n+/g, ' '));
    const old = await row.locator('.held-claim.old').count(), again = await row.locator('.held-claim.old button', {hasText: 'Assert again'}).count();
    check('answers about the earlier text stay, marked as such, each with a way to assert again', old === 3 && again === 3 && (await row.locator('.held-claim.old').first().innerText()).includes('in the text before the last edit'), `${old} ${again}`);
    await c.locator('.differs button', {hasText: 'Compare'}).click(); await sleep(150); await shot('differs');
    check('Compare shows the lines that differ, and only those', await c.locator('.differs__diff .add').count() === 1 && await c.locator('.differs__diff .del').count() === 0);
    await c.locator('.differs button', {hasText: 'Restore the verified text'}).click(); await sleep(300);
    check('Restore puts the verified text back, and the marks go', await textOf(digest.id) === t && await c.locator('.cm-line.chg').count() === 0 && await c.locator('.differs').count() === 0);
    await rest(); d = await settled(); await sleep(300);
  });

  // 10. A newer version arriving while someone types.
  await section('10 newer version', async () => {
    const o = d.objects[pad.id], full = o.statement + o.body, off = o.statement.length + o.hints[0][1] + 9, other = d.objects[byName(d, 'compress_u32').id];
    await caret(pad.id, off); await page.keyboard.type('/*x', {delay: 20});
    await api('/api/edit', {object: other.id, field: 'body', text: other.body + ' ', by: 'someone'}); await api('/api/working', {object: other.id, by: 'Claude', doing: ''});
    await page.keyboard.type('y*/', {delay: 20}); await sleep(700);
    const t = await textOf(pad.id), at = await page.evaluate(id => __page.eds.get(id).view.state.selection.main.head, pad.id);
    check('a new version never overwrites what someone is typing, nor moves the cursor', t === full.slice(0, off) + '/*xy*/' + full.slice(off) && at === off + 6);
    await rest(); await api('/api/edit', {object: pad.id, field: 'body', text: pad.body, by: 'test'}); await sleep(600);
    check('once typing stops the cell shows the server’s text', await textOf(pad.id) === pad.statement + pad.body);
    d = await settled(); await sleep(300);
    // The reply to one edit is slow. More is typed, the cell is left, and news of something else arrives before the reply.
    let answer; const slow = new Promise(r => { answer = r; }); let one = true;
    await page.route('**/api/edit', async route => { const r = await route.fetch(); if (one) { one = false; await slow; } await route.fulfill({response: r}); });
    const v0 = await page.evaluate(() => __page.doc.version);
    await caret(pad.id, off); await page.keyboard.type('/*x*/'); await page.keyboard.press('Meta+Enter'); await page.waitForFunction(v => __page.doc.version > v, v0, {timeout: 20000});
    await page.keyboard.type('/*y*/'); await page.evaluate(() => document.activeElement.blur());
    await api('/api/working', {object: other.id, by: 'Claude', doing: 'reading'}); await sleep(800); answer(); await sleep(2000);
    const typed = full.slice(0, off) + '/*x*//*y*/' + full.slice(off), now = (await current()).objects[pad.id], here = await textOf(pad.id);
    check('what was typed is not lost when the cell is left before the last edit is answered', here === typed && now.statement + now.body === typed, JSON.stringify({page: here.slice(off - 6, off + 12), server: (now.statement + now.body).slice(off - 6, off + 12)}));
    await page.unrouteAll({behavior: 'wait'}); await api('/api/working', {object: other.id, by: 'Claude', doing: ''});
    await api('/api/edit', {object: pad.id, field: 'body', text: pad.body, by: 'test'}); d = await settled(); await sleep(300);
  });

  // 11. Adding and deleting cells.
  await section('11 cells', async () => {
    const n0 = d.rest.length + d.blocks.length;
    await page.evaluate(id => document.querySelector(`.cell[data-cell="${id}"]`).focus(), byName(d, 'Ch').id); await page.keyboard.press('b'); await sleep(200);
    const draft = await page.evaluate(() => __page.active);
    await page.keyboard.type('proof fn ch_ones(y: u32, z: u32) ensures Ch(0u32, y, z) == z,\n{ assert((0u32 & y) ^ (!0u32 & z) == z) by (bit_vector)', {delay: 1}); await sleep(100);
    const prompt = await cell(draft).locator('.prompt').innerText(); await shot('new-cell');
    await page.keyboard.press('Meta+Enter');
    await page.waitForFunction(() => Object.values(__page.doc.objects).some(o => o.name === 'ch_ones'), null, {timeout: 60000});
    d = await settled(); await sleep(500);
    const ch = byName(d, 'ch_ones');
    check('a new cell starts as [ ], and running it puts it in the database below its neighbour, checked', draft.startsWith('new-') && prompt.trim() === '[ ]' && d.blocks[d.blocks.indexOf(byName(d, 'Ch').id) + 1] === ch.id && OK.includes(d.states[ch.id]) && await green(ch.id), `${prompt.trim()} ${d.states[ch.id]}`);
    await page.evaluate(id => document.querySelector(`.cell[data-cell="${id}"]`).focus(), byName(d, 'Ch').id);
    await page.keyboard.press('d'); await page.keyboard.press('d');
    await page.waitForFunction(id => document.querySelector(`.cell[data-cell="${id}"] .out .no`), byName(d, 'Ch').id, {timeout: 20000}).catch(() => {});
    const no = await cell(byName(d, 'Ch').id).locator('.out').innerText();
    check('deleting a cell others use is refused, naming them', /^Cannot delete: referenced by .+\.$/.test(no) && !!byName(await current(), 'Ch'), no);
    await page.evaluate(id => document.querySelector(`.cell[data-cell="${id}"]`).focus(), ch.id); await page.keyboard.press('d'); await page.keyboard.press('d');
    await page.waitForFunction(() => !Object.values(__page.doc.objects).some(o => o.name === 'ch_ones'), null, {timeout: 30000});
    d = await settled();
    check('deleting a cell nothing uses takes it out', d.rest.length + d.blocks.length === n0 && d.blocks.length === (await page.evaluate(() => __page.doc.blocks.length)));
    await page.evaluate(id => document.querySelector(`.cell[data-cell="${id}"]`).focus(), byName(d, 'Maj').id); await page.keyboard.press('b'); await page.keyboard.type('spec fn broken( {'); await page.keyboard.press('Meta+Enter');
    await page.waitForFunction(() => document.querySelector('.cell.is-on .out .no'), null, {timeout: 90000}).catch(() => {});
    const e1 = await page.locator('.cell.is-on .out').innerText(), v = (await current()).version;
    await page.reload(); await page.waitForFunction(() => window.__page?.eds.size > 50); await sleep(400);
    const kept = await page.evaluate(() => [...__page.eds.values()].find(e => e.draft)?.text);
    check('a new cell Verus can’t read says why, changes nothing, and is still there after a reload', e1.length > 5 && v === d.version && kept?.startsWith('spec fn broken('), `${e1} | ${kept}`);
    await page.evaluate(() => { localStorage.removeItem('drafts'); }); await load();
  });

  // 12. Agents: who is working where, and a change that waits for a person.
  await section('12 agents', async () => {
    await api('/api/working', {object: digest.id, by: 'Claude', doing: 'tightening the loop'}); await sleep(400);
    await cell(digest.id).scrollIntoViewIfNeeded(); await page.evaluate(id => document.querySelector(`.cell[data-cell="${id}"]`).scrollIntoView(), digest.id); await page.evaluate(() => scrollBy(0, -80)); await sleep(300); await page.evaluate(() => scrollBy(0, document.querySelector('.held').getBoundingClientRect().top - 80)); await sleep(200);
    const m = await cell(digest.id).locator('.who-here').innerText(); await shot('agent');
    check('an agent’s name and task stand on the cell it is working on, and in the contents', m === 'Claude tightening the loop' && await page.evaluate(id => document.querySelector(`#toc [data-go="${id}"]`).dataset.by, digest.id) === 'Claude', m);
    const prop = await api('/api/propose', {object: pad.id, field: 'statement', text: pad.statement.replace('///', '/// FIPS 5.1.1:'), by: 'Claude', why: 'names the section'}); await sleep(500);
    const p = cell(pad.id).locator('.prop'), t = await p.innerText();
    // A cell far from the window has a guessed height until it is drawn, so the place is taken twice.
    for (let i = 0; i < 2; i++) { await page.evaluate(id => document.querySelector(`.cell[data-cell="${id}"] .prop`).scrollIntoView({block: 'center'}), pad.id); await sleep(300); }
    await shot('proposal');
    check('a change that needs a person waits under its cell, with the lines it changes', prop.json.needs_person && t.includes('FIPS 5.1.1') && t.includes('Claude'), t.replace(/\n+/g, ' | ').slice(0, 160));
    await p.getByText('Decline').click(); await sleep(500);
    check('Decline settles it', await p.count() === 0);
    await api('/api/working', {object: digest.id, by: 'Claude', doing: ''}); await sleep(400);
    check('the name goes when the agent stops', await cell(digest.id).locator('.who-here').isHidden());
  });

  // 12b. A fast scroll through the page: no cell changes height, so nothing moves under the reader.
  await section('12b scroll', async () => {
    const heights = () => page.evaluate(() => Object.fromEntries([...document.querySelectorAll('.cell')].map(e => [e.dataset.cell, e.offsetHeight])));
    const through = async () => {
      const before = await heights(), total = await page.evaluate(() => document.documentElement.scrollHeight), seen = new Set([total]);
      for (let y = 0; y < total; y += 1200) seen.add(await page.evaluate(async y => { scrollTo(0, y); await new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r))); return document.documentElement.scrollHeight; }, y));
      const after = await heights(), changed = Object.keys(before).filter(k => before[k] !== after[k]);
      return {ok: !changed.length && seen.size === 1, says: `${changed.length} cells, ${seen.size} page heights`};
    };
    await page.setViewportSize({width: 1440, height: 900}); await load(); await sleep(800);
    const wide = await through(); check('a fast scroll through the page changes the height of no cell', wide.ok, wide.says);
    await page.setViewportSize({width: 1100, height: 900}); await sleep(1500);
    const narrow = await through(); check('nor after the window changes width', narrow.ok, narrow.says);
    await page.evaluate(() => { scrollTo(0, 0); __page.setCodeOpen(false); }); await sleep(600);
    const shut = await through(); check('nor with every cell shut', shut.ok, shut.says);
    await page.evaluate(() => { __page.setCodeOpen(true); scrollTo(0, 0); }); await sleep(300);
  });

  // 13. From the standard to the code: the phrase and what states it are marked at both ends, and the column (a sheet, in a narrow window) explains it.
  const chosen = () => page.evaluate(() => {
    const P = __page, {p, n} = P.sel || {}, R = e => e.getBoundingClientRect(), side = document.querySelector('#side'), box = document.querySelector('#box'), s = R(side), ph = document.querySelector('#doc .ph.lit'), foot = P.doc && innerWidth < 1100 ? s.top : innerHeight, top = document.querySelector('#top').offsetHeight;
    const f = P.doc.objects[p]?.phrases[n], clauses = f?.to.filter(t => t.clause && P.doc.objects[t.object]) || [], rs = ph ? [...ph.getClientRects()] : [], flat = t => t.replace(/\s+/g, '');
    const probe = document.createElement('i'); probe.style.background = 'var(--lit)'; document.body.append(probe); const yellow = getComputedStyle(probe).backgroundColor; probe.remove();
    const cover = side.offsetHeight > 0 && rs.some(r => s.left < r.right && r.left < s.right && s.top < r.bottom && r.top < s.bottom);
    const missing = clauses.filter(t => { const o = P.doc.objects[t.object], c = o.clauses.find(c => c.key === t.clause), b = [...box.querySelectorAll('.bx-clause')].find(b => b.querySelector('.bx-key')?.textContent === t.clause);
      return !b || !b.querySelector('.n-sent')?.innerText.trim() || !flat(o.statement.slice(c.start, c.end)).endsWith(flat(b.querySelector('.n-expr').innerText)) || flat(b.querySelector('.n-expr').innerText).length < 3 || !/Show in code/.test(b.querySelector('.bx-code').innerText); }).map(t => t.clause);
    // The code of every linked clause is marked, where the editor has drawn it, and nothing else is.
    const lit = [...document.querySelectorAll('.clause.lit')].map(e => e.closest('.cell').dataset.cell + ' ' + e.dataset.clause), linked = clauses.map(t => t.object + ' ' + t.clause);
    return {p, n, clauses: clauses.length, missing, shown: !box.hidden && side.offsetHeight > 0, cover, one: document.querySelectorAll('#doc .ph.lit').length === 1, on: rs.length > 0 && rs[0].top >= top && rs[0].bottom <= foot, yellow: ph?.classList.contains('ph--eq') || !!ph && getComputedStyle(ph).backgroundColor === yellow, codeYellow: [...document.querySelectorAll('.clause.lit')].every(e => getComputedStyle(e).backgroundColor === yellow),
      marked: clauses.length > 0 && new Set(lit).size > 0 && lit.every(x => linked.includes(x)), same: box.querySelector('.bx-lit')?.innerText === ph?.innerText, count: box.querySelector('.bx-where')?.innerText.replace(/\s+/g, ' ').trim(),
      inView: s.top >= top && s.bottom <= innerHeight && s.left >= 0 && s.right <= innerWidth + 1, dock: s.top === top && Math.abs(s.bottom - innerHeight) <= 1, sheet: Math.abs(s.bottom - innerHeight) <= 1 && s.left === 0 && s.height <= innerHeight * 0.6, over: [...document.querySelectorAll('.input, .passage')].some(e => e.offsetHeight && R(e).right > s.left + 1)};
  });
  // While a phrase is selected its explanation is whole in the window at every step of a scroll, at one height, and says the same thing.
  const columnSteps = async () => {
    const read = () => page.evaluate(() => { const b = document.querySelector('#box'), r = document.querySelector('#side').getBoundingClientRect(); return {h: Math.round(r.height), top: Math.round(r.top), sel: JSON.stringify(__page.sel), ok: !b.hidden && r.height > 0 && r.top >= document.querySelector('#top').offsetHeight && r.bottom <= innerHeight + 1 && r.left >= 0 && r.right <= innerWidth + 1}; });
    // The wheel turns over the page, not over the column (which scrolls inside itself).
    const at = await page.evaluate(() => { for (const fx of [0.3, 0.5, 0.7]) for (const fy of [0.85, 0.5, 0.2]) { const x = Math.round(innerWidth * fx), y = Math.round(innerHeight * fy), e = document.elementFromPoint(x, y); if (e && !e.closest('#side, #toc, #top, .ctx, .repl')) return [x, y]; } return null; });
    if (!at) throw new Error('the explanation covers the page');
    await page.mouse.move(at[0], at[1]);
    const y0 = await page.evaluate(() => scrollY), seen = [await read()]; let far = 0;
    for (const d of [1, -1]) { for (let i = 0; i < 30; i++) { await page.mouse.wheel(0, d * 70); await sleep(40); seen.push(await read()); } await sleep(150); far = Math.max(far, Math.abs(await page.evaluate(() => scrollY) - y0)); }
    return {whole: seen.every(x => x.ok), far, heights: [...new Set(seen.map(x => x.h))], tops: [...new Set(seen.map(x => x.top))], said: new Set(seen.map(x => x.sel)).size, bad: seen.filter(x => !x.ok).slice(0, 3)};
  };
  const steady = t => t.whole && t.far > 1000 && t.heights.length === 1 && t.tops.length === 1 && t.said === 1 && t.heights[0] > 150;
  await section('13 tall phrase and first press', async () => {
    // A phrase that is a table as tall as the window (the sixty-four constants), in a short window.
    await page.setViewportSize({width: 1300, height: 686}); await load();
    const k = page.locator('#doc .ph[data-p]', {hasText: '428a2f98'}).first();
    await k.evaluate(e => scrollBy(0, e.getBoundingClientRect().top - innerHeight * 0.5)); await sleep(200); await k.click({position: {x: 12, y: 8}}); await sleep(1200);
    const t = await columnSteps(); await shot('phrase-table');
    check('the explanation of a table as tall as the window is whole in the window at every step of a scroll, at one height', steady(t), JSON.stringify(t));
    check('and starts with the table in a box that scrolls, so what it is linked to is in view', await page.evaluate(() => { const q = document.querySelector('#box .bx-phrase').getBoundingClientRect(), l = document.querySelector('#box .bx-link').getBoundingClientRect(); return q.height > 60 && l.top < innerHeight - 60; }));
    // The active cell's proof pane closes when the mouse goes down in another cell. The click still lands on what it went down on.
    // In a window too narrow for the column the pane is under the code, so the cell gets shorter. The cell is digest_pad, above the phrase.
    await page.setViewportSize({width: 1000, height: 686}); await load();
    const above = digest.id;
    await caret(above, await page.evaluate(id => { const o = __page.doc.objects[id]; return o.statement.length + Math.floor(o.body.length / 2); }, above)); await sleep(700);
    const w6 = page.locator('#doc .ph[data-p]', {hasText: 'message schedule of sixty-four'}).first();
    await w6.evaluate(e => scrollBy(0, e.getBoundingClientRect().top - innerHeight * 0.5)); await sleep(300);
    const tall = await page.evaluate(id => Math.round(document.querySelector(`.cell[data-cell="${id}"]`).getBoundingClientRect().height), above);
    await w6.click({position: {x: 12, y: 8}}); await sleep(700);
    const got = await page.evaluate(id => ({shown: !document.querySelector('#box').hidden, p: __page.sel?.p || null, now: Math.round(document.querySelector(`.cell[data-cell="${id}"]`).getBoundingClientRect().height), lit: document.querySelector('#doc .ph.lit')?.textContent.includes('message schedule of sixty-four')}), above);
    check('a first click on a phrase opens its explanation when the cell above it was active and gets shorter at the mouse-down', tall > got.now && got.shown && !!got.p && got.lit, JSON.stringify({tall, ...got}));
  });
  for (const [w, ht] of [[1440, 900], [2560, 1440], [1100, 800], [1000, 800], [390, 844]]) await section(`13 at ${w}x${ht}`, async () => {
    const docked = w >= 1100;
    await page.setViewportSize({width: w, height: ht}); await load();
    check(`at ${w}x${ht} the column ${docked ? 'stands beside the page at rest' : 'takes no room until something is chosen'}`, await page.evaluate(() => document.querySelector('#side').offsetHeight > 0) === docked);
    const ph = page.locator('#doc .ph[data-p]', {hasText: 'followed by'}).first();
    await ph.evaluate(e => { e.scrollIntoView({block: 'center'}); }); await sleep(200); await ph.click({position: {x: 8, y: 8}}); await sleep(600);
    const r = await chosen(); await shot(`phrase-${w}`);
    check(`at ${w}x${ht} a phrase is explained ${docked ? 'in the column beside the page' : 'in a sheet at the foot of the window'}, which covers neither the phrase nor the bar`, r.shown && r.inView && (docked ? r.dock && !r.over : r.sheet) && !r.cover && r.on && r.one, JSON.stringify(r));
    check(`at ${w}x${ht} the explanation quotes the phrase and gives each linked clause its sentence, its name and its expression`, r.same && r.clauses > 0 && !r.missing.length && /^‹ Phrase \d+ of \d+ ›$/.test(r.count), JSON.stringify([r.clauses, r.missing, r.count]));
    check(`at ${w}x${ht} the phrase and the code of its clauses are marked in one yellow`, r.yellow && r.codeYellow && r.marked, JSON.stringify([r.yellow, r.codeYellow, r.marked]));
    // The explanation can be read to its end inside the window.
    const end = await page.evaluate(async () => { const s = document.querySelector('#side'), l = document.querySelector('#box').lastElementChild, y = scrollY; s.scrollTop = s.scrollHeight; await new Promise(r => requestAnimationFrame(r)); const q = l.getBoundingClientRect(), ok = q.bottom <= innerHeight + 1 && q.bottom > 0 && scrollY === y && document.querySelector('#box .bx-close').getBoundingClientRect().top < innerHeight && document.querySelector('#box .bx-close').getBoundingClientRect().top >= s.getBoundingClientRect().top; const wide = s.scrollWidth - s.clientWidth; s.scrollTop = 0; return {ok, wide}; });
    check(`at ${w}x${ht} the explanation scrolls inside itself to its last line, with the way out still in sight`, end.ok && end.wide <= 0, JSON.stringify(end));
    const steps = await columnSteps();
    check(`at ${w}x${ht} the explanation is whole in the window at every step of a scroll, at one height`, steady(steps), JSON.stringify(steps));
    // Out of sight the phrase stays chosen. The next phrase and the last are one press away, and each comes on screen.
    await page.evaluate(h => scrollBy(0, h * 1.5), ht); await sleep(300);
    const gone = await page.evaluate(() => document.querySelector('#doc .ph.lit').getBoundingClientRect().bottom < 0 && !document.querySelector('#box').hidden);
    await page.locator('#box .bx-step').last().click(); await sleep(500); const next = await chosen();
    await page.locator('#box .bx-step').first().click(); await sleep(500); const back = await chosen();
    const at = c => +/Phrase (\d+)/.exec(c.count)?.[1];
    check(`at ${w}x${ht} the explanation stays when its phrase has scrolled out, and the buttons bring the next phrase and then this one on screen`, gone && at(next) === at(r) + 1 && next.on && !next.cover && next.same && back.p === r.p && back.n === r.n && back.on && !back.cover, JSON.stringify([gone, next.count, next.on, next.cover, back.count, back.on, back.cover]));
    await page.keyboard.press('ArrowRight'); await sleep(400); const right = await chosen(); await page.keyboard.press('ArrowLeft'); await sleep(400); const left = await chosen();
    check(`at ${w}x${ht} the arrow keys do the same`, right.p === next.p && right.n === next.n && right.on && left.p === r.p && left.n === r.n && left.on, JSON.stringify([right.count, right.on, left.count, left.on]));
    // From the explanation to the code, with the explanation kept.
    const key = await page.locator('#box .bx-clause .bx-key').first().innerText(), object = await page.evaluate(key => { const P = __page; return P.doc.objects[P.sel.p].phrases[P.sel.n].to.find(t => t.clause === key).object; }, key);
    await page.locator('#box .bx-go').first().click(); await sleep(700);
    const line = await page.evaluate(([id, key]) => { const e = document.querySelector(`.cell[data-cell="${id}"] [data-clause="${key}"]`), q = e?.getClientRects()[0], s = document.querySelector('#side').getBoundingClientRect(), foot = innerWidth < 1100 ? s.top : innerHeight; return {lit: !!e?.classList.contains('lit'), on: !!q && q.top >= document.querySelector('#top').offsetHeight && q.bottom <= foot, sel: __page.sel, shown: !document.querySelector('#box').hidden, back: !document.querySelector('#back').hidden, active: __page.active}; }, [object, key]);
    await shot(`code-${w}`);
    check(`at ${w}x${ht} Show in code brings that clause on screen, marked, and the explanation of the phrase stays`, line.lit && line.on && line.shown && line.sel?.p === r.p && line.sel.n === r.n && line.active === object, JSON.stringify([key, line]));
    if (w === 1440) {
      const name = page.locator('#box [data-name]').first(), id = await name.getAttribute('data-name');
      await page.evaluate(() => scrollTo(0, 0)); await sleep(200); await name.click(); await sleep(600);
      const kept = await page.evaluate(id => { const b = document.querySelector('#box'), c = document.querySelector(`.cell[data-cell="${id}"]`).getBoundingClientRect(); return {shown: !b.hidden, sel: !!__page.sel?.p, cell: c.top < innerHeight && c.bottom > 0, active: __page.active === id}; }, id);
      check('a name pressed in the explanation of a phrase goes to that item and the explanation stays', kept.shown && kept.sel && kept.cell && kept.active, JSON.stringify(kept));
    }
    const fit = await page.evaluate(() => { const R = e => e.getBoundingClientRect(), side = document.querySelector('#side'), toc = document.querySelector('#toc'), left = toc.offsetWidth ? R(toc).right : 0, right = innerWidth >= 1100 ? R(side).left : innerWidth, i = R(document.querySelector('.cell--code .input'));
      return {side: document.documentElement.scrollWidth - innerWidth, used: +((i.right - i.left) / (right - left)).toFixed(2), px: Math.round(i.right - i.left), clear: i.left >= left && i.right <= right, cut: [...document.querySelectorAll('.cm-line, .passage, .row, .bx-code')].filter(e => e.offsetWidth && e.scrollWidth > e.clientWidth + 2).length}; });
    check(`at ${w}x${ht} nothing runs off the side, and the cells use the room between the columns up to a readable width`, fit.side <= 0 && fit.clear && (fit.used > 0.85 || fit.px >= 800) && !fit.cut, JSON.stringify(fit));
    await pressPage();
    check(`at ${w}x${ht} a click elsewhere puts the explanation away, and the marks go`, await page.locator('#box').isHidden() && !(await page.evaluate(() => __page.sel || document.querySelector('#doc .ph.lit, .clause.lit'))) && await page.locator('#guide').isVisible() === docked);
    await ph.evaluate(e => { e.scrollIntoView({block: 'center'}); }); await sleep(200); await ph.click({position: {x: 8, y: 8}}); await sleep(300); await page.locator('#box .bx-close').click(); await sleep(200);
    check(`at ${w}x${ht} so does its Close button`, await page.locator('#box').isHidden() && !(await page.evaluate(() => __page.sel)));
  });
  await page.setViewportSize({width: 1440, height: 900});
  await section('13b requirements', async () => {
    // Requirements: each linked phrase of the standard against what states it.
    await load('/?view=reqs');
    const r = await page.evaluate(() => { const O = __page.doc.objects; return {
      phrases: document.querySelectorAll('#reqs .req__said .req__phrase').length,
      linked: Object.values(O).filter(o => o.kind === 'passage').flatMap(p => p.phrases).filter(f => f.to.some(t => O[t.object])).length,
      cells: [...document.querySelectorAll('#doc .cell')].filter(e => e.offsetParent).length,
      wide: document.documentElement.scrollWidth - innerWidth,
      states: [...document.querySelectorAll('#reqs .reqt')].every(e => e.dataset.state === (__page.stateOf(e.dataset.st) || '')),
      results: [...document.querySelectorAll('#reqs .req__state')].every(e => e.textContent.trim().length > 0)}; });
    await shot('requirements');
    check('Requirements lists every linked phrase once, with Verus’s result for each linked item, and nothing else', r.phrases === r.linked && r.phrases > 0 && !r.cells && r.states && r.results && r.wide <= 0, JSON.stringify(r));
    const said = await page.locator('#reqs .reqt__words').first().innerText();
    check('the linked definition of word includes the whole sentence across doc lines', said.includes('the given 4 bytes.'));
    check('and says what word is before how it is trusted', said.indexOf('The 32-bit word') >= 0 && said.indexOf('The 32-bit word') < said.indexOf('in the trusted closure of') && /from_be_bytes\.\s*Show the definition$/.test(said.trim()), said);
    // A row is read at a glance: one name for an item, a clause as its sentence and expression, and no definition's text until asked.
    const t = await page.evaluate(() => { const rows = [...document.querySelectorAll('#reqs tr.req')], head = document.querySelector('#reqs .reqs__cols').children, li = document.querySelector('#reqs .reqt'), x = e => Math.round(e.getBoundingClientRect().left);
      return {twice: rows.filter(r => { const k = [...r.querySelectorAll('.reqt')].filter(e => e.querySelector('.reqt__kw, .reqt__code')).map(e => e.dataset.st + ' ' + e.querySelector('.reqt__rel').textContent); return new Set(k).size !== k.length; }).length,
        open: document.querySelectorAll('#reqs .reqt__whole:not([hidden])').length, clauses: document.querySelectorAll('#reqs .reqt__st > .reqt__code').length,
        cols: [x(head[0]) - x(li.querySelector('.reqt__head')), x(head[1]) - x(li.querySelector('.reqt__stated'))], tall: document.querySelector('#reqs').offsetHeight / innerHeight}; });
    check('each row names an item once for each relation, shows each linked clause as its expression, prints no definition unasked, and the two headings stand over their columns', !t.twice && !t.open && t.clauses > 10 && t.cols.every(d => Math.abs(d) <= 1) && t.tall < 16, JSON.stringify(t));
    const more = page.locator('#reqs .reqt .bx-more').first(), y0 = await more.evaluate(e => e.getBoundingClientRect().top);
    await more.click(); await sleep(200);
    const shown = await page.evaluate(() => { const w = document.querySelector('#reqs .reqt__whole'); return {text: w.innerText, says: w.closest('.reqt__st').querySelector('.bx-more').textContent}; });
    check('Show the definition opens the definition under its sentence without moving the sentence', shown.text.includes('spec fn word(') && !shown.text.includes('///') && shown.says === 'Hide the definition' && Math.abs(await more.evaluate(e => e.getBoundingClientRect().top) - y0) < 1, JSON.stringify(shown).slice(0, 200));
    await more.click(); await sleep(100);
    check('and closes it again', await page.locator('#reqs .reqt__whole').first().isHidden());
    await page.setViewportSize({width: 390, height: 844});
    check('the requirements summary fits a phone screen', await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    await page.setViewportSize({width: 1440, height: 900});
    const first = page.locator('#reqs .req__phrase').first(), words = await first.innerText(); await first.click(); await sleep(600);
    const there = await page.evaluate(() => { const e = document.querySelector('#doc .ph.lit'), q = e?.getBoundingClientRect(), b = document.querySelector('#back'); return {lit: e?.innerText, box: document.querySelector('#box:not([hidden]) .bx-lit')?.innerText, on: !!q && q.top > 0 && q.bottom < innerHeight, back: b?.textContent, view: __page.view}; });
    check('a phrase in the table opens in its sentence and in the column, with a button naming the way back', there.lit === words && there.box === words && there.on && there.back === 'Back to Requirements' && !there.view, JSON.stringify(there));
    await page.locator('#back').click(); await sleep(500);
    check('the way back returns to the table', await page.evaluate(() => __page.view?.kind === 'reqs' && !document.querySelector('#reqs').hidden && !document.querySelector('#back')));
    await page.locator('#reqs .reqt [data-name]').first().click(); await sleep(600);
    const cellThere = await page.evaluate(() => { const e = document.querySelector(`.cell[data-cell="${__page.active}"]`), q = e?.getBoundingClientRect(), b = document.querySelector('#back'); return {on: !!q && q.top < innerHeight && q.bottom > 0, back: b?.textContent, view: __page.view}; });
    check('an item in the table opens at its cell, with the same way back', cellThere.on && cellThere.back === 'Back to Requirements' && !cellThere.view, JSON.stringify(cellThere));
  });
  await load();
  await section('13c address', async () => {
    // The address, a reload, Back, and the reverse way: from a guarantee to the standard.
    const k = await page.evaluate(id => { const e = [...document.querySelectorAll('.ph.green[data-p]')].find(e => __page.doc.objects[e.dataset.p].phrases[+e.dataset.n].to.some(t => t.object === id && t.clause === 'one_bit')); e.scrollIntoView({block: 'center'}); e.click(); return [e.dataset.p, e.dataset.n, 'one_bit']; }, pad.id);
    await page.waitForFunction(() => /No current review is recorded/.test(document.querySelector('#box').innerText), null, {timeout: 8000}).catch(() => {});
    await sleep(300); const url = page.url(), box = await page.locator('#box').innerText();
    check('a green phrase says when no review of its specification is recorded, and names it', /Whether \w+ says what the standard says is for a person to judge\. No current review is recorded\./.test(box.replace(/\s+/g, ' ')), box.slice(-200).replace(/\s+/g, ' '));
    const want = await page.evaluate(([p, n]) => { const f = __page.doc.objects[p].phrases[+n]; return {relations: f.to.map(t => t.relation), notes: __page.doc.notes.filter(r => r.passage === p && r.phrase === +n).length}; }, k);
    check('the clicked phrase is quoted as the standard sets it, with its relation in words and each note on it', await page.locator('#box .bx-lit').innerText() === await page.locator('#doc .ph.lit').innerText() && want.relations.includes('specialises') && box.includes('Stated for a narrower case by') && want.notes > 0 && await page.locator('#box .n-note').count() === want.notes && box.includes('0x80'), JSON.stringify(want));
    await load(url.slice(URL.length)); const again = await page.locator('#doc .ph.lit').count();
    check('the address holds what is open, and a reload opens it again on screen', url.includes('p=' + k[0]) && again === 1 && await page.evaluate(() => { const r = document.querySelector('#doc .ph.lit').getBoundingClientRect(); return r.top > document.querySelector('#top').offsetHeight && r.bottom < innerHeight; }) && (await page.locator('#box').innerText()).includes('0x80'));
    await page.keyboard.press('Escape');
    await page.evaluate(([id, key]) => { const ed = __page.eds.get(id); ed.view.dom.scrollIntoView(); }, [pad.id]); await sleep(300);
    await cell(pad.id).locator(`[data-clause="${k[2]}"]`).first().click(); await sleep(400);
    const r = await page.evaluate(([id, key]) => { const o = __page.doc.objects[id], b = document.querySelector('#box'), R = e => e.getBoundingClientRect(), c = document.querySelector(`.cell[data-cell="${id}"]`);
      return {lit: document.querySelectorAll('#doc .ph.lit').length, linked: Object.values(__page.doc.objects).filter(p => p.kind === 'passage').flatMap(p => p.phrases).filter(f => f.to.some(t => t.object === id && t.clause === key)).length, listed: b.querySelectorAll('[data-phrase]').length,
        code: [...c.querySelectorAll('.clause.lit')].map(e => e.dataset.clause), key: b.querySelector('.bx-key')?.textContent, said: b.innerText.includes(o.clauses.find(k => k.key === key).words.split(' ')[0]), over: R(c.querySelector('.input')).right > R(b).left}; }, [pad.id, k[2]]); await shot('guarantee');
    check('clicking a guarantee marks it and every phrase linked to it, and the column says it and lists those phrases', r.lit > 0 && r.lit === r.linked && r.listed === r.linked && r.code.length && r.code.every(c => c === k[2]) && r.key === k[2] && r.said && !r.over, JSON.stringify(r));
    await page.locator('#box [data-phrase]').first().click(); await sleep(500);
    check('a phrase in that list is one press away, on screen, with a way back', await page.evaluate(() => { const e = document.querySelector('#doc .ph.lit').getBoundingClientRect(); return e.top > 30 && e.bottom < innerHeight && !!__page.sel?.p && /^Back to /.test(document.querySelector('#box #back')?.textContent); }));
    await page.goBack(); await sleep(400);
    check('Back returns to the guarantee', await page.evaluate(([id, key]) => __page.sel?.o === id && __page.sel?.c === key, [pad.id, k[2]]), JSON.stringify(await page.evaluate(() => __page.sel)));
    await page.keyboard.press('Escape'); await page.keyboard.press('Escape');
  });

  // 14. Questions on anything: right-click or control-click.
  await section('14 questions', async () => {
    await cell(digest.id).locator('.cm-line').nth(3).click({button: 'right', position: {x: 200, y: 5}}); await sleep(600);
    const b = page.locator('#box'), t = await b.innerText(); await shot('ask');
    check('right-click opens the dependencies of that cell, each closed', ['Specification dependencies', 'Referenced in the body', 'Trusted items and assumptions', 'Referenced by', 'Specification history'].every(q => t.includes(q)) && await b.locator('details[open]').count() === 0);
    await b.getByText('Trusted items and assumptions').click(); await sleep(300);
    check('an answer names cells, and a name goes to its cell', await b.locator('details[open] [data-name]').count() > 0);
    await b.getByText('Identity in the store').click(); await sleep(300);
    check('the identity of an item lists its id and hash and no empty entry', await b.locator('details[open] .qa__a').evaluate(e => /#[0-9a-f]{6,}/.test(e.textContent) && !/\bnull\b|\bundefined\b|\bfalse\b/.test(e.textContent)), (await b.locator('details[open] .qa__a').innerText()).slice(0, 160));
    // The sheet stands over the foot of the page, so on a phone it is closed before the next right-click on the lines it stood over.
    await page.setViewportSize({width: 390, height: 844}); await sleep(500); await rest(); await cell(digest.id).locator('.cm-line').nth(3).click({button: 'right', position: {x: 60, y: 5}}); await sleep(600);
    await b.getByText('Referenced in the body').click(); await sleep(400);
    check('on a phone an open list stays inside the window', await b.evaluate(e => { const r = e.getBoundingClientRect(), s = document.querySelector('#side').getBoundingClientRect(); return e.offsetHeight > 0 && r.left >= 0 && r.right <= innerWidth && e.scrollWidth <= e.clientWidth && s.top > 0 && s.bottom <= innerHeight; }));
    await page.keyboard.press('Escape'); await page.keyboard.press('Escape'); await page.setViewportSize({width: 1440, height: 900}); await sleep(700); await cell(digest.id).scrollIntoViewIfNeeded(); await cell(digest.id).locator('.cm-line').nth(3).click({button: 'right', position: {x: 200, y: 5}}); await sleep(600);
    await b.getByText('Trusted items and assumptions').click(); await sleep(300);
    await b.getByText('Record review of this specification').click(); await sleep(700);
    check('a review is recorded with its name', /Reviewed by Test, just now\. Specification unchanged since\./.test(await b.innerText()));
    await b.locator('details[open] [data-name]').first().click(); await sleep(400);
    check('the name in the answer went there, and the column now explains that item', await page.evaluate(() => { const P = __page, o = P.doc.objects[P.active], r = document.querySelector('.cell.is-on').getBoundingClientRect(); return !!o.trusted && P.sel?.o === P.active && !P.sel.ask && document.querySelector('#box .n-name').textContent === o.name && r.top < innerHeight && r.bottom > 0; }));
  });

  // 15. Something taken on trust that RustCrypto's code contradicts, and a line that says nothing.
  await section('15 trust', async () => {
    await api('/api/edit', {object: getPos.id, field: 'statement', text: getPos.statement.replace('position < 64', 'position < 60'), by: 'test'});
    await page.waitForFunction(id => __page.live.states[id] === 'refuted' && __page.live.messages[id]?.some(m => m.example), getPos.id, {timeout: 120000}).catch(() => {}); await sleep(500);
    const said = await cell(getPos.id).locator('.out').innerText(), on = await cell(digest.id).locator('.out').innerText();
    check('a counterexample in the published code is marked, and its dependents are not green', said.startsWith('Counterexample: a run of the published function returns a value that does not satisfy this ensures clause.') && await stateOf(digest.id) === 'blocked' && on.includes('get_pos'), `${said.slice(0, 120)} | ${on}`);
    await api('/api/edit', {object: getPos.id, field: 'statement', text: getPos.statement, by: 'test'}); d = await settled(); await sleep(500);
    const c = d.objects[pad.id].clauses.filter(c => c.role === 'ensures').pop();
    await page.evaluate(([id, key, d]) => __page.news({version: __page.doc.version, states: {...d.states, [id]: 'hollow'}, messages: {...d.messages, [id]: [{clause: key, text: 'trivial postcondition', detail: 'Verus proves it from the requires clauses alone.'}]}, working: {}, proposals: []}), [pad.id, c.key, d]); await sleep(300);
    const h = await cell(pad.id).locator('.out').innerText();
    check('a trivial postcondition is never green, and is named under the cell', await stateOf(pad.id) === 'hollow' && h.includes('Specification defect: trivial postcondition') && h.includes('Verus proves it from the requires clauses alone.'), h.replace(/\n+/g, ' | '));
    await load();
  });

  // 16. The standard's formulas are typeset, whole, and say what NIST's text says.
  await section('16 formulas', async () => {
    const r = await page.evaluate(() => {
      const bad = [], cut = [], said = e => [...e.childNodes].map(n => n.nodeType === 3 ? n.nodeValue : n.matches('[role=math]') ? n.getAttribute('aria-label') : n.childNodes.length ? said(n) : '').join(''), flat = s => s.replace(/[\s()]/g, '');
      for (const p of Object.values(__page.doc.objects).filter(o => o.kind === 'passage')) { const e = document.querySelector(`#doc [data-passage="${p.id}"]`); if (e && flat(said(e)) !== flat(p.text)) bad.push(p.id + ': ' + flat(said(e)).slice(0, 80)); }
      for (const e of document.querySelectorAll('#doc .eq')) if (e.scrollWidth > e.clientWidth + 1) cut.push(e.getAttribute('aria-label').slice(0, 40));
      return {n: document.querySelectorAll('#doc .katex').length, wrong: document.querySelectorAll('#doc .katex-error').length, bad, cut};
    });
    check('every formula is typeset, whole, and says what the standard says', r.n > 20 && !r.wrong && !r.bad.length && !r.cut.length, `${r.n} formulas ${JSON.stringify([r.bad, r.cut]).slice(0, 300)}`);
  });
  check('no errors in the page', !errors.length, errors.slice(0, 3).join(' | '));
} catch (e) {
  check('the run finished', false, String(e.stack || e)); await shot('stopped').catch(() => {}); console.log(errors.join('\n'));
} finally { await browser.close(); }
const failed = results.filter(r => !r.ok);
console.log(`${results.length - failed.length} passed, ${failed.length} failed`);
process.exit(failed.length ? 1 : 0);
