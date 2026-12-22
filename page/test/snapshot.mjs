// Point this at the static export, including any Pages subdirectory.
import assert from 'node:assert/strict';
import {chromium} from 'playwright';

const base = new URL(process.argv[2] || 'http://127.0.0.1:8742/');
const browser = await chromium.launch({channel: 'chrome'});
try {
  const page = await browser.newPage({viewport: {width: 1440, height: 900}});
  const errors = [];
  page.on('pageerror', e => errors.push(e.message));
  page.on('response', r => { if (r.status() >= 400) errors.push(r.status() + ' ' + r.url()); });
  page.on('request', r => {
    if (r.method() !== 'GET' || r.url().includes('/api/')) errors.push(r.method() + ' ' + r.url());
  });
  const load = async query => {
    await page.goto(new URL(query, base).href);
    await page.waitForSelector('html[data-snapshot] .cell--code .row', {state: 'attached'});
    await page.evaluate(() => document.fonts.ready);
  };
  const checkPhrase = async () => {
    await page.locator('#box').waitFor();
    const text = await page.locator('#box').innerText();
    for (const word of ['smallest', 'whole_blocks', 'zero_bytes_under_64']) assert.ok(text.includes(word), word);
    assert.equal(await page.locator('#box input').count(), 0);
  };
  // The phrase in the address is lit and on screen: under the bar, and above the sheet in a narrow window.
  const lit = () => page.evaluate(() => {
    const e = document.querySelectorAll('#doc .ph.lit'), r = e[0]?.getBoundingClientRect(), side = document.querySelector('#side');
    const foot = innerWidth < 1100 && side.offsetHeight ? side.getBoundingClientRect().top : innerHeight;
    return {n: e.length, at: e[0] && `${e[0].dataset.p}|${e[0].dataset.n}`, on: !!r && r.top >= document.querySelector('#top').offsetHeight && r.bottom <= foot};
  });
  const phraseOn = async (at, what) => {
    await page.waitForFunction(at => { const e = document.querySelector('#doc .ph.lit'); return e && `${e.dataset.p}|${e.dataset.n}` === at; }, at, {timeout: 5000}).catch(() => {});
    await page.waitForTimeout(300);
    assert.deepEqual(await lit(), {n: 1, at, on: true}, what);
  };

  await load('');
  assert.ok(await page.evaluate(() => __page.doc.run.no_cheating.ok));
  assert.ok(await page.evaluate(() => [...__page.eds.values()].every(ed => ed.view.state.readOnly && !ed.view.contentDOM.isContentEditable)));
  // Every cell is a line until it is pressed.
  assert.equal(await page.evaluate(() => __page.open.length), 0, 'the site starts with its code shut');
  const cell = page.locator('.cell--code').first();
  assert.ok(await cell.locator('.cm-content').isHidden());
  await cell.locator('.row').click();
  assert.ok(await cell.locator('.cm-content').isVisible(), 'a press on a row opens its code');
  assert.equal(await page.evaluate(() => __page.open.length), 1);
  await page.getByText('Specification dependencies', {exact: true}).click();
  assert.equal(await page.locator('#box input').count(), 0);
  assert.doesNotMatch(await page.locator('#box').innerText(), /Loading/);

  await page.locator('#kernel').click();
  assert.match(await page.locator('#runs').innerText(), /--no-cheating/);
  await page.keyboard.press('Escape');
  await page.getByText('Try the padding example').click();
  await checkPhrase();
  const link = page.url();
  await page.getByRole('tab', {name: /Requirements/}).click();
  await page.locator('#reqs .req__phrase').filter({hasText: 'smallest'}).click();
  await checkPhrase();
  for (const [name, kind] of [['Trusted', 'trusted'], ['Spec', 'spec'], ['Requirements', 'reqs'], ['Notebook', null]]) {
    await page.getByRole('tab', {name: new RegExp(name)}).click();
    assert.equal(await page.evaluate(() => __page.view?.kind ?? null), kind, name);
    assert.ok(await page.evaluate(() => [...document.querySelectorAll('#doc .cell, #reqs tr.req')].some(e => e.offsetHeight)), name + ' shows something');
  }

  for (const [width, height] of [[1440, 900], [390, 844]]) {
    await page.setViewportSize({width, height});
    await load('?p=5.1.1-b&n=3');
    await checkPhrase();
    await phraseOn('5.1.1-b|3', `the address opens its phrase at ${width}`);
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), `no sideways overflow at ${width}`);
    // The neighbours in the order of the standard, by the buttons and by the arrow keys.
    const [last, next] = await page.evaluate(() => {
      const all = __page.doc.blocks.map(b => __page.doc.objects[b]).filter(p => p?.kind === 'passage').flatMap(p => p.phrases.map((f, n) => [f, `${p.id}|${n}`])).filter(([f]) => f.to.some(t => __page.doc.objects[t.object])).map(x => x[1]);
      const at = all.indexOf('5.1.1-b|3');
      return [all[at - 1], all[at + 1]];
    });
    await page.getByRole('button', {name: /Next phrase/}).click(); await phraseOn(next, 'the next phrase');
    await page.getByRole('button', {name: /Previous phrase/}).click(); await phraseOn('5.1.1-b|3', 'and back');
    await page.keyboard.press('ArrowLeft'); await phraseOn(last, 'the left arrow');
    await page.keyboard.press('ArrowRight'); await phraseOn('5.1.1-b|3', 'the right arrow');
    await load('?view=reqs');
    assert.ok(await page.locator('#reqs .req__phrase').first().isVisible(), 'the address opens Requirements');
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), `Requirements fits ${width}`);
  }
  // The columns stand side by side and never over one another, no formula is cut, and nothing runs off the side.
  for (const width of [1440, 1360, 1240, 1239, 1100, 1099, 820, 390]) {
    await page.setViewportSize({width, height: 844});
    for (const query of ['?p=6.2.2-d&n=0', '?view=reqs']) {
      await load(query); await page.waitForTimeout(500);
      const at = await page.evaluate(() => {
        const seen = s => { const e = document.querySelector(s), r = e.getBoundingClientRect(); return r.width && getComputedStyle(e).display !== 'none' ? r : null; };
        const toc = seen('#toc'), page = seen('.page'), side = seen('#side'), reqs = document.body.classList.contains('in-reqs');
        return {over: document.documentElement.scrollWidth - innerWidth,
          columns: reqs || ((!toc || toc.right <= page.left + 1) && page.width >= Math.min(innerWidth, 560) - 1 && (innerWidth < 1100 || (side.width >= 380 && side.left >= page.right - 1))),
          cut: [...document.querySelectorAll('.eq')].filter(e => e.clientWidth && e.scrollWidth > e.clientWidth + 1).map(e => e.getAttribute('aria-label').slice(0, 24))};
      });
      assert.deepEqual(at, {over: 0, columns: true, cut: []}, `${query} at ${width}`);
    }
  }

  // A jump from the explanation names the way back. Back and Forward both return to the line that was being read.
  await page.setViewportSize({width: 1440, height: 900});
  const y = () => page.evaluate(() => Math.round(scrollY)), near = (a, b, what) => assert.ok(Math.abs(a - b) < 4, `${what}: ${a} and ${b}`);
  await load('?p=5.1.1-b&n=3'); await page.waitForTimeout(500);
  assert.equal(await page.locator('#back').count(), 0);
  const phraseAt = await y();
  await page.getByRole('button', {name: 'Show in code'}).first().click(); await page.waitForTimeout(500);
  const codeAt = await y();
  assert.match(await page.locator('#box #back').innerText(), /^Back to 5\.1\.1/);
  await page.locator('#back').click(); await page.waitForTimeout(500); near(await y(), phraseAt, 'Back returns to the phrase');
  assert.equal(await page.locator('#back').count(), 0);
  await page.goForward(); await page.waitForTimeout(500); near(await y(), codeAt, 'Forward returns to the code');

  // The contents mark the section that was pressed, the last ones too.
  await load('');
  const wrong = [];
  for (const [i, name] of (await page.locator('#toc .toc__sec').allInnerTexts()).entries()) {
    await page.locator('#toc .toc__sec').nth(i).click(); await page.waitForTimeout(200);
    const here = await page.evaluate(() => document.querySelector('#toc .is-here')?.closest('.toc__top > li')?.querySelector('.toc__sec')?.innerText);
    if (here !== name) wrong.push([name, here]);
  }
  assert.deepEqual(wrong, [], 'the contents mark the section that was pressed');

  // By keyboard: Enter goes into the explanation, and Escape goes back to the phrase.
  await load('');
  await page.locator('#doc .ph[data-p="5.1.1-b"][data-n="3"]').focus();
  await page.keyboard.press('Enter'); await page.waitForTimeout(200);
  assert.equal(await page.evaluate(() => document.activeElement.id), 'box');
  await page.keyboard.press('Escape'); await page.waitForTimeout(200);
  assert.equal(await page.evaluate(() => document.activeElement.dataset.n), '3', 'Escape goes back to the phrase');
  await page.keyboard.press('ControlOrMeta+p'); await page.keyboard.type('zzzz');
  assert.equal(await page.locator('#find li').innerText(), 'No matches');
  await page.keyboard.press('Escape');

  await load(link);
  await checkPhrase();
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.deepEqual(errors, []);
  console.log('Read-only site passed', link);
} finally {
  await browser.close();
}
