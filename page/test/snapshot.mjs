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
    await page.waitForSelector('html[data-snapshot] .cm-content');
    await page.evaluate(() => document.fonts.ready);
  };
  const checkPhrase = async () => {
    await page.locator('#box').waitFor();
    const text = await page.locator('#box').innerText();
    for (const word of ['smallest', 'whole_blocks', 'zero_bytes_under_64']) assert.ok(text.includes(word), word);
  };
  await load('');
  assert.ok(await page.evaluate(() => __page.doc.run.no_cheating.ok));
  assert.ok(await page.evaluate(() => [...__page.eds.values()].every(ed => ed.view.state.readOnly && !ed.view.contentDOM.isContentEditable)));
  await page.locator('#kernel').click();
  assert.match(await page.locator('#runs').innerText(), /--no-cheating/);
  await page.keyboard.press('Escape');
  await page.getByText('Try the padding example').click();
  await checkPhrase();
  const link = page.url();
  await page.getByRole('tab', {name: /Requirements/}).click();
  await page.locator('#reqs .req__phrase').filter({hasText: 'smallest'}).click();
  await checkPhrase();
  await page.getByRole('tab', {name: /Trusted/}).click();
  await page.getByRole('tab', {name: /Spec/}).click();
  await page.getByRole('tab', {name: /Notebook/}).click();
  const cell = page.locator('.cell--code').first();
  await cell.hover();
  await cell.locator('[title="Dependencies and assumptions"]').click();
  await page.getByText('Specification dependencies', {exact: true}).click();
  assert.equal(await page.locator('#box input').count(), 0);
  assert.doesNotMatch(await page.locator('#box').innerText(), /Loading/);
  await page.setViewportSize({width: 390, height: 844});
  await load(link);
  await checkPhrase();
  assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  assert.deepEqual(errors, []);
  console.log('Read-only site passed', link);
} finally {
  await browser.close();
}
