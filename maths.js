'use strict';
// The standard's formulas, typeset. fips.json keeps NIST's text as plain characters, so a phrase can be found in
// it exactly; this reads those characters as mathematics and has KaTeX (MIT, borrowed/katex) set them.
const SUP = {'⁰': '0', '¹': '1', '²': '2', '³': '3', '⁴': '4', '⁵': '5', '⁶': '6', '⁷': '7', '⁸': '8', '⁹': '9', '⁺': '+', '⁻': '-', '⁽': '(', '⁾': ')', 'ⁿ': 'n', 'ⁱ': 'i', 'ʷ': 'w', 'ᴺ': 'N', 'ˢ': 's', 'ᵗ': 't', 'ʰ': 'h'};
const SUB = {'₀': '0', '₁': '1', '₂': '2', '₃': '3', '₄': '4', '₅': '5', '₆': '6', '₇': '7', '₈': '8', '₉': '9', '₊': '+', '₋': '-', 'ₜ': 't'};
const SIGN = {'∧': '\\wedge ', '∨': '\\vee ', '⊕': '\\oplus ', '¬': '\\neg ', '‖': '\\,\\|\\,', '≤': '\\le ', '≥': '\\ge ', '≡': '\\equiv ', 'Σ': '\\Sigma ', 'σ': '\\sigma ', 'ℓ': '\\ell ', '…': '\\ldots ', '{': '\\{', '}': '\\}'};
const supers = Object.keys(SUP).join(''), subs = Object.keys(SUB).join('');
const run = (s, map) => [...s].map(c => map[c]).join('');

function latex(s) {
  return s
    .replace(new RegExp(`\\{([${supers}]+)\\}`, 'g'), (_, x) => `\u0001${run(x, SUP)}\u0002`)
    .replace(/[{}∧∨⊕¬‖≤≥≡Σσℓ…]/g, c => SIGN[c])
    .replace(/\u0001(\d+)\u0002/g, '^{\\{$1\\}}')
    .replace(new RegExp(`[${subs}]+`, 'g'), x => `_{${run(x, SUB)}}`)
    .replace(new RegExp(`[${supers}]+`, 'g'), x => { const t = run(x, SUP); return /^(st|th)$/.test(t) ? `^{\\text{${t}}}` : `^{${t}}`; })
    .replace(/<</g, '\\ll ').replace(/>>/g, '\\gg ').replace(/(?<!\\)</g, '\\lt ')
    .replace(/\b(ROTR|SHR|Ch|Maj)\b/g, '\\operatorname{$1}').replace(/\bmod\b/g, '\\bmod ')
    .replace(/\b(?=[0-9a-f]*\d)(?=[0-9a-f]*[a-f])[0-9a-f]{8}\b/g, '\\mathtt{$&}');
}

function set(tex, text, display) {
  const e = document.createElement('span');
  e.className = display ? 'eq' : 'mi';
  e.setAttribute('role', 'math');
  e.setAttribute('aria-label', text);
  katex.render(tex, e, {output: 'html', displayMode: false, throwOnError: false, strict: 'ignore'});
  return e;
}

const aligned = rows => `\\begin{aligned}${rows.join('\\\\')}\\end{aligned}`;
const isRow = l => /[=‖]|\s{4,}\d/.test(l) && !/[a-z]{4,}|\bFor\b|\bto\b/.test(l);
const isHex = l => /^\s*(?:[0-9a-f]{8}\s*){2,}$/.test(l);

// Words of a sentence that are mathematics: a letter standing for something, a formula, a number beside an operator.
const CALL = new RegExp(`(?:ROTR|SHR|Ch|Maj|[Σσ][₀₁]\\{[${supers}]+\\})[${supers}]*\\([^()]*\\)`, 'g');
const OP = /^(?:[+=<>≤≥≡-]|mod|\)|\()$/;
const strong = w => new RegExp(`[${supers}${subs}ℓ∧∨⊕¬‖]|<<|>>|^[A-Za-z]=|^\\{W`).test(w) || /^[b-zB-HJ-Z]$/.test(w);
function sentence(text) {
  const out = [], parts = text.replace(CALL, m => m.replace(/ /g, ' ')).split(/( )/);
  const word = p => { const m = p.match(/^([(“]?)(.*?)([,.;:”]*)$/s); return m; };
  let i = 0;
  const kind = p => { const [, , w] = word(p); if (OP.test(p) || OP.test(w)) return 'op'; if (strong(w) || p === 'a,' || /^\([a-z]$/.test(p)) return 'yes'; if (/^\d+\)?$/.test(w) || w === 'a') return 'maybe'; return ''; };
  while (i < parts.length) {
    if (parts[i] === ' ' || !kind(parts[i])) {
      const b = parts[i].match(/^([a-z])(-bit)(.*)$/);
      if (b) out.push(set(b[1], b[1]), b[2] + b[3]); else out.push(parts[i]);
      i++; continue;
    }
    let j = i, seen = [];
    while (j < parts.length && kind(parts[j])) { seen.push(kind(parts[j])); if (/[,.;:]$/.test(parts[j])) { j++; break; } if (parts[j + 1] === ' ' && parts[j + 2] && kind(parts[j + 2]) && (kind(parts[j]) === 'op' || kind(parts[j + 2]) === 'op')) { j += 2; } else { j++; break; } }
    const whole = parts.slice(i, j).join('');
    if (seen.includes('yes') || (seen.includes('op') && seen.includes('maybe'))) {
      let m = whole.match(/^(“?)(.*?)([,.;:”]*)$/s), a = m[1], w = m[2], z = m[3];
      const count = c => w.split(c).length - 1;
      if (w.startsWith('(') && count('(') > count(')')) { a += '('; w = w.slice(1); }
      if (w.startsWith('(') && w.endsWith(')') && /^\([a-z]=/.test(w)) { a += '('; w = w.slice(1, -1); z = ')' + z; }
      while (w.endsWith(')') && count(')') > count('(')) { w = w.slice(0, -1); z = ')' + z; }
      out.push(a, set(latex(w.replace(/ /g, ' ')), w), z);
    } else out.push(whole);
    i = j;
  }
  const joined = [];
  for (const x of out) if (typeof x === 'string' && typeof joined[joined.length - 1] === 'string') joined[joined.length - 1] += x; else if (x) joined.push(x);
  return joined;
}

// A formula wider than its column is set smaller, never cut and never broken; below two thirds it scrolls.
function fitMaths(root) {
  for (const e of root.querySelectorAll('.eq')) {
    const have = e.clientWidth, measure = () => { const r = document.createRange(); r.selectNodeContents(e.querySelector('.katex')); return r.getBoundingClientRect().width; };
    const put = tex => katex.render(tex, e, {output: 'html', displayMode: false, throwOnError: false, strict: 'ignore'});
    if (e.tex && have) put(e.tex[0]);
    let k = e.querySelector('.katex');
    k.style.fontSize = '';
    let need = measure();
    if (e.tex && have && have / need < 0.8) { put(e.tex[1]); k = e.querySelector('.katex'); need = measure(); }
    if (have && need > have) k.style.fontSize = `${Math.max(0.66, 1.06 * have / need * 0.985).toFixed(3)}em`;
  }
}

// Text from the standard as nodes: rows of formulas lined up at their equals signs, tables of constants in columns.
function typeset(text) {
  const no = text.match(/^\s*\((\d\.\d)\)\s*$/);
  if (no) { const e = document.createElement('span'); e.className = 'eqno'; e.textContent = no[1]; return [e]; }
  const lines = text.split('\n'), out = [];
  for (let i = 0; i < lines.length;) {
    let j = i;
    if (isHex(lines[i])) {
      while (j < lines.length && isHex(lines[j])) j++;
      const t = document.createElement('span'); t.className = 'hex';
      for (const w of lines.slice(i, j).join(' ').trim().split(/\s+/)) { const c = document.createElement('span'); c.textContent = w; t.append(c, ' '); }
      out.push(t);
    } else if (isRow(lines[i])) {
      while (j < lines.length && isRow(lines[j])) j++;
      const rows = lines.slice(i, j);
      if (/\S\s{4,}\S/.test(rows[0]) && /^\s{4,}/.test(rows[1] || '')) {
        const [left, first] = rows[0].split(/ = (.*)/s);
        const cells = [first, ...rows.slice(1)].map(r => r.trim().split(/\s{4,}/).map(latex).join(' & '));
        const cases = cs => `${latex(left)} = \\begin{cases}${cs.join('\\\\[0.2em]')}\\end{cases}`, e = set(cases(cells), rows.join('\n'), true);
        // In a narrow column each condition goes under its own case.
        e.tex = [cases(cells), cases(cells.map(c => c.replace(' & ', '\\\\ \\quad ')))];
        out.push(e);
      } else {
        // Eight short rows read better as two columns of four, each read downwards.
        // Words joined end to end are a long row: the second half goes under the first.
        const tex = rows.flatMap(r => { const w = r.split(' ‖ '), n = w.length / 2; return w.length > 6 ? ['&' + latex(w.slice(0, n).join(' ‖ ')) + '\\,\\|', '&' + latex(w.slice(n).join(' ‖ '))] : [latex(r).replace('=', '&=')]; }), half = Math.ceil(tex.length / 2);
        const all = tex.length < 6 ? tex : tex.slice(0, half).map((r, k) => r + (tex[half + k] ? ' &\\qquad ' + tex[half + k] : ''));
        out.push(set(aligned(all), rows.join('\n'), true));
      }
    } else {
      if (out.length && lines[i].trim()) out.push(document.createElement('br'));
      out.push(...sentence(lines[i])); j = i + 1;
    }
    i = j;
  }
  return out;
}
