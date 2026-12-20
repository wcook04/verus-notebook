#!/usr/bin/env python3
"""Plant bugs one at a time and check that Verus rejects each.

  mutants.py         bugs in RustCrypto's code, then edits to the FIPS definitions

Each bug is one exact text replacement in compress.rs as build.py writes it. The replaced text must occur exactly
once, and it is always RustCrypto's own code (or, in the second list, a FIPS definition), never a proof hint.
For each run the script prints whether Verus accepts or rejects, and which functions it rejects.
"""
import re, sys
from concurrent.futures import ThreadPoolExecutor

CODE_BUGS = {
    'Sigma1 rotates by 12 instead of 11': ('e.rotate_right(11)', 'e.rotate_right(12)'),
    'sigma0 rotates by 17 instead of 18': ('w15.rotate_right(18)', 'w15.rotate_right(17)'),
    'sigma1 rotates where it should shift': ('(w2.rotate_right(19)) ^ (w2 >> 10)', '(w2.rotate_right(19)) ^ (w2.rotate_right(10))'),
    'schedule reads W t-6 instead of W t-7': ('.wrapping_add(block[(i - 7) % 16])', '.wrapping_add(block[(i - 6) % 16])'),
    'f takes g instead of e (swapped variable)': ('f = e;', 'f = g;'),
    'Ch uses f where it should use g': ('((!e) & g)', '((!e) & f)'),
    'Maj drops the (b & c) term': ('let maj = (a & b) ^ (a & c) ^ (b & c);', 'let maj = (a & b) ^ (a & c);'),
    'e gets T2 instead of T1': ('e = d.wrapping_add(t1);', 'e = d.wrapping_add(t2);'),
    'T1 leaves out W t': ('.wrapping_add(w)\n            .wrapping_add(h);', '.wrapping_add(h);'),
    'only 63 rounds': ('for i in 0..64', 'for i in 0..63'),
    'missing final addition for H7': ('state[7] = state[7].wrapping_add(h);', 'state[7] = h;'),
    'K0 off by one in consts.rs': ('0x428a2f98, 0x71374491', '0x428a2f99, 0x71374491'),
    'H(0) word 0 off by one in consts.rs': ('0x6a09e667, 0xbb67ae85', '0x6a09e668, 0xbb67ae85'),
    'block words read in reverse order': ('&block[4 * i..]', '&block[4 * (15 - i)..]'),
    'bit length counts bytes, not bits': ('let bit_len = 8 * (', 'let bit_len = ('),
}

# Edits to the FIPS definitions themselves. NIST's "abc" example should catch each, independently of the code.
# The abc.rs example also constructs Vars. Match the schedule call, not a neighbouring doc line.
ROUND = ('    let T1 = add(add(add(add(v.h, Sigma1(v.e)), Ch(v.e, v.f, v.g)), K(t)), W(M, t));\n'
         '    let T2 = add(Sigma0(v.a), Maj(v.a, v.b, v.c));\n'
         '    Vars { h: v.g, g: v.f, f: v.e, e: add(v.d, T1), ')
SPEC_EDITS = {
    'Sigma1 with ROTR 7 instead of ROTR 6': ('ROTR(6, x) ^ ROTR(11, x) ^ ROTR(25, x)', 'ROTR(7, x) ^ ROTR(11, x) ^ ROTR(25, x)'),
    'Maj with y | z for the last term': ('(x & y) ^ (x & z) ^ (y & z)', '(x & y) ^ (x & z) ^ (y | z)'),
    'schedule with W t-6': ('W(M, t - 7)), sigma0', 'W(M, t - 6)), sigma0'),
    'round with e = d + T2': (ROUND, ROUND.replace('add(v.d, T1)', 'add(v.d, T2)')),
}


def functions_with_errors(text, output):
    """The names of the functions whose lines Verus reports."""
    starts = [(i + 1, m[1]) for i, line in enumerate(text.splitlines())
              for m in [re.search(r'\b(?:fn|static|const) (\w+)', line)] if m]
    names = set()
    # the first location after each error line is where the error is
    for line in map(int, re.findall(r'^error[^\n]*\n\s*--> compress\.rs:(\d+):', output, re.M)):
        before = [name for at, name in starts if at <= line]
        if before: names.add(before[-1])
    return sorted(names)


def check(text):
    import build
    verified, errors, output = build.verus(text)
    if verified is None and 'which evaluates to false' in output:
        return f'rejected (evaluates to false in {", ".join(functions_with_errors(text, output))})'
    if verified is None:
        return 'REJECTED (does not compile)'
    if errors == 0:
        return 'ACCEPTED'
    why = ' (resource limit)' if output.count('rlimit) exceeded') == errors else ''
    return f'rejected ({errors} errors{why} in {", ".join(functions_with_errors(text, output))})'


def plant(text, a, b):
    assert text.count(a) == 1, (text.count(a), a)
    return text.replace(a, b)


def main():
    import build
    real = build.build()
    runs = [('code', name, plant(real, a, b)) for name, (a, b) in CODE_BUGS.items()]
    runs += [('spec', name, plant(real, a, b)) for name, (a, b) in SPEC_EDITS.items()]
    with ThreadPoolExecutor(3) as pool:
        results = list(pool.map(lambda r: check(r[2]), runs))
    print(f'Unchanged file: {check(real)}')
    print('\nBugs planted in RustCrypto sha2 0.11.0')
    for (kind, name, _), result in zip(runs, results):
        if kind == 'code': print(f'  {result:<60} {name}')
    print('\nEdits to the FIPS definitions (nist_abc and abc_* are the "abc" example)')
    for (kind, name, _), result in zip(runs, results):
        if kind == 'spec': print(f'  {result:<60} {name}')
    if any(r == 'ACCEPTED' for r in results): sys.exit(1)


if __name__ == '__main__':
    main()
