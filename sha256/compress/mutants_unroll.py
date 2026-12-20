#!/usr/bin/env python3
"""Plant bugs one at a time in RustCrypto's unroll.rs and check that Verus rejects each.

Each bug is one exact text replacement in ../upstream/unroll.rs, made before build_unroll.py expands repeat64!,
so a bug in the round body is in all 64 rounds, as it would be in the published crate.
"""
import sys
from concurrent.futures import ThreadPoolExecutor
import build_unroll, mutants

BUGS = {
    'Sigma1 rotates by 12 instead of 11': ('e.rotate_right(11)', 'e.rotate_right(12)'),
    'sigma0 rotates by 17 instead of 18': ('w15.rotate_right(18)', 'w15.rotate_right(17)'),
    'T1 adds g where it should add h (swapped round argument)': ('.wrapping_add(w)\n            .wrapping_add(h);', '.wrapping_add(w)\n            .wrapping_add(g);'),
    'f takes g instead of e (swapped variable)': ('f = e;', 'f = g;'),
    'K index i + 1 instead of i': ('.wrapping_add(rk(i))', '.wrapping_add(rk((i + 1) % 64))'),
    'schedule reads W t-6 instead of W t-7': ('.wrapping_add(block[(i - 7) % 16])', '.wrapping_add(block[(i - 6) % 16])'),
    'Maj uses d instead of c': ('let maj = (a & b) ^ (a & c) ^ (b & c);', 'let maj = (a & b) ^ (a & c) ^ (b & d);'),
    'missing final addition for H7': ('state[7] = state[7].wrapping_add(h);', 'state[7] = h;'),
}


def main():
    source = build_unroll.UNROLL.read_text()
    runs = []
    for name, (a, b) in BUGS.items():
        assert source.count(a) == 1, (source.count(a), a)
        runs.append((name, build_unroll.make(source.replace(a, b))))
    with ThreadPoolExecutor(3) as pool:
        results = list(pool.map(lambda r: mutants.check(r[1]), runs))
    print(f'Unchanged file: {mutants.check(build_unroll.make())}')
    print('\nBugs planted in RustCrypto sha2 0.11.0 unroll.rs')
    for (name, _), result in zip(runs, results):
        print(f'  {result:<60} {name}')
    if any(r == 'ACCEPTED' for r in results): sys.exit(1)


if __name__ == '__main__':
    main()
