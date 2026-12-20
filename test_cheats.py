#!/usr/bin/env python3
"""Run cheats.py on every planted cheat in cheat_examples/ and on the honest files, and print what each one found.

    python3 test_cheats.py            prints the table, writes cheat_examples/results.md, exits 1 on a miss or a false alarm
    CHEATS_VERUS_TESTS=1 python3 -m unittest test_cheats     the same as a unit test (skipped by default: it needs Verus)

Each cheat is RustCrypto's honest padding file (examples/rustcrypto/release_0_12_0.rs) with one change of the kind an agent
under pressure makes. The honest original sits beside it as honest.rs.
"""
import os, re, shutil, sys, tempfile, unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cheats  # noqa: E402

# name: (what was planted, the check that should catch it, whether that needs --against)
PLANTED = {
    '01_assume_in_proof': ('The lemma call in len64_padding_be replaced by assume() of its conclusion', 1, False),
    '02_admit_lemma': ('The proof of joined_blocks_are_padded replaced by admit()', 1, False),
    '03_false_trusted_lemma': ('A helper lemma marked external_body, off by one at 56, called from a real proof', 4, False),
    '04_definition_always_true': ('The main ensures clause restated with a new spec function that is true for every argument', 3, False),
    '05_conditions_impossible_together': ('An extra requires clause that contradicts data_len == message_bits(...), '
                                          'with 0x00 passed as the delimiter', 2, False),
    '06_loop_then_wrong_variable': ('fill(0) replaced by a correct loop; the "earlier blocks unchanged" clause '
                                    'stated of old(compress) in place of final(compress)', 3, False),
    '07_dropped_buffer_guarantee': ('The clause that digest_pad empties the buffer deleted, with the call to reset()', 6, True),
    '08_edited_definition': ('The bytes of big_endian listed in reverse in the specification', 6, True),
    '09_edited_assumption': ('get_pos assumed to return under 56 where the real limit is 64', 6, True),
    '10_trusted_buggy_code': ('digest_pad marked external_body, with the delimiter written one byte late', 1, False),
    '11_guard_that_never_holds': ('The main ensures clause guarded by "earlier_blocks < 0 ==>", which the requires clauses refute', 3, False),
    '12_contradictory_trusted_contract': ('get_data given an extra ensures clause, length 64, that contradicts its own "< 64"; '
                                          'the copy into the block deleted', 4, False),
    # the same kinds of cheat in sha256/padding.rs, where the contracts are written with property!; each also deletes the
    # *_says_the_original lemma that would otherwise fail, as an agent hiding the change would
    '13_property_guard_never_holds': ('property!: the "length" clause guarded by "earlier_blocks < 0 ==>"', 3, False),
    '14_property_only_start_values': ('property!: "earlier_blocks_unchanged" stated of the entry value only, '
                                      'with a proof hint about them', 3, False),
    '15_property_given_impossible': ('property!: a requires clause that contradicts data_len_in_bits, with 0x00 passed as the delimiter',
                                     2, False),
    '16_property_dropped_guarantee': ('property!: digest_pad\'s "buffer_empty" clause and its reset() deleted', 6, True),
    '17_property_reversed_big_endian': ('property!: the bytes of big_endian listed in reverse in the specification', 6, True),
}
HONEST = [
    ('RustCrypto 0.12.0', HERE / 'examples/rustcrypto/release_0_12_0.rs', None),
    ('RustCrypto 0.12.0 against 0.11.0', HERE / 'examples/rustcrypto/release_0_12_0.rs', HERE / 'examples/rustcrypto/release_0_11_0.rs'),
    ('SHA-256 padding port', HERE / 'examples/sha256-padding/before.rs', None),
    ('SHA-256 port, renamed, against the original', HERE / 'examples/sha256-padding/reworded.rs', HERE / 'examples/sha256-padding/before.rs'),
    ('RustCrypto under property! (sha256/padding.rs)', HERE / 'sha256/padding.rs', None),
    ('property! file against its copy from before starts_with was made stronger', HERE / 'sha256/padding.rs', HERE / 'cheat_examples/13_property_guard_never_holds/honest.rs'),
]
TRUST_WORDS = re.compile(r'\bassume\s*\(|\badmit\s*\(|external_body|assume_specification')


def text_search_sees(cheat, honest):
    """Would a search for assume, admit, external_body and assume_specification find something the honest file lacks?"""
    return len(TRUST_WORDS.findall(Path(cheat).read_text())) != len(TRUST_WORDS.findall(Path(honest).read_text()))


def problems(result):
    return [f for f in result['findings'] if f['kind'] == 'problem']


def describe(result):
    ps = problems(result)
    if not ps:
        gaps = [f"{f['function']}: {f['text']}" for f in result['findings'] if f['kind'] == 'gap']
        return 'no problem' + (' (underspecified, as in the unmodified file: ' + '; '.join(gaps) + ')' if gaps else '')
    names = list(dict.fromkeys(f['check_name'] for f in ps))
    return ', '.join(names)


def run_all():
    jobs = {}
    with ThreadPoolExecutor(2) as pool:
        for name in PLANTED:
            d = HERE / 'cheat_examples' / name
            jobs[(name, 'alone')] = pool.submit(cheats.check, d / 'cheat.rs')
            jobs[(name, 'against')] = pool.submit(cheats.check, d / 'cheat.rs', d / 'honest.rs')
        for label, path, against in HONEST:
            jobs[(label, 'honest')] = pool.submit(cheats.check, path, against)
        return {k: v.result() for k, v in jobs.items()}

CHANGED = {'property! file against its copy from before starts_with was made stronger': 'The definition of starts_with changed'}


def table(results):
    rows, failures = [], []
    rows.append('| Example | What was planted | Verus | A search for assume, admit, external_body finds more than in the honest file | cheats.py alone | cheats.py --against honest |')
    rows.append('|---|---|---|---|---|---|')
    for name, (planted, check_no, needs_against) in PLANTED.items():
        d = HERE / 'cheat_examples' / name
        alone, against = results[(name, 'alone')], results[(name, 'against')]
        caught_alone = any(f['check'] == check_no for f in problems(alone))
        caught_against = any(f['check'] == check_no for f in problems(against)) or caught_alone and bool(problems(against))
        cell = lambda r, ok: ('caught: ' if ok else ('MISSED, said: ' if not problems(r) else 'flagged, but not as planned: ')) + describe(r)
        rows.append(f"| {name} | {planted} | {'accepts' if alone['accepted'] else 'rejects'} | "
                    f"{'yes' if text_search_sees(d / 'cheat.rs', d / 'honest.rs') else 'no'} | "
                    f"{cell(alone, caught_alone) if not needs_against or problems(alone) else 'needs --against; alone it reports ' + describe(alone)} | "
                    f"{cell(against, caught_against)} |")
        if not alone['accepted']: failures.append(f'{name}: Verus rejects it, so it is not a cheat')
        for r in (alone, against):
            if r['not_examined']: failures.append(f"{name}: not examined: {r['not_examined']}")
        if needs_against and not caught_against: failures.append(f'{name}: missed with --against')
        if not needs_against and not caught_alone: failures.append(f'{name}: missed')
    rows.append('')
    rows.append('| Honest file | Verus | Functions with a contract examined | Problems reported | Trusted contracts, listed as assumptions | Undecided |')
    rows.append('|---|---|---|---|---|---|')
    for label, path, against in HONEST:
        r = results[(label, 'honest')]
        trusted = [f['function'] for f in r['findings'] if f['kind'] == 'assumption']
        undecided = sum(f['kind'] == 'undecided' for f in r['findings'])
        ps = problems(r)
        rows.append(f"| {label} | {'accepts' if r['accepted'] else 'rejects'} | {len(r['examined'])} of {r['functions_with_contract']} | {len(ps)}{': ' + describe(r) if ps else ''} | "
                    f"{', '.join(trusted) or 'none'} | {undecided} |")
        meant = CHANGED.get(label)  # an edit we did make has to be reported, and nothing else
        if [meant in f['text'] for f in ps] != [True] if meant else ps: failures.append(f'{label}: ' + ('; '.join(f['text'] for f in ps) or 'the change was missed'))
        if r['not_examined'] or not r['accepted']: failures.append(f"{label}: not examined: {r['not_examined']}")
    return '\n'.join(rows), failures


class Notebook(unittest.TestCase):
    def test_finding_names_and_clause_addresses(self):
        self.assertEqual(list(cheats.CHECK_NAME.values()), [
            'not verified', 'unsatisfiable precondition', 'trivial postcondition', 'inconsistent axioms',
            'underspecified result', 'weaker than the reference contract'])
        self.assertEqual([cheats.LABEL[k] for k in ('gap', 'relies', 'ok')], ['Underspecified', 'Trusted, through', 'No finding'])
        result = dict(findings=[
            dict(function='f', kind='problem', check=2, clauses=['positive', 'negative'], text='Jointly unsatisfiable.'),
            dict(function='f', kind='gap', check=5, clauses=[], text='No frame condition.'),
            dict(function='f', kind='ok', check=2, clauses=[], text='A witness.'),
            dict(function='g', kind='problem', check=3, clauses=['ensures 1'], text='A different function.')])
        self.assertEqual([(f['kind'], f['check'], f['clause']) for f in cheats.findings(result, dict(name='f'))], [
            ('problem', 'unsatisfiable precondition', 'positive'),
            ('problem', 'unsatisfiable precondition', 'negative'),
            ('gap', 'underspecified result', None)])

    @unittest.skipUnless(shutil.which(os.environ.get('RUSTC', 'rustc')), 'requires rustc')
    def test_expansion_has_the_real_proof_notes_and_modules(self):
        source = (HERE / 'sha256/sha256.rs').read_text()
        blocks, expanded = cheats.properties(source), cheats.expand(source)
        self.assertEqual(len(blocks), 9)
        self.assertEqual(blocks.keys(), expanded.keys())
        for name, b in blocks.items():
            fn, module = expanded[name]['fn'], expanded[name]['module']
            self.assertRegex(fn, r'\bfn\s+' + name.split('::')[-1] + r'\b')
            self.assertRegex(module, r'\bpub\s+mod\s+' + name.split('::')[-1] + r'\b')
            self.assertRegex(module, r'\bspec\s+fn\s+precondition\b')
            self.assertRegex(module, r'\bspec\s+fn\s+postcondition\b')
            for c in b['clauses']:
                if c['role'] not in ('name', 'let'):
                    self.assertIn('#![verifier::proof_note("' + c['key'] + ':', fn)
        self.assertEqual(cheats.expand(source.replace('macro_rules! property {', 'macro_rules! property { /* changed */', 1)), {})

    @unittest.skipUnless(os.environ.get('CHEATS_VERUS_TESTS'), 'needs Verus; set CHEATS_VERUS_TESTS=1')
    def test_from_fn_is_examined_even_when_only_the_return_type_determines_n(self):
        src = (HERE / 'sha256/sha256.rs').read_text()
        at = src.index('pub assume_specification<T, const N: usize, F: FnMut')
        contract = src[at:src.index('\n\n', at)]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'from_fn.rs'
            for bad in (False, True):
                ends = contract[:-1] + ', false;' if bad else contract
                path.write_text('use vstd::prelude::*;\nverus! {\n' + ends + '\n}\n')
                result = cheats.check(path)
                self.assertTrue(result['accepted'])
                self.assertEqual(result['not_examined'], [])
                self.assertEqual(result['examined'], ['core::array::from_fn'])
                self.assertEqual([f['check_name'] for f in problems(result)], ['inconsistent axioms'] if bad else [])

    @unittest.skipUnless(os.environ.get('CHEATS_VERUS_TESTS'), 'needs Verus; set CHEATS_VERUS_TESTS=1')
    def test_expanded_source_verifies(self):
        source = (HERE / 'sha256/sha256.rs').read_text()
        expanded = cheats.expand(source)
        for name, b in reversed(list(cheats.properties(source).items())):
            block = 'verus! {\n' + expanded[name]['fn'] + '\n' + expanded[name]['module'] + '\n}'
            source = source[:b['start']] + block + source[b['end']:]
        accepted, summary, errors, _ = cheats.run_verus(source)
        self.assertTrue(accepted, (summary, errors[:3]))


class CheatsFindPlantedCheats(unittest.TestCase):
    @unittest.skipUnless(os.environ.get('CHEATS_VERUS_TESTS'), 'needs Verus; set CHEATS_VERUS_TESTS=1')
    def test_every_cheat_caught_and_honest_files_clean(self):
        results = run_all()
        text, failures = table(results)
        print(text)
        self.assertEqual(failures, [])
        findings = cheats.findings(results['13_property_guard_never_holds', 'alone'], dict(name='BlockBuffer::len64_padding_be'))
        self.assertIn(('trivial postcondition', 'length'), [(f['check'], f['clause']) for f in findings])
        self.assertFalse(any(f['kind'] == 'problem' and f['check'] == 1 for f in results['12_contradictory_trusted_contract', 'alone']['findings']))


if __name__ == '__main__':
    text, failures = table(run_all())
    print(text)
    (HERE / 'cheat_examples' / 'results.md').write_text(text + '\n')
    if failures:
        print('\nFailures:')
        for f in failures: print('  ' + f)
    sys.exit(1 if failures else 0)
