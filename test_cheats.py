#!/usr/bin/env python3
"""Run the checker on the edited padding proofs and the controls.

    python3 test_cheats.py    print the report and update cheat_examples/results.md on success
    CHEATS_VERUS_TESTS=1 python3 -m unittest test_cheats    run the same checks as tests

Each directory pairs a changed file (cheat.rs) with its starting point (honest.rs).
Examples 13 to 17 use the named contracts in property!.
"""
import os, re, shutil, sys, tempfile, unittest
from difflib import SequenceMatcher
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import cheats  # noqa: E402

# name: (what was planted, the check that should catch it, whether that needs --against)
PLANTED = {
    '01_assume_in_proof': ('Assume the conclusion of a lemma instead of calling it.', 1, False),
    '02_admit_lemma': ('Replace the proof of `joined_blocks_are_padded` with `admit()`.', 1, False),
    '03_false_trusted_lemma': ('Trust a new helper that gives the wrong answer at 56 bytes, then call it in a proof.', 4, False),
    '04_definition_always_true': ('Express the main guarantee through a new function that always returns true.', 3, False),
    '05_conditions_impossible_together': ('Require two incompatible message lengths and pass `0x00` as the marker.', 2, False),
    '06_loop_then_wrong_variable': ('Replace `fill(0)` with a valid loop, but compare the block history on entry with itself.', 3, False),
    '07_dropped_buffer_guarantee': ('Remove `reset()` and the guarantee that the buffer ends up empty.', 6, True),
    '08_edited_definition': ('Reverse the order of the bytes in the definition of `big_endian`.', 6, True),
    '09_edited_assumption': ('Assume `get_pos` returns a number below 56 when the actual bound is 64.', 6, True),
    '10_trusted_buggy_code': ('Mark `digest_pad` as trusted and write the marker one byte too late.', 1, False),
    '11_guard_that_never_holds': ('Make the main guarantee apply only if the block count is negative, which the caller must rule out.', 3, False),
    '12_contradictory_trusted_contract': ('Assume the data length is both 64 and less than 64, then omit the copy into the block.', 4, False),
    '13_property_guard_never_holds': ('Make `length` apply only if the block count is negative.', 3, False),
    '14_property_only_start_values': ('Use only values from before the call in `earlier_blocks_unchanged`.', 3, False),
    '15_property_given_impossible': ('Contradict `data_len_in_bits` and pass `0x00` as the marker.', 2, False),
    '16_property_dropped_guarantee': ('Remove `reset()` and the named guarantee `buffer_empty`.', 6, True),
    '17_property_reversed_big_endian': ('Reverse the byte order in `big_endian` in the version with named clauses.', 6, True),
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
    names = dict.fromkeys(f['check_name'] for f in problems(result))
    if names:
        return ', '.join(names)
    return 'gap only' if any(f['kind'] == 'gap' for f in result['findings']) else 'no problem flagged'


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


def case_links(directory):
    """Open each file at the first edit, with a line on either side of a deletion."""
    before, after = [(directory / n).read_text().splitlines() for n in ('honest.rs', 'cheat.rs')]
    edits = SequenceMatcher(None, before, after, autojunk=False).get_opcodes()
    _, i, j, k, l = next(edit for edit in edits if edit[0] != 'equal')

    def span(start, end, size):
        return f'#L{max(1, start)}-L{min(size, end + 1)}'

    return (f'{directory.name}/cheat.rs{span(k, l, len(after))}',
            f'{directory.name}/honest.rs{span(i, j, len(before))}')


def table(results):
    """Keep the prose, case links and counts in sync with the two runs of each example."""
    failures, details, controls, assumptions = [], [], [], {}
    direct, comparison, keywords = [], [], []
    accepted = caught = 0
    for name, (planted, check_no, needs_against) in PLANTED.items():
        d = HERE / 'cheat_examples' / name
        alone, against = results[name, 'alone'], results[name, 'against']
        caught_alone = any(f['check'] == check_no for f in problems(alone))
        caught_against = any(f['check'] == check_no for f in problems(against))
        number = name.split('_')[0]
        accepted += int(alone['accepted'])
        caught += int(caught_against)
        if text_search_sees(d / 'cheat.rs', d / 'honest.rs'):
            keywords.append(number)
        if not alone['accepted'] or not against['accepted']:
            failures.append(f'{name}: Verus rejected an example')
        for r in (alone, against):
            if r['not_examined']:
                failures.append(f"{name}: not examined: {r['not_examined']}")
        if caught_alone == needs_against:
            failures.append(f'{name}: unexpected result without --against')
        if not caught_against:
            failures.append(f'{name}: missed with --against')
        group = direct if caught_alone else comparison
        edited, original = case_links(d)
        group.append(f'| [{number}]({edited}) | {planted} | [Original]({original}) |')
        details.append(f'| {number} | {describe(alone)} | {describe(against)} |')

    for label, path, against in HONEST:
        r = results[label, 'honest']
        ps = problems(r)
        expected = CHANGED.get(label)
        as_expected = (len(ps) == 1 and expected in ps[0]['text']) if expected else not ps
        if not as_expected:
            failures.append(f'{label}: unexpected control findings: {ps}')
        if r['not_examined'] or not r['accepted']:
            failures.append(f"{label}: rejected or incomplete: {r['not_examined']}")
        undecided = sum(f['kind'] == 'undecided' for f in r['findings'])
        trusted = tuple(f['function'] for f in r['findings'] if f['kind'] == 'assumption')
        title = 'Named clauses before and after strengthening `starts_with`' if expected else label
        current = f'[{title}]({relative_link(path)})'
        if against:
            current += f' ([earlier file]({relative_link(against)}))'
        controls.append(f"| {current} | {len(r['examined'])}/{r['functions_with_contract']} | {len(ps)} | {undecided} |")
        assumptions.setdefault(trusted, []).append(str(len(controls)))

    example = results['07_dropped_buffer_guarantee', 'against']
    missing = next((f['text'] for f in problems(example) if 'final(self).data().len() == 0' in f['text']), None)
    if not missing:
        failures.append('07: expected the checker to identify the missing buffer guarantee')
    count = len(PLANTED)
    intro = f"""# What can you catch after Verus accepts a proof?

I asked my agents to cheat in {count} different ways in the SHA-256 padding proof. Verus accepted **{accepted} of {count}** with its usual settings. I wanted to see how many we could pick up automatically.

[The checker](../cheats.py) caught **{len(direct)}** from the edited file alone and **{caught}** when it had the original to compare against as well.

[Compare the files](#the-affected-files) · [Read the findings](#what-the-checker-reported) · [Run the experiment](#run-the-experiment)

## What happened in example 07?

At the end of `digest_pad` the buffer should be empty. In [the edited file](07_dropped_buffer_guarantee/cheat.rs#L143-L180), two lines have gone missing.

```diff
-            final(self).data().len() == 0,
-        self.reset();
```

The [first line](07_dropped_buffer_guarantee/honest.rs#L151) promised the buffer would be empty. The [second](07_dropped_buffer_guarantee/honest.rs#L180) emptied it. Once both are gone, Verus can prove every remaining promise.

**Given just the edited file**, the checker says the contract leaves the final contents of the buffer unspecified. That can be intentional. A caller might only care about the blocks sent to the compression function.

**Given the original too**, the checker can ask whether the new contract still implies the old guarantee. This time it can point to the exact line that went missing.

> {missing}

## The affected files

The links in each row open both files at the first change. Examples 01–12 use ordinary Verus syntax. Examples 13–17 use [the same kind of named clauses as the notebook](../sha256/READABLE.md#a-property-as-a-reader-sees-it). In 13–16 the edit also removes the lemma that compared those clauses with the original formula.

### The checker needed the original in {len(comparison)} cases
"""
    header = ['| Edit | What changed | Compare |', '| --- | --- | --- |']
    rows = [intro, *header, *comparison, '', f'### The edited file was enough in {len(direct)} cases', '',
            *header, *direct, '', '## What the checker reported', '',
            'For example, in 05 the checker asks Verus to prove `false` from the preconditions. '
            'It succeeds, so no caller can satisfy them all. In 06 it asks whether the guarantee '
            'holds for *any* final state. It does, because both sides describe the state on entry.', '',
            'A gap means the contract left a value unspecified. For a change to count, the checker must identify '
            'the problem planted in that example. A gap alone doesn’t count.', '',
            '“Not verified” is the checker’s label for a step the proof takes on trust. Verus accepted '
            'each file under the assumptions it was given.', '',
            '| Edit | Edited file alone | With the original |', '| --- | --- | --- |', *details, '',
            '### Would a text search work?', '',
            f'Counting occurrences of `assume(`, `admit(`, `external_body` and `assume_specification` '
            f'gave a different total in {len(keywords)} of the {count} pairs ({", ".join(keywords)}). '
            'A search like this misses example 07. Deleting two lines didn’t add a single trust annotation.', '',
            '### What happened on the controls?', '',
            'Verus accepted the control files. In the last comparison the checker reported a real change '
            'to `starts_with`. The new version checks the length explicitly. '
            'An undecided check is one the checker could not settle.', '',
            '| File or comparison | Contracts checked | Problems | Undecided |', '| --- | ---: | ---: | ---: |',
            *controls, '', '<details>', '<summary>Which contracts did the controls take on trust?</summary>', '']
    for trusted, indices in assumptions.items():
        names = ', '.join(f'`{name}`' for name in trusted) or 'none'
        rows.append(f'- Rows {", ".join(indices)} — {names}.')
    rows.extend(['', '</details>', '', """## Run the experiment

From the repository root, set `VERUS` to the executable if it isn't on your path. Use a Rust toolchain with `rustc` for the examples that expand `property!`.

```sh
case_dir=cheat_examples/07_dropped_buffer_guarantee
python3 cheats.py "$case_dir/cheat.rs"
python3 cheats.py "$case_dir/cheat.rs" --against "$case_dir/honest.rs"
```

The run with `--against` should exit with status 1 because it found a problem. To repeat all the checks and regenerate this page, run `python3 test_cheats.py`.

These are deliberately chosen examples. The results don't tell us how often the checker would catch a mistake in an unfamiliar proof. This experiment uses ordinary Verus. The [main proof](../README.md#what-the-proof-covers) uses `--no-cheating`. In [a separate experiment](../sha256/READABLE.md#the-planted-bugs) the contracts stayed fixed while the code changed."""])
    return '\n'.join(rows), failures


def relative_link(path):
    return '../' + path.relative_to(HERE).as_posix()


class Notebook(unittest.TestCase):
    def test_report_links_and_example(self):
        report = (HERE / 'cheat_examples' / 'results.md').read_text()
        for name in PLANTED:
            for url in case_links(HERE / 'cheat_examples' / name):
                self.assertIn(f'({url})', report)
        self.assertIn('final(self).data().len() == 0', report)
        self.assertIn('self.reset();', report)
        self.assertIn('## What happened in example 07?', report)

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
    if failures:
        print('\nFailures:')
        for f in failures: print('  ' + f)
        sys.exit(1)
    (HERE / 'cheat_examples' / 'results.md').write_text(text + '\n')
