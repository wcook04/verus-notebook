"""python3 -m unittest test_examples   (in sha256/run/)

The unmodified ../padding.rs must satisfy every clause on every input. Every planted bug and every false trusted
contract must be refuted with a small counterexample.
Examples can refute a clause; they never prove one, so "held" here only means no input we tried broke it.
"""
import json, re, subprocess, sys, time, unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import examples as X  # noqa: E402

HONEST = (HERE.parent / 'padding.rs').read_text()
FUNCTIONS = ['BlockBuffer::pad_with_zeros', 'BlockBuffer::digest_pad', 'BlockBuffer::len64_padding_be']


def swap(a, b, text=HONEST):
    assert text.count(a) == 1, (text.count(a), a)
    return text.replace(a, b)


def reverse_big_endian(text=HONEST):
    lines = re.search(r'seq!\[\n((?: {8}\(.*\n){8})', text)[1]
    return swap(lines, ''.join(reversed(lines.splitlines(True))), text)


def row(result, key):
    return next(c for c in result['clauses'] if c['key'] == key)


def failed(result):
    return {c['key'] for c in result['clauses'] if c['status'] == 'failed'}


def contract(report, name, text=None):
    entry = next(e for e in report['contracts'] if e['name'] == name)
    return entry['clauses'] if text is None else next(c for c in entry['clauses'] if c['text'] == text)


class Honest(unittest.TestCase):
    def test_every_clause_holds_on_every_input(self):
        for name in FUNCTIONS:
            r = X.tried(HONEST, name)
            self.assertGreaterEqual(r['tries'], 400)
            for c in r['clauses']:
                self.assertEqual(c['status'], 'held', (name, c))
                self.assertEqual(c['failed'], 0)
                self.assertEqual(c['held'], r['tries'], (name, c['key']))

    def test_every_trusted_contract_holds_against_the_published_code(self):
        report = X.assumptions(HONEST)
        names = [e['name'] for e in report['contracts']]
        self.assertEqual(names, ['u64::to_be_bytes', '<[T]>::fill', 'BlockBuffer::get_pos', 'BlockBuffer::get_data',
                                 'BlockBuffer::reset'])
        for e in report['contracts']:
            for c in e['clauses']:
                self.assertEqual(c['status'], 'held', (e['name'], c))
                self.assertGreater(c['held'], 0)

    def test_every_waiting_length_is_reached(self):
        info = X.header(HONEST, X.reading(HONEST)[0]['BlockBuffer::digest_pad'])
        waiting = {len(X.waiting(r['fed'])) for r in X.recipes(info, 400)}
        self.assertEqual(waiting, set(range(64)))
        blocks = {len(r['fed']) // 64 for r in X.recipes(info, 400)}
        self.assertTrue({0, 1, 2} <= blocks)

    def test_the_run_body_is_the_text_with_ghost_code_erased(self):
        rust, erased, _ = X.program(HONEST, 'BlockBuffer::digest_pad')
        self.assertIn('if self.size() - pos - 1 < suffix.len() {', rust)
        self.assertIn('fn get_pos(&self) -> usize { self.0.get_pos() }  // the published code', rust)
        self.assertNotIn('proof', rust.split('impl BlockBuffer {')[1])
        self.assertNotIn('ghost', rust)
        self.assertEqual(erased[:2], ['let ghost tail = old(self).data();', 'let ghost seen = old(compress).seen();'])


class Bugs(unittest.TestCase):
    def test_two_blocks_when_one_is_enough(self):
        r = X.tried(swap('pos - 1 < suffix.len()', 'pos - 1 <= suffix.len()'), 'digest_pad')
        self.assertEqual(failed(r), {'one_block'})
        ex = row(r, 'one_block')['example']
        self.assertEqual(ex['sentence'], 'Counterexample: `tail_len = 55`, `blocks.len() = 2`.')
        self.assertEqual(ex['inputs']['self.data() on entry'], '55 bytes, all 00')

    def test_second_block_not_cleared(self):
        r = X.tried(swap('            buf.fill(0);\n', ''), 'digest_pad')
        self.assertEqual(failed(r), {'zeros'})
        ex = row(r, 'zeros')['example']
        self.assertRegex(ex['sentence'], r'^Counterexample: `tail_len = 56`, `padded\[\d+\] = 0x01`\.$')
        self.assertRegex(ex['inputs']['self.data() on entry'], r'^56 bytes, all 00 except byte \d+ \(01\)$')

    def test_wrong_byte_after_the_message(self):
        r = X.tried(swap('self.digest_pad(0x80,', 'self.digest_pad(0x01,'), 'len64_padding_be')
        self.assertEqual(failed(r), {'one_bit'})
        ex = row(r, 'one_bit')['example']
        self.assertEqual(ex['sentence'], 'Counterexample: `tail_len = 0`, `padded[0] = 0x01`.')
        self.assertEqual(ex['values']['padded'], '64 bytes, all 00 except byte 0 (01)')

    def test_big_endian_reversed_in_the_spec(self):
        text = reverse_big_endian()
        r = X.tried(text, 'len64_padding_be')
        self.assertEqual(failed(r), {'length'})
        self.assertEqual(row(r, 'length')['example']['sentence'],
                         'Counterexample: `length_in_bits = 8`, `padded.skip(padded.len() - big_endian(length_in_bits).len()) = '
                         '00 00 00 00 00 00 00 08`, `big_endian(length_in_bits) = 08 00 00 00 00 00 00 00`.')
        # the same edit makes the trusted contract of u64::to_be_bytes false against Rust's own code
        c = contract(X.assumptions(text), 'u64::to_be_bytes', 'bytes@ == big_endian(x as int)')
        self.assertEqual(c['status'], 'failed')
        self.assertEqual(c['example']['inputs'], {'x': 1})

    def test_length_one_byte_early_panics(self):
        r = X.tried(swap('let n = self.size() - suffix.len();', 'let n = self.size() - suffix.len() - 1;'), 'digest_pad')
        self.assertEqual(row(r, 'returns')['status'], 'failed')
        self.assertIn('The call panics: copy_from_slice', row(r, 'returns')['example']['sentence'])
        for c in r['clauses']:
            if c['role'] == 'then' and c['key'] != 'returns': self.assertEqual(c['status'], 'not evaluated')


class Assumed(unittest.TestCase):
    def test_get_pos_assumed_below_56(self):
        text = swap('ensures position == self.data().len(), position < 64,', 'ensures position == self.data().len(), position < 56,')
        c = contract(X.assumptions(text), 'BlockBuffer::get_pos', 'position < 56')
        self.assertEqual(c['status'], 'failed')
        self.assertEqual(c['example']['sentence'], 'Counterexample: `self.data().len() = 56`, `position = 56`.')

    def test_reset_assumed_to_leave_one_byte(self):
        text = swap('ensures final(self).data().len() == 0,', 'ensures final(self).data().len() == 1,')
        c = contract(X.assumptions(text), 'BlockBuffer::reset', 'final(self).data().len() == 1')
        self.assertEqual(c['status'], 'failed')
        self.assertEqual(c['example']['sentence'], 'Counterexample: `old(self).data().len() = 0`, `final(self).data().len() = 0`.')

    def test_fill_assumed_to_skip_the_last_element(self):
        text = swap('forall|i: int| 0 <= i < old(slice)@.len() ==> cloned(value, #[trigger] final(slice)@[i]);',
                    'forall|i: int| 0 <= i < old(slice)@.len() - 1 ==> cloned(value, #[trigger] final(slice)@[i]),\n'
                    '        old(slice)@.len() > 0 ==> final(slice)@[old(slice)@.len() - 1] == old(slice)@[old(slice)@.len() - 1];')
        clauses = contract(X.assumptions(text), '<[T]>::fill')
        self.assertEqual([c['status'] for c in clauses], ['held', 'held', 'failed'])
        self.assertEqual(clauses[2]['example']['inputs'], {'slice': '01', 'value': 0})
        self.assertEqual(clauses[2]['example']['sentence'],
                         'Counterexample: `slice = 01`, `value = 0`, `final(slice)@[0] = 0x00`, `old(slice)@[0] = 0x01`.')


class NeverCountedAsPassing(unittest.TestCase):
    def test_a_clause_that_cannot_be_evaluated_says_why(self):
        r = X.tried(swap('=> [padded.len() % 64 == 0]', '=> [padded.len() % 64 == 0 && mystery(padded)]'), 'len64_padding_be')
        c = row(r, 'whole_blocks')
        self.assertEqual((c['status'], c['held']), ('not evaluated', 0))
        self.assertIn('mystery', c['reason'])
        self.assertEqual(row(r, 'one_bit')['status'], 'held')

    def test_a_body_that_does_not_compile_says_so(self):
        r = X.tried(swap('buf[pos] = delim;', 'buf[pos] = delim'), 'digest_pad')
        self.assertTrue(all(c['status'] == 'not evaluated' and 'does not compile' in c['reason'] for c in r['clauses']))

    def test_an_edited_definition_is_what_gets_tested(self):
        text = swap('512 * earlier_blocks + 8 * tail_bytes', '512 * earlier_blocks + 8 * tail_bytes + 1')
        # message_bits feeds only the original contract, which the property does not use: still holds
        self.assertEqual(failed(X.tried(text, 'len64_padding_be')), set())
        text = swap('whole.skip(whole.len() - end.len()) == end', 'whole.skip(whole.len() - end.len() - 1) == end')
        self.assertIn('suffix_is_suffix_of_padded', failed(X.tried(text, 'digest_pad')))


class Speed(unittest.TestCase):
    def test_one_answer_takes_under_three_seconds(self):
        text = swap('buf[pos] = delim;', 'buf[pos] = delim; // edited')  # a body not compiled before
        t = time.time()
        X.tried(text + '\n// %f\n' % t, 'digest_pad')
        self.assertLess(time.time() - t, 3)

    def test_command_line_json(self):
        path = HERE / 'target' / 'honest_padding.rs'
        path.write_text(HONEST)
        out = subprocess.run([sys.executable, str(HERE / 'examples.py'), 'tried', str(path), 'digest_pad', '--json'],
                             capture_output=True, text=True, check=True).stdout
        self.assertEqual({c['status'] for c in json.loads(out)['clauses']}, {'held'})
        out = subprocess.run([sys.executable, str(HERE / 'examples.py'), 'assumptions', str(path)], capture_output=True,
                             text=True, check=True).stdout
        self.assertIn('never prove', out)


@unittest.skipUnless((HERE.parent / 'sha256.rs').exists(), 'sha256.rs is not there')
class Joined(unittest.TestCase):
    def test_the_joined_file(self):
        text = (HERE.parent / 'sha256.rs').read_text()
        report = X.assumptions(text)
        statuses = {e['name']: {c['status'] for c in e['clauses']} for e in report['contracts']}
        for name in ('u32::from_be_bytes', 'core::array::from_fn', 'u64::to_be_bytes', '<[T]>::fill', 'BlockBuffer::get_pos'):
            self.assertEqual(statuses.get(name), {'held'}, name)
        self.assertEqual([k for k, v in statuses.items() if v != {'held'}], [])
        self.assertEqual(len(report['contracts']), 9)
        self.assertTrue(all(row['counterexamples'] == 0 for row in report['contracts']))
        properties = X.reading(text)[0]
        self.assertEqual(len(properties), 9)
        for name in properties:
            r = X.tried(text, name, tries=8)
            self.assertEqual({c['status'] for c in r['clauses']}, {'held'}, (name, r['clauses']))
            self.assertEqual((r['runs'], r['counterexamples']), (8, 0))

    def test_the_final_output_is_checked_against_the_definition(self):
        text = (HERE.parent / 'sha256.rs').read_text()
        edit = swap('self.state[i].to_be_bytes()', 'self.state[7 - i].to_be_bytes()', text)
        r = X.tried(edit, 'Sha256VarCore::finalize', tries=4)
        self.assertEqual((r['runs'], r['counterexamples']), (4, 4))
        self.assertEqual(failed(r), {'digest'})

    def test_count_inputs_and_exclude_precondition_failures(self):
        text = (HERE.parent / 'sha256.rs').read_text()
        edit = swap('=> [block_len == earlier.len()]', '=> [block_len > earlier.len()]', text)
        r = X.tried(edit, 'Sha256VarCore::finalize', tries=4)
        self.assertEqual((r['tries'], r['runs'], r['counterexamples']), (4, 0, 0))
        self.assertEqual(row(r, 'digest')['status'], 'not evaluated')
        self.assertEqual(row(r, 'returns')['status'], 'not evaluated')



class Definitions(unittest.TestCase):
    def test_the_definitions_give_the_same_digest_as_another_sha256(self):
        """digest(message), evaluated from the text of sha256.rs, against Python's hashlib. W and rounds call themselves,
        so their answers are kept; nothing else is changed."""
        import hashlib, random
        E, R = X.E, X.R
        text = (Path(__file__).resolve().parent.parent / 'sha256.rs').read_text()
        ev, rnd = E.Evaluator(text, R.code_only(text)), random.Random(4)
        for n in (0, 3, 55, 56, 63, 64, 119, 120, 200):
            message = b'abc' if n == 3 else rnd.randbytes(n)
            with self.subTest(length=n):
                self.assertEqual(bytes(ev.ev(E.parse('digest(m)'), dict(m=E.Seq.of(message, True)))), hashlib.sha256(message).digest())


if __name__ == '__main__':
    unittest.main()
