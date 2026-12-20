"""Run with python3 -m unittest test_annotations. The real solver checks are in sha256/build.py --check."""
import re
import unittest
from pathlib import Path
from unittest.mock import patch

from sha256 import build
from verus_reader import properties


HERE = Path(__file__).resolve().parent / 'sha256'
SOURCE = (HERE / 'sha256.rs').read_text()


class Annotations(unittest.TestCase):
    def test_notebook_and_standalone_padding_have_the_same_labels(self):
        build.check_annotations(SOURCE)
        notebook = properties(SOURCE)
        padding = properties((HERE / 'padding.rs').read_text())
        self.assertEqual(len(notebook), 9)
        for name, prop in padding.items():
            labels = lambda p: [(c['key'], c['words']) for c in p['clauses']]
            self.assertEqual(labels(prop), labels(notebook[name]))
        keys = {c['key'] for c in notebook['BlockBuffer::len64_padding_be']['clauses']}
        self.assertTrue({'tail', 'tail_len', 'tail_is_prefix', 'zero_bytes_under_64'} <= keys)
        self.assertFalse({'message', 'message_len', 'message_is_prefix', 'fewest_zeros'} & keys)
        self.assertIn('fn fewest_zeros(', SOURCE)
        self.assertIn((HERE / 'padding_bits.rs').read_text().strip(), SOURCE)

    def test_lint_rejects_stale_words_missing_docs_bad_bindings_and_duplicate_keys(self):
        for old, new, issue in (
            ('"one_bit: the byte', '"one_bit: absorbed byte', 'absorbed'),
            ('/// Parsing after', '/// The same statement. Parsing after', 'same statement'),
            ('/// Parsing after', '/// original contract. Parsing after', 'original contract'),
            ('/// Parsing after', '/// opaque to Verus. Parsing after', 'opaque to Verus'),
            ('/// `assume_specification`', '/// Trusted', 'begin the doc'),
            ('/// `spec fn` in the trusted', '/// In the trusted', 'begin the doc'),
            ('/// Base case of `rounds`: `rounds(v, M, 0) == v`.\n', '', 'missing doc'),
            ('/// Returns the number of bytes in a SHA-256 message block.\n', '', 'missing doc'),
            ('[let tail =', '[let wrong =', 'label tail binds wrong'),
            ('"tail_len: the length', '"tail: the length', 'duplicate key tail'),
        ):
            with self.subTest(old=old, new=new):
                self.assertIn(old, SOURCE)
                with self.assertRaisesRegex(ValueError, issue):
                    build.check_annotations(SOURCE.replace(old, new, 1))

    def test_explicit_trust_boundary(self):
        self.assertEqual(SOURCE.count('#[verus::trusted]'), 11)
        self.assertCountEqual(re.findall(r'#\[verus::trusted\(spec\)\]\s+pub open spec fn (\w+)', SOURCE),
                              ['word', 'bytes_of', 'big_endian'])
        self.assertNotIn('#[verus::trusted]\n#[verifier::external_body]\npub struct BlockBuffer', SOURCE)
        with patch.object(build.padding, 'verus', return_value=(0, [], [], 60, [])) as check:
            build.verus(SOURCE, 'sha256.rs')
            check.assert_called_once_with(SOURCE, 'sha256.rs', '--no-cheating')

    def test_trigger_and_prover_attributes(self):
        self.assertEqual(SOURCE.count('0 <= i < blocks.len() ==> #[trigger] blocks[i].len() == 64'), 3)
        self.assertNotIn('Checked in a fresh solver', SOURCE)
        self.assertIn('#[verifier::spinoff_prover]', SOURCE)
        self.assertIn('#[verifier::memoize]\npub open spec fn W(', SOURCE)

    def test_definition_edits_still_target_one_expression(self):
        abc = (HERE / 'abc.rs').read_text()
        for name, (old, new) in build.mutants.SPEC_EDITS.items():
            with self.subTest(name=name):
                self.assertEqual(abc.count(old), 1)
                self.assertNotEqual(build.swap(abc, old, new), abc)


if __name__ == '__main__':
    unittest.main()
