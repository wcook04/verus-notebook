"""Reader regressions. VERUS selects the same wrapper as test_store."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import verus_reader as reader

VERUS = os.environ.get('VERUS', 'verus')
HERE = Path(__file__).resolve().parent

COMPACT = """use vstd::prelude::*;
verus! {
pub(crate) type Word = [u8; 4];
pub struct Boxed { pub x: int }
pub enum One { Only }
impl Boxed { pub const WIDTH: usize = 4; pub const HEIGHT: usize = 5; }
impl Boxed {
    pub open spec fn next(&self, k:int) -> int { let offset = k + 1; self.x + offset }
}
pub trait Tick { spec fn index(&self) -> int; fn advance(&mut self) ensures final(self).index() == old(self).index() + 1; }
pub open spec fn sample(k:int) -> int { let b = Boxed { x:k }; b.next(k) }
#[verifier::external_body]
fn empty() -> Word { [0;4] }
proof fn bound(x:int)
    requires x >= 1, x < 12,
    ensures sample(x) > 0,
{}
}
"""


def read(path):
    code, _, err, tree = reader.run(path, VERUS, '--no-verify')
    if code: raise AssertionError(err)
    return reader.records(tree, path.read_text(), path.name)


class Vir(unittest.TestCase):
    def test_rust_escapes(self):
        self.assertEqual(reader.rust_string(r'"\u{2113} and \\u{2113} and \u{1f600}"'), 'ℓ and \\u{2113} and 😀')

    def test_long_file_name_cannot_turn_a_borrow_into_an_assumption(self):
        location = '"' + 'f' * 250 + '.rs:1:1: 1:9 (#0)"'
        vir = f'(@@ {location} (> AssertAssume :is_assume true :expr (@@ {location} (> UnaryOpr (UnaryOpr HasResolved T) x) Bool)) Unit)'
        self.assertFalse(reader.gives_up(reader.parse(vir)[0], ['action(x)']))
        self.assertTrue(reader.gives_up(reader.parse(vir)[0], ['assume(x)']))


@unittest.skipUnless(shutil.which(VERUS), 'requires Verus')
class Reader(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = HERE / 'sha256/sha256.rs'
        cls.source = path.read_text()
        cls.records = read(path)
        cls.by_name = {r['name']: r for r in cls.records}

    def test_whole_members_and_semantic_metadata(self):
        self.assertEqual(len(self.records), len(self.by_name))
        end = 0
        for r in self.records:
            self.assertLessEqual(end, r['start'], r['name'])
            end = r['body'][1] if r['body'] else r['end']
            self.assertIn(self.source[r.get('container_end', end)-1], ';}', r['name'])
            for c in r['clauses']:
                a, b = c['expr']
                self.assertTrue(r['start'] <= a < b <= end, (r['name'], c['key']))
                self.assertEqual(c['role'], {'given':'requires', 'then':'ensures', 'name':'let'}[c['role_was']])
        items = self.by_name
        self.assertEqual(items['State256']['item'], 'type')
        self.assertEqual(items['Compress']['item'], 'trait')
        self.assertIn('State256', items['H256_256']['uses'])
        self.assertEqual(items['K32']['item'], 'static')
        self.assertEqual(items['K32']['visibility'], 'pub(crate)')
        self.assertEqual(items['Compressor::call']['owner'], dict(path='Compressor', header='impl Compress for Compressor', trait='Compress'))
        self.assertEqual(items['BlockBuffer::get_pos']['indent'], 4)
        self.assertIn('{ self.position }', items['BlockBuffer::get_pos']['text'])
        self.assertIn('type_invariant', items['Compressor::state_follows_the_blocks']['attrs'])
        self.assertIn('spinoff_prover', items['Sha256VarCore::finalize']['attrs'])

    def test_marks_are_distinct_from_trust_reasons(self):
        marked = {r['name'] for r in self.records if 'trusted' in r['attrs']}
        reasons = {r['name'] for r in self.records if r['trusted']}
        self.assertEqual(len(marked), 14)
        self.assertEqual(reasons - marked, {'BlockBuffer'})
        self.assertEqual(set(self.by_name['Sha256VarCore::finalize']['assumes']), reasons)
        self.assertEqual(self.by_name['word']['trusted'], 'trusted closure')
        self.assertEqual(self.by_name['ExTryFromSliceError']['trusted'], 'external_body type')
        self.assertEqual(self.by_name['BlockBuffer::data']['trusted'], 'uninterp spec fn')
        self.assertEqual(sum(r['status'] == 'assumed' for r in self.records), 9)
        self.assertFalse(any(r['status'] == 'gap' for r in self.records))

    def test_clause_expressions_and_uses(self):
        clauses = {c['key']: c for c in self.by_name['BlockBuffer::digest_pad']['clauses']}
        self.assertEqual(self.source[slice(*clauses['tail']['expr'])], 'self.data()')
        self.assertIn('BlockBuffer::data', clauses['tail']['uses'])
        self.assertIn('starts_with', clauses['tail_is_prefix']['uses'])
        self.assertNotIn('starts_with', clauses['whole_blocks']['uses'])
        self.assertEqual([c['key'] for c in self.by_name['BlockBuffer::get_pos']['clauses']], ['ensures 1', 'ensures 2'])

    def test_inline_associated_constants_and_renaming(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / 'subject.rs'
            path.write_text(COMPACT)
            before = read(path)
            path.write_text(COMPACT.replace('Word','Other').replace('Boxed','Data').replace('offset','addition').replace('sample','sample2'))
            after = read(path)
        self.assertEqual([r['id'] for r in before], [r['id'] for r in after])
        items = {r['name']: r for r in before}
        self.assertEqual(items['Boxed::WIDTH']['text'], 'pub const WIDTH: usize = 4;')
        self.assertEqual(items['Boxed::HEIGHT']['owner'], dict(path='Boxed',header='impl Boxed',trait=None))
        self.assertEqual(items['One']['item'], 'enum')
        self.assertEqual([c['key'] for c in items['bound']['clauses']], ['requires 1','requires 2','ensures 1'])


if __name__ == '__main__':
    unittest.main()
