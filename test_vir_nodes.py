"""Exercise the installed Verus's VIR, including source lost to macro expansion."""
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import verus_reader as reader


SAMPLE = """use vstd::prelude::*;
verus! {
struct S { a: u8 }
spec fn read_s(s: S) -> u8 { s.a }
spec fn f(x: int) -> int { x + 1 }
spec fn addtwice(x: int) -> int { f(f(x)) }
proof fn lemma(x: int)
    ensures f(x) > x,
{}
fn identity(x: u8) -> (r: u8)
    ensures r == x,
{ x }
fn read(x: u8) -> (r: u8)
    requires x < 200,
    ensures r == x,
{
    // Only the next identity(x) is a call.
    let y = identity(x);
    if x > 4 {
        let ghost saved = x as int;
        assert(saved == x);
        proof { lemma(saved); }
    } else {
        assert(x <= 4);
    }
    let mut i = 0u8;
    while i < x
        invariant i <= x,
        decreases x - i,
    {
        assert(i < x);
        i += 1;
    }
    let x = y;
    x
}
}
"""


def read(path):
    code, _, diagnostics, tree = reader.run(path, os.environ.get('VERUS', 'verus'), '--no-verify')
    if code or tree is None: raise AssertionError(diagnostics)
    return {r['name']: r for r in reader.records(tree, path.read_text(), path.name)}


@unittest.skipUnless(shutil.which(os.environ.get('VERUS', 'verus')), 'requires Verus')
class Source(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/'subject.rs'
            f.write_text(SAMPLE)
            cls.records = read(f)

    def test_nested_references_and_shadowing(self):
        r = self.records['addtwice']
        refs = [t for t in r['refs'] if t['object'] == 'f']
        self.assertEqual([t['start'] for t in refs], [SAMPLE.index('f(f'), SAMPLE.index('f(f')+2])
        self.assertEqual(r['ast']['args'][0]['object'], 'f')
        self.assertEqual(self.records['read_s']['ast']['name'], 'a')
        self.assertIn('field', {t['kind'] for t in self.records['read_s']['refs']})
        refs = self.records['read']['refs']
        self.assertEqual([t['start'] for t in refs if t['object'] == 'identity'], [SAMPLE.rindex('identity(x)')])
        self.assertEqual(refs[-1]['kind'], 'local')
        self.assertIsNone(refs[-1]['object'])

    def test_path_facts_do_not_cross_branches(self):
        scope = self.records['read']['scope']
        def at(marker):
            pos = SAMPLE.index(marker)
            return [(x['kind'], SAMPLE[x['start']:x['end']]) for x in scope if x['lo'] <= pos < x['hi']]
        self.assertIn(('assert','saved == x'), at('lemma(saved)'))
        self.assertIn(('if','x > 4'), at('lemma(saved)'))
        self.assertIn(('else','x > 4'), at('assert(x <= 4)'))
        self.assertNotIn(('local','saved'), at('assert(x <= 4)'))
        self.assertIn(('loop invariant','i <= x'), at('i += 1'))
        self.assertNotIn(('loop invariant','i <= x'), at('let x = y'))
        call = next(t for t in scope if t.get('object') == 'identity')
        self.assertEqual((call['result'], call['args']), ('y', ['x']))

    def test_ghost_spans_include_the_actual_statement(self):
        ghost = {(kind, SAMPLE[a:b]) for a,b,kind in self.records['read']['ghost']}
        for expected in (('ghost let','let ghost saved = x as int;'), ('assert','assert(saved == x);'),
                         ('lemma call','lemma(saved);'), ('proof block','proof { lemma(saved); }'),
                         ('invariant','invariant i <= x,'), ('decreases','decreases x - i,')):
            self.assertIn(expected, ghost)


@unittest.skipUnless(shutil.which(os.environ.get('VERUS', 'verus')), 'requires Verus')
class Notebook(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).parent / 'sha256' / 'sha256.rs'
        cls.records, cls.source = read(path), path.read_text()

    def test_clause_and_spec_coverage(self):
        def inspect(node, lo, hi):
            if isinstance(node, list):
                for part in node: inspect(part, lo, hi)
            if isinstance(node, dict):
                if 'op' in node:
                    self.assertTrue(lo <= node['start'] < node['end'] <= hi, str(node)[:120])
                    self.assertNotIn(node['type'], (None, '', '?'))
                    lo, hi = node['start'], node['end']
                for part in node.values(): inspect(part, lo, hi)
        for name, r in self.records.items():
            with self.subTest(name=name):
                for c in r['clauses']: inspect(c['ast'], c['start'], c['end'])
                if r['mode'] == 'spec' and r['item'] == 'fn' and '{' in reader.code_only(r['text']):
                    inspect(r['ast'], r['start'], r['end'])
                for t in r['refs']:
                    if t['object']:
                        self.assertIn(t['object'], self.records)
                        self.assertEqual(self.source[t['start']:t['end']], t['object'].split('::')[-1])

    def test_property_names_triggers_and_calls(self):
        r = self.records['BlockBuffer::digest_pad']
        c = {c['key']:c for c in r['clauses']}
        expr = c['whole_blocks']['ast']
        self.assertEqual((expr['op'], expr['body']['op']), ('forall','==>'))
        self.assertEqual(expr['body']['args'][0]['ops'], ['<=','<'])
        self.assertTrue(expr['triggers'])
        self.assertEqual(c['tail']['ast']['object'], 'BlockBuffer::data')
        self.assertIn('BlockBuffer::data', c['tail']['uses'])
        self.assertEqual(next(t['result'] for t in r['scope'] if t.get('object') == 'BlockBuffer::get_pos'), 'pos')
        self.assertEqual(next(t['type'] for t in r['scope'] if t.get('name') == 'tail'), 'Seq<u8>')
        self.assertIn('joined', [t['object'] for t in self.records['joined_two']['refs']
                                 if self.source[t['start']-1:t['end']+1] == '(joined,'])
        self.assertIn('K', [t['object'] for t in self.records['compress_u32']['refs']
                            if self.source[t['start']-5:t['end']+1] == 'hide(K)'])


if __name__ == '__main__':
    unittest.main()
