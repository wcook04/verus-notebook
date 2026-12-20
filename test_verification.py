"""Verus evidence and its association with versions, objects and named clauses."""
import json
import os
import unittest

import verification
from store import Store


SOURCE = """use vstd::prelude::*;
verus! {
pub proof fn bits(x:u8) {
    assert(x & 0 == 0) by(bit_vector);
    assert(x | 0 == x) by(bit_vector);
}
pub fn plus(x: u8) -> (result: u8)
    requires
        #![verifier::proof_note("small: x is below 255")] x < 255,
    ensures
        #![verifier::proof_note("successor: result equals x + 1")] result == x + 1,
        #![verifier::proof_note("growth: result is larger than x")] result > x,
{
    x + 1
}
}
"""


class Runs(unittest.TestCase):
    def start(self, source=SOURCE):
        self.store = Store(':memory:', os.environ.get('VERUS', 'verus'))
        self.addCleanup(self.store.db.close)
        self.store.start(source, dict(order=[], passages=[]))
        self.ids = {o['name']: i for i, o in self.store.objects().items()}

    def document(self, version=1):
        objects = self.store.objects(version)
        run = verification.enrich(self.store, version, objects)
        return run, {o['name']: o for o in objects.values()}

    def test_full_partial_and_history(self):
        self.start()
        s = self.store
        s.check(1, always=True)
        run, objects = self.document()
        self.assertIn('Version:', run['verus'])
        self.assertEqual(run['summary'], 'verification results:: 4 verified, 0 errors')
        self.assertTrue(run['no_cheating']['ok'])
        self.assertIn('--no-cheating', run['args'])
        self.assertEqual(run['unassigned'], 0)
        self.assertEqual(objects['bits']['counted'], 3)
        self.assertEqual(objects['plus']['counted'], 1)
        self.assertGreater(objects['plus']['cost']['rlimit'], 0)
        self.assertEqual({c['key']: c['verus'] for c in objects['plus']['clauses']},
                         dict(successor='verified', growth='verified', small=None))

        piece = next(p for p in s.pieces(1) if p['object'] == self.ids['plus'])
        n = s.edit(piece['object'], 'statement', piece['statement'].replace('result > x,', 'result < x,'), 'test')
        s.resolve(n)
        stale, objects = self.document(n)
        self.assertFalse(stale['current'])
        self.assertIsNone(verification.latest(s, n))
        self.assertIsNone(objects['plus']['cost'])
        self.assertTrue(all(c['verus'] is None for c in objects['plus']['clauses']))
        s.check(n)
        _, objects = self.document(n)
        latest, = s.rows('SELECT * FROM run WHERE version=?', n)
        self.assertTrue(latest['partial'])
        self.assertNotIn('--no-cheating', json.loads(latest['args']))
        self.assertEqual([r['object'] for r in s.rows('SELECT object FROM run_item WHERE run=?', latest['id'])],
                         [piece['object']])
        self.assertEqual({c['key']: c['verus'] for c in objects['plus']['clauses']},
                         dict(successor='verified', growth='failed', small=None))
        s.check(n, always=True)
        full, objects = self.document(n)
        self.assertEqual(full['summary'], 'verification results:: 3 verified, 1 errors')
        self.assertFalse(full['no_cheating']['ok'])
        self.assertIn('error: postcondition not satisfied', full['no_cheating']['error'])
        self.assertEqual(sum(o['counted'] for o in objects.values()), full['verified'])
        self.assertTrue(self.document(1)[0]['no_cheating']['ok'])

    def test_same_precondition_at_a_call_is_not_a_postcondition_of_the_caller(self):
        self.start(SOURCE.removesuffix('}\n') + """
pub fn call(x:u8)
    requires #![verifier::proof_note("small: x is below 255")] x < 255,
{
    let _ = plus(x);
}
}
""")
        self.store.check(1, always=True)
        run, objects = self.document()
        self.assertTrue(run['no_cheating']['ok'])
        self.assertEqual(objects['call']['obligations'], [dict(label='small: x is below 255', verus='verified')])
        self.assertIsNone(objects['call']['clauses'][0]['verus'])

    def test_strict_trial_does_not_overwrite_a_version(self):
        self.start()
        s = self.store
        trial = SOURCE.replace('assert(x & 0 == 0) by(bit_vector);', 'assume(x == 0);')
        verdict = verification.strict(s, trial)
        self.assertFalse(verdict['ok'])
        self.assertIn('assume', verdict['error'])
        self.assertFalse(s.rows('SELECT * FROM run'))
        self.start(trial)
        self.store.check(1, always=True)
        run, _ = self.document()
        self.assertEqual(run['errors'], 0)
        self.assertNotIn('--no-cheating', run['args'])
        self.assertFalse(run['no_cheating']['ok'])
        self.assertIsNone(run['no_cheating']['summary'])
        self.assertIn('assume', run['no_cheating']['error'])

    def test_truncated_errors_do_not_turn_remaining_false_clauses_green(self):
        clauses = ''.join(f'#![verifier::proof_note("strict{i}: larger")] r > x + {i},\n' for i in range(7))
        self.start('use vstd::prelude::*;\nverus! {\npub fn f(x:u8) -> (r:u8) ensures\n' + clauses + '{ x }\n}\n')
        self.store.check(1, always=True)
        run, objects = self.document()
        self.assertTrue(any('--multiple-errors' in note['text'] for note in run['notes']))
        states = [c['verus'] for c in objects['f']['clauses']]
        self.assertEqual(states.count('failed'), 4)
        self.assertEqual(states.count(None), 3)

    def test_notes_on_indented_methods_are_character_offsets(self):
        source = """use vstd::prelude::*;
verus! {
pub struct A {}
impl A {
    /// Words with ℓ and ≡.
    pub proof fn lemma(x:int) {
        assert(x == x);
    }
}
}
"""
        self.start(source)
        msg = dict(level='note', message='a note', spans=[dict(
            file_name='/tmp/subject.rs', is_primary=True, line_start=7, line_end=7, column_start=9, column_end=15)])
        notes = list(verification._notes(self.store, 1, source, json.dumps(msg)))
        note, = notes
        self.assertEqual(note['object'], self.ids['A::lemma'])
        piece = next(p for p in self.store.pieces(1) if p['object'] == note['object'])
        self.assertEqual((piece['statement'] + piece['body'])[note['start']:note['end']], 'assert')
        msg.update(spans=[])
        global_note, = verification._notes(self.store, 1, source, json.dumps(msg))
        self.assertIsNone(global_note['object'])
