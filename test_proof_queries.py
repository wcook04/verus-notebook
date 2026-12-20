"""Run with VERUS=/path/to/verus python3 -m unittest test_proof_queries."""
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from store import Store, Refused

VERUS = os.environ.get('VERUS', 'verus')
SOURCE = """use vstd::prelude::*;
verus! {
spec fn double(x:int) -> int { x * 2 }

fn inc(x: u8) -> (answer: u8)
    requires x < 250,
    ensures answer == x + 1, answer > 0,
{
    x + 1
}

fn caller(n:u8)
    requires n < 250,
{
    let k = inc(n);
    assert(k > 0);
    if k < 30 {
        assert(n < 30);
    }
}
}
"""


class QueryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name) / 'store.db'
        self.s = Store(self.db, VERUS)
        self.addCleanup(self.s.db.close)
        self.s.start(SOURCE, dict(passages=[], order=[]))
        self.i = next(i for i, o in self.s.objects().items() if o['name'] == 'caller')
        self.body = next(p['body'] for p in self.s.pieces(1) if p['object'] == self.i)
        self.at = self.body.index(';') + 1

    def test_context_stops_at_cursor_and_expires_branch_facts(self):
        scope = self.s.context(self.i, self.at)
        self.assertEqual(scope['after'], 'let k = inc(n);')
        self.assertEqual({(b['name'], b['kind']) for b in scope['bindings']}, {('n','param'), ('k','local')})
        facts = {(f['from'], f['text']) for f in scope['facts']}
        self.assertIn(('requires','n < 250'), facts)
        self.assertIn(('ensures of inc','k == n + 1'), facts)
        self.assertIn(('ensures of inc','k > 0'), facts)
        self.assertNotIn(('assert','k > 0'), facts)
        inside = self.s.context(self.i, self.body.index('assert(n'))
        self.assertIn(('if','k < 30'), [(f['from'],f['text']) for f in inside['facts']])
        outside = self.s.context(self.i, len(self.body))
        self.assertEqual([f['text'] for f in outside['facts'] if f['from'] in ('if','assert')], ['k > 0'])

    def test_claim_history_survives_reopen_and_checks_the_prefix(self):
        result = self.s.holds(self.i, self.at, 'n < 3', person='reviewer')
        self.assertEqual(result['answer'], 'unproved')
        self.assertEqual(result['message'], 'assertion failed')
        self.assertGreater(result['seconds'], 0)
        self.assertEqual(self.s.export(), SOURCE)
        reopened = Store(self.db, VERUS)
        self.addCleanup(reopened.db.close)
        self.assertEqual(reopened.claimed_ids(), {self.i})
        self.assertFalse(reopened.claims(self.i)[0]['stale'])
        self.assertEqual(reopened.claims(self.i)[0]['by'], 'reviewer')
        n = reopened.edit(self.i, 'body', self.body.replace('let k', 'let  k'), 'reviewer')
        self.assertTrue(reopened.claims(self.i)[0]['stale'])
        self.assertTrue(reopened.resolve(n))
        self.assertTrue(reopened.claims(self.i)[0]['stale'])
        restored = reopened.go_to(1, 'reviewer')
        self.assertTrue(reopened.resolve(restored))
        self.assertFalse(reopened.claims(self.i)[0]['stale'])

    def test_evaluation_is_checked_against_the_definition(self):
        self.assertEqual(self.s.evaluate('double(4)')['value'], '8')
        self.assertEqual(self.s.evaluate('seq![1u8, 2u8]')['value'], 'seq![1, 2]')
        with self.assertRaises(Refused):
            self.s.evaluate('double(unknown_variable)')
        with self.assertRaises(Refused):
            self.s.evaluate('double(4)); admit(')
        self.assertEqual((self.s.latest, self.s.export()), (1, SOURCE))

    def test_strategy_and_invalid_expression(self):
        for by in ('compute', 'bit_vector', 'nonlinear_arith'):
            with self.subTest(by):
                result = self.s.holds(self.i, self.at, '3u8 == 3u8', by=by)
                self.assertEqual(result['answer'], 'true')
                self.assertEqual(result['strategy'], by)
        with self.assertRaises(Refused):
            self.s.holds(self.i, self.at, 'true', by='arbitrary_strategy')
        with self.assertRaises(Refused):
            self.s.holds(self.i, self.at, 'true); admit(')
        self.assertEqual(len(self.s.claims(self.i)), 3)

    def test_removal_cache_is_per_body_and_can_be_stopped(self):
        s = self.s
        s.check(1)
        self.assertFalse(s.scan_removable(1, stop=lambda: True))
        self.assertTrue(s.scan_removable(1))
        with patch.object(s, 'verify', side_effect=AssertionError('cached result lost')):
            self.assertFalse(s.scan_removable(1))
        out = {self.i: dict(body=self.body)}
        self.assertEqual(s.removable(1, out), 2)
        spans = out[self.i]['removable']
        self.assertEqual([self.body[a:b] for a,b in spans], ['assert(k > 0);','assert(n < 30);'])
        self.assertEqual(s.export(), SOURCE)
        n = s.edit(self.i, 'body', self.body.replace('let k', 'let  k'), 'reviewer')
        self.assertFalse(s.scan_removable(1))
        self.assertTrue(s.resolve(n))
        out[self.i]['body'] = self.body.replace('let k', 'let  k')
        self.assertEqual(s.removable(n, out), 0)


if __name__ == '__main__':
    unittest.main()
