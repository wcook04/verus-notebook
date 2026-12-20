"""Finite checks must never acquire the authority of proofs or move to a different text."""
import json
import os
import unittest
from pathlib import Path
from unittest.mock import patch

import evidence
from store import Store

HERE = Path(__file__).resolve().parent
SOURCE = (HERE / 'sha256/sha256.rs').read_text()


class Evidence(unittest.TestCase):
    def test_vectors_evaluate_the_definition(self):
        rows = list(evidence.known_answers(SOURCE))
        self.assertEqual([len(r['message']) for r in rows], [0, 3, 56, 55, 56, 63, 64, 119, 120])
        self.assertTrue(all(r['ok'] and r['by'] == 'spec_eval.py' for r in rows))
        changed = SOURCE.replace('bytes_of(H[0]) + bytes_of(H[1])', 'bytes_of(H[1]) + bytes_of(H[0])')
        self.assertFalse(any(r['ok'] for r in evidence.known_answers(changed)))

    def test_mutants_distinguish_rejection_missing_coverage_and_timeout(self):
        text = 'property! {\n    fn test()\n    implementation { 42 }\n}\n'
        runs = [('padding', name, text.replace('42', str(i))) for i, name in enumerate(('accepted', 'failed', 'timeout', 'unnamed'))]
        results = [(1, 0, [], [], 1, []), (1, 1, ['test: right_value'], [], 0, ['test']),
                   (1, 1, [], ['resource limit (rlimit) exceeded'], 0, ['test']),
                   (1, 1, [], ['assertion failed'], 0, ['test'])]
        rows = evidence.mutation_rows(text, '', runs, results)
        self.assertEqual(rows[0]['description'], 'accepted')
        by_name = {r['description']: r for r in rows}
        self.assertEqual(by_name['timeout']['verus'], 'inconclusive')
        self.assertEqual(by_name['unnamed']['failed'], [dict(object='test', clause=None)])
        self.assertEqual(by_name['failed']['failed'], [dict(object='test', clause='right_value')])
        self.assertEqual(by_name['failed']['verus'], 'rejected')
        self.assertEqual(len(set(r['id'] for r in rows)), 4)

    def test_a_precondition_belongs_to_the_callee_even_when_the_caller_has_the_same_key(self):
        case = {'f': dict(name='finalize', calls=['a', 'b'], clauses=[dict(role='requires', key='hash'), dict(role='ensures', key='digest')]),
                'a': dict(name='new', clauses=[dict(role='requires', key='hash')]),
                'b': dict(name='padding', clauses=[dict(role='requires', key='length')])}
        owner = lambda key: evidence.failure_target(case, {'finalize': 'f'}, dict(object='finalize', clause=key))['object']
        self.assertEqual(owner('hash'), 'a')
        self.assertEqual(owner('length'), 'b')
        self.assertEqual(owner('digest'), 'f')
        self.assertIsNone(owner('unknown'))
        case['b']['clauses'].append(dict(role='requires', key='hash'))
        self.assertIsNone(owner('hash'))

    def test_test_key_follows_executable_dependencies(self):
        o = dict(name='caller', check='check', calls=['b'], words='text')
        callee = dict(name='callee', check='check', calls=[], words='text')
        objects = {'a': o, 'b': callee}
        before = evidence.test_key(objects, 'a')
        callee['check'] = 'different executable body'
        self.assertNotEqual(evidence.test_key(objects, 'a'), before)

    def test_incomplete_run_cannot_count_as_passing(self):
        r = evidence.summary(dict(runs=100, counterexamples=0, clauses=[dict(status='not evaluated', reason='unsupported')]))
        self.assertEqual(r['error'], 'unsupported')

    def test_projection_is_source_bound_and_survives_reload(self):
        s = Store(':memory:', 'verus')
        self.addCleanup(s.db.close)
        objects = {n: dict(name=n, check='c', words='w', calls=[], kind='function', clauses=[])
                   for n in ('digest', 'sha256', 'BlockBuffer::digest_pad')}
        obj = objects['BlockBuffer::digest_pad']
        obj['clauses'] = [dict(key='one_block', role='ensures'), dict(key='two_blocks', role='ensures')]
        mutant = dict(id='sample', grp='padding', description='extra block', old='<', new='<=',
                      object=obj['name'], verus='rejected', failed=[dict(object=obj['name'], clause='one_block')], reason=None)
        data = dict(source_hash=evidence.fingerprint(SOURCE), mutants=[mutant],
                    tested={obj['name']: dict(runs=400, counterexamples=0, at=1.0, changes=['erased'], error=None)})
        s.write('INSERT INTO version(n,resolved) VALUES(1,1)')
        s.objects = lambda n: objects
        s.export = lambda n: SOURCE
        with patch.object(evidence, 'manifest', return_value=data):
            for _ in range(2):
                document, out = {}, json.loads(json.dumps(objects))
                evidence.enrich(s, 1, document, out)
                self.assertEqual(document['kats'], dict(passed=9, of=9))
                self.assertEqual(len(out['digest']['kats']), 9)
                self.assertEqual(out[obj['name']]['mutants'], dict(planted=1, rejected=1))
                self.assertEqual([c['rejects'] for c in out[obj['name']]['clauses']], [['sample'], []])
                self.assertEqual(out[obj['name']]['tested']['runs'], 400)
        self.assertEqual(len(s.rows('SELECT * FROM kat')), 9)
        self.assertEqual(len(s.rows('SELECT * FROM mutant')), 1)
        with patch.object(evidence, 'manifest', return_value={}):
            document, out = {}, json.loads(json.dumps(objects))
            evidence.enrich(s, 1, document, out)
            self.assertEqual(out[obj['name']]['clauses'][0]['rejects'], ['sample'])
            self.assertEqual(out[obj['name']]['tested']['runs'], 400)
        s.export = lambda n: SOURCE + '\n'
        document, out = {}, json.loads(json.dumps(objects))
        evidence.enrich(s, 1, document, out)
        self.assertNotIn('mutants', document)
        self.assertEqual(len(s.rows('SELECT * FROM kat')), 18)

    @unittest.skipUnless(os.environ.get('VERUS'), 'set VERUS to run actual known-answer checks')
    def test_verus_computes_digest(self):
        rows = evidence.compute_answers(SOURCE, os.environ['VERUS'])
        self.assertEqual(len(rows), 9)
        self.assertTrue(all(r['ok'] and r['by'] == 'by (compute_only)' for r in rows))


if __name__ == '__main__':
    unittest.main()
