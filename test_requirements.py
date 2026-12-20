"""Focused tests for the traceability matrix and version-sensitive review data."""
import json
import os
import unittest
from pathlib import Path

import requirements

HERE = Path(__file__).resolve().parent


def notebook():
    return json.loads((HERE / 'sha256/fips.json').read_text())


class TraceLinks(unittest.TestCase):
    def setUp(self):
        self.objects = {
            'a': dict(name='top', clauses=[dict(key='output'), dict(key='extra')],
                      meaning='A', words='top text', uses=['b'], calls=['c']),
            'b': dict(name='spec', clauses=[], meaning='B', words='spec text', uses=['a']),
            'c': dict(name='body', clauses=[], meaning='C', words='body text', uses=[]),
        }
        self.link = dict(object='top', clause='output', relation='states', note='Output in bytes.')
        self.phrase = dict(text='output', nth=0, to=[self.link])
        self.p = dict(id='p', text='The output.', phrases=[self.phrase],
                      requirement=dict(id='R1', text='Return the output.'))
        self.doc = dict(root=['top'], passages=[self.p])

    def test_resolves_both_directions_and_preserves_link_metadata(self):
        rows = requirements.seed_notes(self.doc, self.objects)
        self.assertEqual(len(rows), 1)
        note = rows[0]
        self.assertEqual((note['passage'], note['phrase'], note['object'], note['clause'], note['meaning']),
                         ('p', 0, 'a', 'output', 'A'))
        self.assertEqual(note['text'], self.link['note'])
        requirements.enrich(self.doc, self.objects)
        self.assertEqual(self.doc['root'], ['a'])
        self.assertEqual(self.doc['unresolved'], [])
        self.assertEqual(self.p['kind'], 'passage')
        self.assertEqual(self.link, dict(name='top', object='a', clause='output', relation='states', note=note['text']))
        self.assertEqual(self.objects['a']['clauses'][0]['standard'], [dict(passage='p', phrase=0)])
        self.assertEqual(self.doc['coverage']['unlinked_clauses'], [dict(object='a', clause='extra')])
        self.assertEqual(requirements.seed_notes(self.doc, self.objects), rows)

    def test_missing_object_clause_or_quote_is_visible_and_uncovered(self):
        self.phrase['to'] += [dict(object='removed', relation='defines')]
        self.link['clause'] = 'deleted'
        self.p['phrases'].append(dict(text='missing', to=[dict(object='top', relation='defines')]))
        self.assertEqual(requirements.seed_notes(self.doc, self.objects), [])
        requirements.enrich(self.doc, self.objects)
        self.assertEqual(self.doc['unresolved'], [
            dict(passage='p', phrase='output', name='top', clause='deleted'),
            dict(passage='p', phrase='output', name='removed'),
            dict(passage='p', phrase='missing', name='top')])
        self.assertEqual(self.doc['coverage']['unlinked_requirements'], ['R1'])
        self.assertIsNone(self.link['object'])

    def test_notes_and_assumptions_do_not_pass_for_proofs(self):
        self.phrase['requirement'] = self.p.pop('requirement')
        self.link['relation'] = 'assumed'
        self.p['phrases'].append(dict(text='The', requirement=dict(id='R2'),
                                     to=[dict(relation='not stated', note='Open.')]))
        self.doc['passages'].extend([dict(id='context', phrases=[]),
                                     dict(id='orphan', requirement=dict(id='R3'), phrases=[])])
        result = requirements.enrich(self.doc, self.objects)['coverage']
        self.assertEqual(result['requirements'], 3)
        self.assertEqual(result['linked'], 1)
        self.assertEqual(result['assumed_requirements'], ['R1'])
        self.assertEqual(result['unlinked_requirements'], ['R2', 'R3'])
        self.assertEqual(result['relations'], {'assumed': 1, 'not stated': 1})

    def test_latest_reading_includes_wording_and_closure_follows_only_specification(self):
        readings = [dict(person='A', object='a', meaning='A', saw='top text', at=4),
                    dict(person='B', object='b', meaning='B', saw='old text', at=3),
                    dict(person='C', object='c', meaning='C', saw='body text', at=2),
                    dict(person='D', object='a', meaning='old', saw='top text', at=1)]
        requirements.enrich(self.doc, self.objects, readings)
        self.assertEqual(self.objects['a']['read'], dict(by='A', at=4, current=True))
        self.assertEqual(self.objects['a']['review'], dict(closure=2, read=1, stale=1))
        self.assertFalse(self.objects['b']['read']['current'])


class Standard(unittest.TestCase):
    def test_requirement_ids_and_links(self):
        doc = notebook()
        self.assertEqual(doc['root'], ['Sha256VarCore::finalize'])
        passages = {p['id']: p for p in doc['passages']}
        ids = set()
        for p in passages.values():
            for row in [p] + p['phrases']:
                req = row.get('requirement')
                if not req: continue
                self.assertNotIn(req['id'], ids)
                self.assertTrue(req['id'].startswith('FIPS-' + p['section'] + '-'))
                self.assertTrue(req['text'].strip())
                ids.add(req['id'])
            for phrase in p['phrases']:
                self.assertGreater(p['text'].count(phrase['text']), phrase['nth'])
                for link in phrase['to']:
                    self.assertIn(link['relation'], {'defines', 'states', 'assumed', 'implied by', 'specialises', 'not stated'})
                    if link['relation'] != 'defines': self.assertTrue(link['note'].strip())
        self.assertIn('FIPS-5.1.1-1', ids)
        for i in ('3.2-e', '3.2-f', '3.2-g'): self.assertNotIn('requirement', passages[i])
        length = passages['5.1.1-d']['phrases'][0]['to']
        self.assertIn('whole_blocks', [t.get('clause') for t in length])
        self.assertNotIn('earlier_blocks_unchanged', [t.get('clause') for t in length])
        self.assertIn('fips_padded_bits_length', [t['object'] for t in length])

    @unittest.skipUnless(os.environ.get('VERUS'), 'set VERUS to check the actual resolved objects')
    def test_links_match_real_verus_objects_and_clauses(self):
        from server import Live
        from store import Store
        # Use the real response builder, without starting a background verifier.
        live = Live.__new__(Live)
        store = live.store = Store(':memory:', os.environ['VERUS'])
        self.addCleanup(store.db.close)
        source, raw = (HERE / 'sha256/sha256.rs').read_text(), notebook()
        store.start(source, raw)
        ids = {o['name']: i for i, o in store.objects().items()}
        for name in ('Sha256VarCore::finalize', 'digest'):
            store.read(ids[name], 'test')
        doc = live.document()
        self.assertEqual(doc['unresolved'], [])
        self.assertEqual(doc['coverage']['unlinked_requirements'], [])
        self.assertEqual(doc['coverage']['assumed_requirements'], ['FIPS-6.2-1', 'FIPS-6.2.1-1'])
        self.assertEqual(doc['coverage']['assumed_only_requirements'], ['FIPS-6.2-1'])
        self.assertEqual(doc['root'], [ids['Sha256VarCore::finalize']])
        root = doc['objects'][doc['root'][0]]
        self.assertEqual(root['review']['read'], 2)
        self.assertEqual(root['review']['stale'], 0)
        self.assertEqual({e['object'] for e in raw['order'] if 'object' in e} - set(ids), set())
        self.assertEqual(len(doc['blocks']), len(raw['order']))
        notes = doc['notes']
        self.assertGreaterEqual(len(notes), 9)
        self.assertFalse(any(n['stale'] for n in notes))
        self.assertEqual(len(notes), len({n['id'] for n in notes}))
        self.assertEqual(len(notes), sum('note' in t for p in raw['passages'] for f in p['phrases'] for t in f['to']))
        for note in notes:
            phrase = doc['objects'][note['passage']]['phrases'][note['phrase']]
            self.assertEqual(note['quote'], phrase['text'])
            self.assertIn((note['object'], note['clause'], note['text']),
                          [(t['object'], t['clause'], t.get('note')) for t in phrase['to']])


if __name__ == '__main__': unittest.main()
