"""Resolved notebook edits and saved queries. Runs against the same Verus as test_store."""
import os
import tempfile
import unittest
from pathlib import Path

import nodes
from store import Store, Refused

SOURCE = """use vstd::prelude::*;
verus! {
/// increment is mentioned in the comment too.
spec fn increment(x: int) -> int { x + 1 }
spec fn twice(x: int) -> int { increment(increment(x)) }
spec fn untouched(increment: int) -> int { increment + 3 }
proof fn grows(x: int) ensures twice(x) > x { assert(increment(x) > x); }
}
"""
DOCUMENT = dict(
    root=['grows'],
    passages=[dict(id='rule', text='increment', phrases=[dict(text='increment', to=[dict(object='increment')])])],
    order=[dict(passage='rule'), dict(object='increment'), dict(object='twice'), dict(object='grows')])

MEMBERS = """use vstd::prelude::*;
verus! {
trait Number {
    spec fn count(&self) -> int;
}
struct Count { n: u8 }
impl Number for Count {
    spec fn count(&self) -> int { self.n as int }
}
spec fn value(a: Count) -> int { a.count() }
}
"""


class Members(unittest.TestCase):
    def test_rename_changes_trait_declaration_implementation_and_caller_together(self):
        s = Store(':memory:', os.environ.get('VERUS', 'verus'))
        self.addCleanup(s.db.close)
        s.start(MEMBERS, dict(order=[], passages=[]))
        ids = {o['name']: i for i, o in s.objects().items()}
        self.assertEqual(s.rename(ids['Number::count'], 'total', 'test'), 2)
        self.assertEqual(s.export(), MEMBERS.replace('count(', 'total('))
        self.assertEqual(s.objects()[ids['Count::count']]['name'], 'Count::total')
        s.rename(ids['Count'], 'Counter', 'test')
        self.assertEqual(s.objects()[ids['Count::count']]['name'], 'Counter::total')
        self.assertEqual(s.export(), MEMBERS.replace('count(', 'total(').replace('Count', 'Counter'))


class Nodes(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.s = Store(Path(tmp.name) / 'test.db', os.environ.get('VERUS', 'verus'))
        self.addCleanup(self.s.db.close)
        self.s.start(SOURCE, DOCUMENT)
        self.ids = {o['name']: i for i, o in self.s.objects().items()}

    def test_rename_handles_declaration_uses_and_links_in_one_version(self):
        inc = self.ids['increment']
        before = self.s.objects()
        self.assertEqual(self.s.rename(inc, 'plus_one', 'test'), 2)
        self.assertEqual(self.s.export(1), SOURCE)
        self.assertEqual(self.s.export(), SOURCE.replace('increment(', 'plus_one('))
        self.assertEqual(self.s.objects()[inc]['name'], 'plus_one')
        self.assertEqual({i: o['meaning'] for i, o in before.items()},
                         {i: o['meaning'] for i, o in self.s.objects().items()})
        doc = self.s.document()
        self.assertEqual(doc['order'][1], dict(object='plus_one'))
        self.assertEqual(doc['passages'][0]['phrases'][0], dict(text='increment', to=[dict(object='plus_one')]))
        self.s.rename(self.ids['grows'], 'growth', 'test')
        self.assertEqual(self.s.document()['root'], ['growth'])

    def test_failed_rename_is_atomic(self):
        for new in ('fn', 'twice', 'two words', 'x'):
            with self.assertRaises(Refused, msg=new):
                self.s.rename(self.ids['increment'], new, 'test')
            self.assertEqual(self.s.latest, 1)
            self.assertEqual(self.s.export(), SOURCE)

    def test_move_places_a_cell_from_rest_without_reordering_rust(self):
        self.assertEqual(self.s.move(self.ids['untouched'], 'rule'), 2)
        self.assertEqual(self.s.document()['order'][1], dict(object='untouched'))
        self.s.move(self.ids['grows'], self.ids['increment'])
        self.assertEqual(self.s.document()['order'][3], dict(object='grows'))
        self.assertEqual(self.s.export(), SOURCE)
        self.assertEqual(self.s.objects(), self.s.objects(1))
        with self.assertRaises(Refused): self.s.move(self.ids['grows'], 'missing')
        self.assertEqual(self.s.latest, 3)

    def test_add_below_first_passage(self):
        result = self.s.add('rule', 'spec fn double(x: int) -> int { 2 * x }', 'test')
        self.assertEqual(self.s.document()['order'][1], dict(object='double'))
        self.assertEqual(self.s.objects()[result['added'][0]]['name'], 'double')
        self.assertTrue(self.s.export().startswith(SOURCE))

    def test_query_and_view_are_live(self):
        inc, twice, grows = (self.ids[n] for n in ('increment', 'twice', 'grows'))
        filters = dict(mode='spec', closure=f'spec:{grows}')
        view = self.s.save_view('definitions', filters, 'test')
        self.assertEqual(self.s.views(), [view])
        self.assertEqual(self.s.query(dict(view='definitions')), dict(ids=[inc, twice], lines=3))
        self.assertEqual(self.s.query(dict(uses=inc, kind='lemma'))['ids'], [grows])
        self.assertEqual(self.s.query(dict(used_by=twice))['ids'], [inc])
        self.assertEqual(self.s.query(dict(mode='proof', text='ASSERT'))['ids'], [grows])
        self.assertEqual(self.s.query(dict(trusted='1'))['ids'], [])
        self.s.move(twice, 'rule')
        self.assertEqual(self.s.query(dict(view='definitions'))['ids'], [twice, inc])
        with self.assertRaises(Refused): self.s.query(dict(view='missing'))
        with self.assertRaises(Refused): self.s.query(dict(closure='spec:missing'))

    def test_unused_and_same_meaning(self):
        d = dict(root=[self.ids['grows']])
        o = self.s.objects()
        nodes.enrich(d, o)
        self.assertEqual(d['unused'], [self.ids['untouched']])
        o['same'] = dict(o[self.ids['twice']])
        nodes.enrich(d, o)
        self.assertEqual(o['same']['same_as'], self.ids['twice'])
        o[self.ids['grows']]['assumes'] = [self.ids['untouched']]
        nodes.enrich(d, o)
        self.assertEqual(d['unused'], ['same'])


if __name__ == '__main__':
    unittest.main()
