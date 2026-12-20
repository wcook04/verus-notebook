"""Version history, per-cell revisions and the last accepted text. Run with VERUS=/path/to/verus."""
import os
import json
import signal
from unittest.mock import patch
import tempfile
import unittest
from pathlib import Path
from store import Refused, Store

VERUS = os.environ.get('VERUS', 'verus')
SOURCE = '''use vstd::prelude::*;
verus! {
spec fn value() -> int { 3 }

fn read() -> (r: u64)
    ensures r as int == value(),
{
    3
}
}
'''


class Imports(unittest.TestCase):
    def setUp(self):
        self.s = Store(':memory:', VERUS)
        self.addCleanup(self.s.db.close)
        self.doc = dict(passages=[], order=[])

    def test_unreadable_or_cancelled_import_never_becomes_a_version(self):
        for result in ((1, '', 'invalid source', None), (-signal.SIGTERM, '', '', None)):
            with patch.object(self.s, 'verify', return_value=result), self.assertRaises(Refused):
                self.s.start(SOURCE, self.doc)
            self.assertEqual(self.s.latest, 0)

    def test_failed_notes_roll_back_the_imported_version_and_its_pieces(self):
        with patch.object(self.s, '_read', return_value=([], None)), patch.object(
                self.s, '_seed_notes', side_effect=Refused('invalid note')), self.assertRaises(Refused):
            self.s.start('// one line', self.doc)
        self.assertEqual(self.s.latest, 0)
        self.assertFalse(self.s.rows('SELECT 1 FROM piece'))

    def test_an_edited_document_uses_its_existing_source(self):
        import evidence
        original = '// imported source'
        old = dict(passages=[dict(id='p', text='Original annotation.', phrases=[])], order=[])
        edited = dict(passages=[dict(id='p', text='Reader annotation.', phrases=[])], order=[])
        h = evidence.fingerprint(json.dumps(old, sort_keys=True, separators=(',', ':')))
        bundled = dict(root=['Sha256VarCore::finalize'], passages=[], order=[])
        with patch('store.PREVIOUS_SOURCE', evidence.fingerprint(original)), patch('store.PREVIOUS_DOCUMENT', h), \
                patch.object(self.s, '_read', return_value=([], None)):
            self.s.start(original, edited)
            n = self.s.open_notebook('// new source', bundled)
        self.assertEqual(self.s.export(n), original)
        self.assertEqual(self.s.document(n)['passages'], edited['passages'])
        self.assertEqual(self.s.document(1), edited)

    def test_failed_upgrade_can_retry_without_recording_a_failed_version(self):
        import evidence
        original = '// original'
        bundled = dict(root=['Sha256VarCore::finalize'], passages=[], order=[])
        h = evidence.fingerprint(json.dumps(self.doc, sort_keys=True, separators=(',', ':')))
        with patch('store.PREVIOUS_SOURCE', evidence.fingerprint(original)), patch('store.PREVIOUS_DOCUMENT', h), \
                patch.object(self.s, '_read', side_effect=[([], None), (None, [dict(text='unreadable')]), ([], None)]):
            self.s.start(original, self.doc)
            with self.assertRaisesRegex(Refused, 'unreadable'):
                self.s.open_notebook('// replacement', bundled)
            self.assertEqual(self.s.latest, 1)
            self.assertEqual(self.s.open_notebook('// replacement', bundled), 2)
        self.assertEqual(self.s.export(1), original)
        self.assertEqual(self.s.export(2), '// replacement')


class VersionHistory(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.path = Path(folder.name) / 'test.db'
        self.s = Store(self.path, VERUS)
        self.addCleanup(lambda: self.s.db.close())
        self.s.start(SOURCE, dict(passages=[dict(id='sentence', text='Read three.', phrases=[])], order=[]))
        self.s.check(1)
        self.ids = {o['name']: i for i, o in self.s.objects().items()}
        self.read = self.ids['read']
        self.assertEqual(self.s.states(1)[0][self.read], 'proved')

    def public(self, version=None):
        n = version or self.s.latest
        out = {p['object']: dict(p) for p in self.s.pieces(n) if p['object']}
        out.update({p['id']: dict(p) for p in self.s.document(n)['passages']})
        self.s.decorate_history(n, out)
        return out

    def test_restore_and_passage_edit_have_resolved_objects_before_the_worker_runs(self):
        with self.assertRaisesRegex(Refused, 'Unknown version'):
            self.s.go_to(99, 'reader')
        n = self.s.edit('sentence', 'passage', 'Updated sentence.', 'reader')
        m = self.s.go_to(1, 'reader')
        self.assertEqual(self.s.document(n)['passages'][0]['text'], 'Updated sentence.')
        self.assertEqual(self.s.document(m), self.s.document(1))
        for v in (n, m):
            self.assertTrue(self.s.rows('SELECT resolved FROM version WHERE n=?', v)[0][0])
            self.assertEqual(self.s.objects(v), self.s.objects(1))
            self.assertEqual(self.s.states(v), self.s.states(1))
        bad = self.s.edit(self.read, 'body', '{ 3 + }', 'reader')
        restored = self.s.go_to(bad, 'reader')
        self.assertFalse(self.s.rows('SELECT resolved FROM version WHERE n=?', restored)[0][0])
        self.assertEqual(self.s.states(restored)[0][self.read], 'recheck')
        changed, doc = self.s.edited(self.read, 'body', '{ 4 }', 1)
        with self.assertRaisesRegex(Refused, 'copied code'):
            self.s.save(changed, doc, 'reader', 'invalid copy', copy_of=1)
        self.assertEqual(self.s.latest, restored)

    def test_undo_before_verus_finishes_can_accept_the_next_cell_immediately(self):
        body = self.s.field_text(1, self.read, 'body')
        self.s.edit(self.read, 'body', '{ 4 + }', 'reader')
        self.s.edit(self.read, 'body', '{ 4 }', 'reader')
        n = self.s.edit(self.read, 'body', body, 'reader')
        self.assertEqual(self.s._snapshot()[0], n)
        self.assertEqual(self.s.objects(n), self.s.objects(1))
        self.assertEqual(self.s.export(n), self.s.export(1))

    def test_failed_body_and_unreadable_edit_retain_last_verified_text_after_reopen(self):
        original = self.public()[self.read]
        self.assertEqual(original['revisions'], 1)
        self.assertNotIn('verified', original)
        n = self.s.edit(self.read, 'body', '{ 4 }', 'Claude', 'change the returned value')
        self.s.check(n)
        self.assertEqual(self.s.states(n)[0][self.read], 'failed')
        self.s.write('INSERT INTO decision VALUES(?,?,?,?)', 'p', n, 'Ada', 1)
        m = self.s.edit(self.read, 'body', '{ 4 + }', 'Ada')
        self.s.check(m)
        self.s.db.close()
        self.s = Store(self.path, VERUS)
        item = self.public()[self.read]
        self.assertEqual(item['last']['by'], 'Ada')
        self.assertEqual(item['last']['version'], m)
        self.assertEqual(item['revisions'], 3)
        self.assertEqual(item['verified'], dict(version=1, statement=original['statement'], body=original['body']))
        self.assertEqual(self.public(n)[self.read]['last']['by'], 'Claude')
        h = self.s.history(before=m, limit=1)
        self.assertEqual(len(h), 1)
        entry = h[0]
        self.assertEqual((entry['version'], entry['by'], entry['why'], entry['proposal'], entry['decided_by']),
                         (n, 'Claude', 'change the returned value', 'p', 'Ada'))
        change, = entry['changes']
        self.assertEqual((change['field'], change['meaning'], change['itself']), ('body', False, False))
        self.assertEqual(entry['states']['before']['proved'], 1)
        self.assertEqual(entry['states']['after']['failed'], 1)
        self.assertIsNone(self.s.history()[0]['changes'][0]['meaning'])
        self.assertEqual(self.s.history(before=1), [])
        self.assertEqual(self.s.history(limit=0), [])
        # A result-cache purge must not change the historical counts or restore target.
        self.s.write('DELETE FROM result')
        self.assertEqual(self.s.history(before=m, limit=1), h)
        self.assertEqual(self.public()[self.read]['verified'], item['verified'])

    def test_dependency_change_is_visible_but_not_attributed_as_a_text_edit(self):
        i = self.ids['value']
        statement = self.public()[i]['statement']
        n = self.s.edit(i, 'statement', statement.replace('3', '4'), 'Claude')
        self.s.check(n)
        changed = {c['object']: c for c in self.s.history()[0]['changes']}
        self.assertTrue(changed[i]['meaning'] and changed[i]['itself'])
        self.assertTrue(changed[self.read]['meaning'])
        self.assertFalse(changed[self.read]['itself'] or changed[self.read]['text_changed'])
        self.assertEqual(self.public()[self.read]['revisions'], 1)
        self.assertNotIn('verified', self.public()[self.read])
        c, = self.s.diff(1, n)['changes']
        self.assertEqual((c['object'], c['old']['statement'], c['new']['statement']),
                         (i, statement, statement.replace('3', '4')))
        self.assertEqual(self.s.diff(n, n)['changes'], [])
        with self.assertRaises(Refused): self.s.diff(1, n + 1)

    def test_passages_removal_and_reverse_diff(self):
        n = self.s.edit('sentence', 'passage', 'Read three words.', 'Ada')
        self.s.check(n)
        self.assertEqual(self.public()['sentence']['revisions'], 2)
        c, = self.s.diff(1, n)['changes']
        self.assertEqual((c['kind'], c['new']['statement']), ('passage', 'Read three words.'))
        m = self.s.remove(self.read, 'Ada')
        removed, = self.s.history()[0]['changes']
        self.assertEqual((removed['field'], removed['name']), ('removed', 'read'))
        change, = self.s.diff(n, m)['changes']
        self.assertIsNone(change['new'])
        self.assertEqual(change['old'], self.s.diff(m, n)['changes'][0]['new'])

    def test_legacy_snapshots_are_marked_and_rebuilt_once(self):
        self.s.edit(self.read, 'body', '{ 5 }', 'Ada')
        self.s.write('DELETE FROM history_item')
        self.s.write('DELETE FROM history_state')
        self.s.db.close()
        self.s = Store(self.path, VERUS)
        self.assertTrue(self.s.history()[-1]['reconstructed'])
        self.assertTrue(self.public()[self.read]['verified']['reconstructed'])
        writes = self.s.db.total_changes
        self.public()
        self.s.history()
        self.assertEqual(self.s.db.total_changes, writes)


if __name__ == '__main__':
    unittest.main()
