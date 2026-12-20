"""History of the notebook's text and the results available at each revision.

A result can be superseded or a check key reused. Keep state counts and links
to accepted *pieces* while the version is current, independently of that cache.
"""
import json
from collections import Counter

TABLES = """
CREATE TABLE IF NOT EXISTS history_state(
    version INTEGER PRIMARY KEY, resolved INTEGER, counts TEXT, changes TEXT, reconstructed INTEGER);
CREATE TABLE IF NOT EXISTS history_item(
    version INTEGER, object TEXT, edited INTEGER, accepted INTEGER, PRIMARY KEY(version, object));
CREATE INDEX IF NOT EXISTS history_piece ON piece(version, object) WHERE object IS NOT NULL;
CREATE INDEX IF NOT EXISTS history_edits ON history_item(object, version) WHERE edited=1;
CREATE INDEX IF NOT EXISTS history_accepted ON history_item(object, version) WHERE accepted=1;
"""

ACCEPTED = ('proved', 'assumes', 'assumed', '')


def text_of(item):
    if item is not None:
        return dict(statement=item['statement'], body=item['body'])


def changes_between(old, new):
    """Text edits and changes in meaning inherited through a specification."""
    for i in dict.fromkeys([*new, *old]):
        a, b = old.get(i), new.get(i)
        item = b or a
        if not a or not b:
            fields = ['added' if b else 'removed']
            meaning = itself = True
        else:
            fields = [k for k in ('statement', 'body') if a[k] != b[k]]
            # An unreadable edit has no resolved form to compare.
            meaning = itself = None
            if a['meaning'] is not None and b['meaning'] is not None:
                meaning = a['meaning'] != b['meaning']
                itself = a['own'] != b['own']
        if fields or meaning:
            for field in fields or ['statement']:
                yield dict(object=i, name=item['name'], field=field, meaning=meaning, itself=itself,
                           text_changed=bool(fields))


class History:
    def _history_items(self, n, *, baseline=False):
        if not n: return {}
        items = {p['object']: dict(**text_of(p), name=p['object'], kind=None, meaning=None, own=None)
                 for p in self.pieces(n) if p['object']}
        # The last readable version supplies display names if the new text did
        # not parse. Its digests must never be attributed to the unreadable text.
        for r in self.rows("""SELECT object, name, version, json_extract(record,'$.kind') kind,
                                json_extract(record,'$.meaning') meaning,
                                json_extract(record,'$.own') own FROM meaning
                                WHERE version=(SELECT max(version) FROM meaning WHERE version<=?)""", n):
            if r['object'] not in items: continue
            item = items[r['object']]
            item.update(name=r['name'], kind=r['kind'])
            if baseline or r['version'] == n:
                item.update(meaning=r['meaning'], own=r['own'])
        for p in self.document(n).get('passages', []):
            text = p.get('text', '')
            items[p['id']] = dict(name=p['id'], kind='passage', statement=text, body='', meaning=text, own=text)
        return items

    def record_states(self, n, states=None, *, reconstructed=False):
        """Freeze the version's latest observed state. Never accept text from a noncompiling version."""
        if not n: return
        with self.lock:
            resolved = self.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']
            if states is None: states = self.states(n)[0]
            now = self._history_items(n)
            changes = list(changes_between(self._history_items(n - 1, baseline=True), now))
            edited = {c['object'] for c in changes if c['text_changed']}
            accepted = {i for i, state in states.items() if resolved and state in ACCEPTED}
            with self.db:
                self.db.execute('INSERT OR REPLACE INTO history_state VALUES(?,?,?,?,?)',
                                (n, resolved, json.dumps(Counter(states.values())), json.dumps(changes), reconstructed))
                self.db.execute('DELETE FROM history_item WHERE version=?', (n,))
                self.db.executemany('INSERT INTO history_item VALUES(?,?,?,?)',
                                    [(n, i, i in edited, i in accepted) for i in now if i in edited or i in accepted])

    def _ensure_history(self, n):
        """Index pre-migration versions once. Mark estimates based on surviving cache entries."""
        through = getattr(self, '_history_through', 0)
        pending = self.rows("""SELECT n FROM version v LEFT JOIN history_state h ON v.n=h.version
                             WHERE n BETWEEN ? AND ? AND (h.version IS NULL OR v.resolved!=h.resolved)
                             ORDER BY n""", min(n, through + 1), n)
        for r in pending:
            self.record_states(r['n'], reconstructed=r['n'] != self.latest)
        self._history_through = max(n, through)

    def history(self, before=None, limit=50):
        """Newest first, with an exclusive cursor. Counts include the preceding version across page boundaries."""
        with self.lock:
            n = self.latest
            self._ensure_history(n)
            before = n + 1 if before is None else int(before)
            rows = self.rows("""SELECT v.n AS version, v.at, v.by, v.why, h.changes,
                                prev.counts AS prior, h.counts AS current, h.reconstructed, prev.reconstructed AS estimated,
                                d.proposal, d.by AS decided_by
                                FROM version v JOIN history_state h ON h.version=v.n
                                LEFT JOIN history_state prev ON prev.version=v.n-1
                                LEFT JOIN decision d ON d.version=v.n
                                WHERE v.n<? ORDER BY v.n DESC LIMIT ?""", before, max(0, int(limit)))
            return [dict(version=r['version'], at=r['at'], by=r['by'], why=r['why'],
                         changes=json.loads(r['changes']), proposal=r['proposal'], decided_by=r['decided_by'],
                         states=dict(before=json.loads(r['prior'] or '{}'), after=json.loads(r['current'])),
                         reconstructed=bool(r['reconstructed'] or r['estimated'])) for r in rows]

    def diff(self, a, b):
        """One row per changed cell. A null side denotes an addition or removal."""
        from store import Refused
        with self.lock:
            a, b = int(a), int(b)
            if not 1 <= min(a, b) <= max(a, b) <= self.latest:
                raise Refused('No such version.')
            old, new = self._history_items(a), self._history_items(b)
            changes = []
            for i in dict.fromkeys([*new, *old]):
                left, right = text_of(old.get(i)), text_of(new.get(i))
                if left != right:
                    item = new.get(i) or old[i]
                    changes.append(dict(object=i, name=item['name'], kind=item['kind'], old=left, new=right))
            return {'from': a, 'to': b, 'changes': changes}

    def decorate_history(self, n, out):
        """Revision counts include the import. Indirect dependencies do not count as text edits."""
        with self.lock:
            self._ensure_history(n)
            edits = self.rows("""WITH edits AS (
                                SELECT object, count(*) revisions, max(version) last,
                                (SELECT max(version) FROM history_item ok
                                 WHERE ok.object=e.object AND ok.accepted=1 AND ok.version<=?) verified
                                FROM history_item e WHERE edited=1 AND version<=? GROUP BY e.object)
                                SELECT e.*, v.by, v.at, p.statement, p.body, h.reconstructed
                                FROM edits e JOIN version v ON v.n=e.last
                                LEFT JOIN piece p ON p.version=e.verified AND p.object=e.object AND p.version<?
                                LEFT JOIN history_state h ON h.version=e.verified""", n, n, n)
            for row in edits:
                i = row['object']
                if i not in out: continue
                obj = out[i]
                obj.update(last=dict(version=row['last'], by=row['by'], at=row['at']), revisions=row['revisions'])
                obj.pop('verified', None)
                if row['statement'] is None or 'statement' not in obj: continue
                if text_of(row) != text_of(obj):
                    obj['verified'] = dict(version=row['verified'], **text_of(row))
                    if row['reconstructed']: obj['verified']['reconstructed'] = True
