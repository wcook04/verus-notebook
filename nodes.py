"""Notebook order, resolved edits and named queries on the store's existing objects."""
import json
import re

import verus_reader as reader

TABLES = """
CREATE TABLE IF NOT EXISTS view(name TEXT PRIMARY KEY, query TEXT NOT NULL, by TEXT NOT NULL);
"""
FILTERS = {'kind', 'mode', 'state', 'trusted', 'uses', 'used_by', 'closure', 'text'}


def closure(objects, roots, edges):
    seen, todo = set(), list(roots)
    while todo:
        i = todo.pop()
        if i not in seen and i in objects:
            seen.add(i)
            for edge in edges:
                todo.extend(objects[i].get(edge, ()))
    return seen


def enrich(document, objects):
    """Meaning compares statements, so identical contracts can have different implementations."""
    roots = document.get('root', [])
    used = closure(objects, roots, ('uses', 'calls', 'assumes'))
    document['unused'] = []
    first = {}
    for i, o in objects.items():
        if o['kind'] == 'passage': continue
        if used and i not in used and (o['kind'] == 'lemma' or (o.get('mode') == 'spec' and o.get('item') == 'fn')):
            document['unused'].append(i)
        key = o.get('hash') or o.get('meaning')
        if key and first.setdefault(key, i) != i:
            o['same_as'] = first[key]


def insertion(source, at, text):
    """Leave the surrounding impl/trait and put ordinary definitions inside verus!, property! outside it."""
    code, stack = reader.code_only(source), []
    for m in re.finditer('[{}]', code[:at]):
        if m[0] == '{': stack.append(m.start())
        elif stack: stack.pop()
    inside = bool(stack and re.search(r'\bverus!\s*$', code[:stack[0]]))
    # Finish the macro or the enclosing impl as a unit before inserting a free item.
    if len(stack) > int(inside):
        at = reader.closing(source, stack[int(inside)])
    text = text.strip()
    macro = reader.code_only(text).lstrip().startswith('property!')
    if inside and macro: return at, f'\n}}\n\n{text}\n\nverus! {{\n'
    if not inside and not macro: return at, f'\n\nverus! {{\n{text}\n}}\n'
    return at, f'\n\n{text}\n'


def update_names(document, names):
    """Only structured identifiers are renamed. Preserve quoted passages and authored prose."""
    for block in document.get('order', ()):
        if block.get('object') in names: block['object'] = names[block['object']]
    if 'root' in document:
        roots = document['root']
        document['root'] = names.get(roots, roots) if isinstance(roots, str) else [names.get(i, i) for i in roots]
    for passage in document.get('passages', ()):
        for phrase in passage.get('phrases', ()):
            for target in phrase.get('to', ()):
                if target.get('object') in names: target['object'] = names[target['object']]


def replacements(piece, item, targets, old, to, type_name):
    """Edit declarations and exact reference tokens. Comments, strings and local shadows are left alone."""
    from store import Refused
    statement, body = piece['statement'], piece['body']
    code = reader.code_only(statement + body)
    spans = set()
    if piece['object'] in targets:
        m = re.search(r'\b(?:fn|const|static|struct|enum|type|trait)\s+(' + re.escape(old) + r')\b', code)
        if not m: raise Refused('This item has no local declaration to rename.')
        spans.add(m.span(1))
    for ref in item.get('refs', ()):
        if ref.get('object') not in targets: continue
        a, b = ref['start'], ref['end']
        if code[a:b] == old: spans.add((a, b))
    if type_name:
        # Impl headers surround the member pieces. For property! the impl line is inside the macro.
        for header in re.finditer(r'(?m)^[ \t]*(?:unsafe\s+)?impl\s+([^{};\n]+)', code):
            for word in re.compile(r'\b' + re.escape(old) + r'\b').finditer(code, header.start(1), header.end(1)):
                spans.add(word.span())
    for a, b in sorted(spans, reverse=True):
        if a >= len(statement):
            body = body[:a - len(statement)] + to + body[b - len(statement):]
        else:
            statement = statement[:a] + to + statement[b:]
    piece.update(statement=statement, body=body)


class NodeEdits:
    def _trial_records(self, source):
        from store import Refused
        status, _, err, tree = self.verify(source, '--no-verify')
        if status or tree is None:
            found = self.messages(err, source)
            found = [m for m in found if not m['code']] or found
            raise Refused(found[0]['text'] if found else 'Verus could not read the revised text.')
        return reader.records(tree, source, 'subject.rs')

    def _snapshot(self):
        from store import Refused
        with self.lock:
            n = self.latest
            if not n or not self.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']:
                raise Refused('Verus needs to read the current version before this edit.')
            return n, self.pieces(n), self.document(n), self.objects(n)

    def _commit_nodes(self, base, pieces, document, by, why, records):
        from store import Refused
        with self.lock:
            if self.latest != base:
                raise Refused('The document changed while this edit was being checked. Try again.')
            n = self.save(pieces, document, by, why)
            self.resolve(n, records=records)
        self.stop_checks()
        self.changed()
        return n

    def add(self, after, text, by):
        """Insert in reading order. A passage may precede every code cell in the source."""
        from store import Refused
        n, pieces, document, items = self._snapshot()
        order = document.setdefault('order', [])
        names = {o['name']: i for i, o in items.items()}
        if after in items:
            anchor = after
            place = next((k + 1 for k, b in enumerate(order) if b.get('object') == items[after]['name']), None)
        else:
            place = next((k + 1 for k, b in enumerate(order) if b.get('passage') == after and after), None)
            if place is None: raise Refused('This version contains no such item or passage.')
            anchor = next((names[b['object']] for b in reversed(order[:place]) if b.get('object') in names), None)
        source = self.render(pieces)
        if anchor is None:
            at = len(source)
        else:
            k = next(j for j, p in enumerate(pieces) if p['object'] == anchor)
            at = len(self.render(pieces[:k + 1]))
        at, new = insertion(source, at, text)
        records = self._trial_records(source[:at] + new + source[at:])
        added = [r['name'] for r in records if at <= r['start'] < at + len(new) and r['name'] not in names]
        if not added: raise Refused('The text defines no item.')
        seen = 0
        for p in pieces:
            size = len(self.render([p]))
            if not p['object'] and seen <= at <= seen + size:
                k = at - seen
                p['statement'] = p['statement'][:k] + new + p['statement'][k:]
                break
            seen += size
        else: raise Refused('No item can be inserted at this position.')
        if place is not None: order[place:place] = [dict(object=x) for x in added]
        n = self._commit_nodes(n, pieces, document, by, 'added ' + ', '.join(added), records)
        ids = {o['name']: i for i, o in self.objects(n).items()}
        return dict(version=n, added=[ids[x] for x in added])

    def rename(self, object, to, by):
        """Read the candidate before saving. A captured name or a lost reference aborts the whole edit."""
        from store import Refused
        n, pieces, document, items = self._snapshot()
        if object not in items: raise Refused('This version contains no such item.')
        if not isinstance(to, str) or not to.isidentifier() or to == '_':
            raise Refused('Give one new identifier for this item.')
        target = items[object]
        name = target['name']
        old = name.rsplit('::', 1)[-1]
        if old == to: return n
        new = name[:-len(old)] + to
        changes, targets = {name: new}, {object}
        is_type = target.get('item') in ('struct', 'enum', 'type', 'trait')
        if is_type:
            for o in items.values():
                if o['name'].startswith(name + '::'):
                    changes[o['name']] = new + o['name'][len(name):]
        elif trait := (target.get('owner') or {}).get('trait'):
            # A trait member and its implementations have separate object IDs,
            # but changing one spelling requires all declarations to agree.
            for i, o in items.items():
                owner = (o.get('owner') or {}).get('trait')
                if owner and owner.split('<')[0] == trait.split('<')[0] and o['name'].endswith('::' + old):
                    targets.add(i)
                    changes[o['name']] = o['name'][:-len(old)] + to
        if set(changes.values()).intersection(o['name'] for o in items.values()):
            raise Refused('An item already has that name.')
        for p in pieces:
            replacements(p, items.get(p['object'], {}), targets, old, to, is_type)
        records = self._trial_records(self.render(pieces))
        after = {r['name']: r for r in records}
        if len(after) != len(items):
            raise Refused('The rename would change which items are in the document.')
        for o in items.values():
            r = after.get(changes.get(o['name'], o['name']))
            if r is None or r['id'] != o['meaning']:
                raise Refused(f"The rename would change the meaning of {o['name']}.")
            for edge in ('uses', 'calls', 'assumes'):
                if set(r[edge]) != {changes.get(items[j]['name'], items[j]['name']) for j in o[edge]}:
                    raise Refused(f"The rename would change what {o['name']} depends on.")
        update_names(document, changes)
        return self._commit_nodes(n, pieces, document, by, f'renamed {name} to {new}', records)

    def move(self, object, after, by='reader'):
        """Move the notebook cell. Preserve Rust source order, including trait and macro nesting."""
        from store import Refused
        n, pieces, document, items = self._snapshot()
        if object not in items or object == after: raise Refused('Choose a cell and a different position.')
        names = {o['name']: i for i, o in items.items()}
        order = document.setdefault('order', [])
        placed = {b.get('object') for b in order}
        if after in items and items[after]['name'] not in placed:
            for p in pieces:
                if p['object'] in items:
                    name = items[p['object']]['name']
                    if name not in placed: order.append(dict(object=name))
                    if p['object'] == after: break
        name = items[object]['name']
        order[:] = [b for b in order if b.get('object') != name]
        place = 0 if after is None else next((k + 1 for k, b in enumerate(order)
            if b.get('passage') == after or names.get(b.get('object')) == after), None)
        if place is None: raise Refused('This version contains no such item or passage.')
        order.insert(place, dict(object=name))
        with self.lock, self.db:
            if self.latest != n: raise Refused('The document changed. Move the cell again.')
            version = self.save(pieces, document, by, f'moved {name}')
            self.db.execute('INSERT INTO meaning SELECT ?, object, name, record FROM meaning WHERE version=?', (version, n))
            self.db.execute('UPDATE version SET resolved=1 WHERE n=?', (version,))
        self.stop_checks()
        self.changed()
        return version

    def views(self):
        return [dict(name=r['name'], query=json.loads(r['query']), by=r['by'])
                for r in self.rows('SELECT * FROM view ORDER BY name')]

    def save_view(self, name, query, by):
        from store import Refused
        if not isinstance(name, str) or not name.strip(): raise Refused('Give the view a name.')
        if (not isinstance(query, dict) or set(query) - FILTERS or
                not all(isinstance(v, (str, int, bool)) for v in query.values())):
            raise Refused('A view needs a set of query filters.')
        self.query(query)
        self.write('INSERT OR REPLACE INTO view VALUES(?,?,?)', name, json.dumps(query), by)
        return dict(name=name, query=query, by=by)

    def query(self, filters):
        """Apply every supplied filter to the same snapshot. Direction follows the API's used_by list."""
        from store import Refused
        q = {k: v[-1] if isinstance(v, list) and v else v for k, v in filters.items()}
        if 'view' in q:
            row = self.rows('SELECT query FROM view WHERE name=?', q.pop('view'))
            if not row: raise Refused('No view has that name.')
            q = {**json.loads(row[0]['query']), **q}
        if set(q) - FILTERS or not all(isinstance(v, (str, int, bool)) for v in q.values()):
            raise Refused('Unknown query filter or value.')
        with self.lock:
            n = self.latest
            pieces = {p['object']: p for p in self.pieces(n) if p['object']}
            items, states, order = self.objects(n), self.states(n)[0], self.document(n).get('order', ())
        names = {o['name']: i for i, o in items.items()}
        ids = dict.fromkeys([names[b['object']] for b in order if b.get('object') in names] + list(pieces))
        scope = set(items)
        if q.get('closure'):
            kind, _, root = str(q['closure']).partition(':')
            if kind not in ('spec', 'all') or root not in items: raise Refused('Choose a closure and an existing root.')
            edges = ('uses',) if kind == 'spec' else ('uses', 'calls', 'assumes')
            scope = closure(items, [root], edges) | set(items[root]['assumes'])
        trusted = str(q.get('trusted', '')).lower()
        if trusted not in ('', '1', '0', 'true', 'false'): raise Refused('Use trusted=1 or trusted=0.')
        needle = str(q.get('text', '')).casefold()
        dependencies = {i: set(o['uses'] + o['calls']) for i, o in items.items()}
        matches, lines = [], 0
        for i in ids:
            if i not in scope or i not in pieces: continue
            o = items[i]
            if q.get('kind') and o['kind'] != q['kind']: continue
            if q.get('state') and states[i] != q['state']: continue
            if q.get('mode') and o.get('mode') != q['mode']: continue
            if trusted and bool(o.get('trusted')) != (trusted in ('1', 'true')): continue
            if q.get('uses') and q['uses'] not in dependencies[i]: continue
            if q.get('used_by') and i not in dependencies.get(q['used_by'], ()): continue
            text = pieces[i]['statement'] + pieces[i]['body']
            if needle and needle not in text.casefold() and needle not in o['name'].casefold(): continue
            matches.append(i)
            lines += len(text.rstrip('\n').splitlines())
        return dict(ids=matches, lines=lines)
