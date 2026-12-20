"""Resolve the notebook's authored trace links against one version of the store.

The saved document uses qualified names. Only the response carries object IDs.
Coverage counts links, independent of verification and of a person's review.
"""
import hashlib


def _names(objects):
    return {o['name']: i for i, o in objects.items() if o.get('name')}


def _target(passage, phrase, link, names, objects):
    """An edit can remove a quote, a definition or just the named clause."""
    if 'text' in passage and passage['text'].count(phrase['text']) <= phrase.get('nth', 0):
        return None
    i = names.get(link.get('name') or link.get('object'))
    if i is None: return None
    key = link.get('clause')
    if key is not None and not any(c['key'] == key for c in objects[i].get('clauses', ())):
        return None
    return i


def seed_notes(document, objects):
    """Notes on trace links. Store supplies the insertion time and retains the first meaning."""
    names = _names(objects)
    rows = []
    for p in document.get('passages', ()):
        for pos, f in enumerate(p.get('phrases', ())):
            for t in f.get('to', ()):
                if not t.get('note'): continue
                i = _target(p, f, t, names, objects)
                if i is None: continue
                key = t.get('clause')
                anchor = '\0'.join((p['id'], str(pos), i, key or ''))
                note_id = 'trace-' + hashlib.sha256(anchor.encode()).hexdigest()[:24]
                rows.append(dict(id=note_id, object=i, clause=key, passage=p['id'], phrase=pos,
                                 start=None, end=None, text=t['note'], by='Notebook annotations',
                                 meaning=objects[i].get('meaning', objects[i].get('hash'))))
    return rows


def _review(roots, objects, readings):
    """Use the most recent reading of each item, including its wording as in Live.about_now."""
    for o in objects.values(): o['read'] = None
    for row in readings:
        o = objects.get(row['object'])
        if o is None or o['read'] is not None: continue
        current = row['meaning'] == o.get('meaning', o.get('hash')) and row['saw'] == o.get('words')
        o['read'] = dict(by=row['person'], at=row['at'], current=current)
    for root in roots:
        # Match the page's specClosure: include the root, follow uses, never body calls.
        seen, pending = {root}, [root]
        while pending:
            for i in objects[pending.pop()].get('uses', ()):
                if i in objects and i not in seen:
                    seen.add(i)
                    pending.append(i)
        read = [objects[i]['read'] for i in seen if objects[i]['read'] is not None]
        current = sum(r['current'] for r in read)
        objects[root]['review'] = dict(closure=len(seen), read=current, stale=len(read) - current)


def enrich(document, objects, readings=()):
    """Mutate a fresh document and its ID-keyed code objects before serialising the response.

    A passage requirement needs at least one resolved trace on each constituent phrase.
    A phrase requirement needs one on that phrase. An assumption is a trace, recorded
    separately. A 'not stated' annotation alone leaves a requirement uncovered.
    """
    names = _names(objects)
    roots = document.get('root', [])
    if isinstance(roots, str): roots = [roots]
    document['root'] = [names[r] for r in roots if r in names]
    _review(document['root'], objects, readings)
    for o in objects.values():
        for clause in o.get('clauses', ()): clause['standard'] = []
    unresolved, gaps, assumptions, assumed_only, relations = [], [], [], [], {}
    total = 0

    def count(req, groups):
        nonlocal total
        if not req: return
        total += 1
        if not groups or any(not group for group in groups):
            gaps.append(req['id'])
        if any('assumed' in group for group in groups):
            assumptions.append(req['id'])
            if all(group == {'assumed'} for group in groups): assumed_only.append(req['id'])

    for p in document.get('passages', ()):
        p['kind'] = 'passage'
        groups = []
        for pos, f in enumerate(p.get('phrases', ())):
            group = set()
            for t in f.get('to', ()):
                name, key = t.get('name') or t.get('object'), t.get('clause')
                i = _target(p, f, t, names, objects)
                t.update(object=i, name=name, clause=key)
                relation = t.get('relation')
                if i is None and (name or relation != 'not stated'):
                    problem = dict(passage=p['id'], phrase=f['text'], name=name)
                    if key is not None: problem['clause'] = key
                    unresolved.append(problem)
                    continue
                if relation: relations[relation] = relations.get(relation, 0) + 1
                if relation == 'not stated': continue
                group.add(relation)
                if key is not None:
                    clause = next(c for c in objects[i]['clauses'] if c['key'] == key)
                    ref = dict(passage=p['id'], phrase=pos)
                    if ref not in clause['standard']: clause['standard'].append(ref)
            count(f.get('requirement'), [group])
            groups.append(group)
        count(p.get('requirement'), groups)
    unlinked = [dict(object=i, clause=c['key']) for i, o in objects.items()
                for c in o.get('clauses', ()) if not c['standard']]
    document['unresolved'] = unresolved
    document['coverage'] = dict(requirements=total, linked=total - len(gaps),
                                unlinked_requirements=gaps, unlinked_clauses=unlinked,
                                assumed_requirements=assumptions, assumed_only_requirements=assumed_only,
                                relations=relations)
    return document
