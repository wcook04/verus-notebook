"""Finite tests of a specific notebook text, kept separate from Verus proof results."""
import hashlib
import json
import os
import re
import subprocess
import tempfile
import time
from pathlib import Path

import verus_reader as reader
from sha256.run import spec_eval

HERE = Path(__file__).resolve().parent
EVIDENCE = HERE / 'sha256' / 'evidence.json'
TABLES = """
CREATE TABLE IF NOT EXISTS tested(key TEXT PRIMARY KEY, runs INTEGER, counterexamples INTEGER, at REAL, changes TEXT, error TEXT);
CREATE TABLE IF NOT EXISTS kat(source_hash TEXT, name TEXT, source TEXT, message TEXT, digest TEXT,
                              by TEXT, ok INTEGER, seconds REAL, actual TEXT, error TEXT, PRIMARY KEY(source_hash, name));
CREATE TABLE IF NOT EXISTS mutant(id TEXT, grp TEXT, description TEXT, old TEXT, new TEXT, object TEXT,
                                 verus TEXT, failed TEXT, source_hash TEXT, reason TEXT, PRIMARY KEY(source_hash, id));
"""

NIST = 'https://csrc.nist.gov/CSRC/media/Projects/Cryptographic-Standards-and-Guidelines/documents/examples/SHA256.pdf'


def fingerprint(source):
    return hashlib.sha256(source.encode()).hexdigest()


def vectors():
    """ASCII messages. The two NIST results are constants, independent of the executable and the spec."""
    yield 'empty', 'hashlib.sha256', '', hashlib.sha256(b'').hexdigest()
    yield 'abc', NIST, 'abc', 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'
    yield ('two blocks', NIST, 'abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq',
           '248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1')
    for length in (55, 56, 63, 64, 119, 120):
        msg = 'a' * length
        yield f'{length} bytes', 'hashlib.sha256', msg, hashlib.sha256(msg.encode()).hexdigest()


def known_answers(source):
    """Evaluate the actual spec, including edited definitions. Never treat an evaluator failure as a match."""
    ev = spec_eval.Evaluator(source, reader.code_only(source))
    for name, ref, message, expected in vectors():
        start = time.monotonic()
        actual = error = None
        try:
            data = spec_eval.Seq.of(message.encode(), True)
            value = ev.call_spec('digest', [data])
            if not isinstance(value, spec_eval.Seq):
                raise spec_eval.Unsupported('digest did not produce a sequence')
            actual = bytes(value).hex()
        except (spec_eval.Unsupported, spec_eval.Undefined, ArithmeticError, LookupError, RecursionError, ValueError, TypeError) as e:
            error = str(e)
        yield dict(name=name, source=ref, message=message, digest=expected, by='spec_eval.py',
                   ok=actual == expected, seconds=time.monotonic() - start, actual=actual, error=error)


def kat_source(source):
    def seq(data):
        return 'seq![' + ', '.join(f'{b}u8' for b in data) + ']'
    checks = ['\nverus! {']
    for i, (_, _, message, expected) in enumerate(vectors()):
        checks.append(f'proof fn known_answer_{i}() {{ assert(digest({seq(message.encode())}) == '
                      f'{seq(bytes.fromhex(expected))}) by (compute_only); }}')
    return source + '\n'.join(checks) + '\n}\n'


def compute_answers(source, verus):
    """Run all nine digest equalities in Verus. The timing field is per-function SMT time."""
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / 'vectors.rs'
        file.write_text(kat_source(source))
        proc = subprocess.run([verus, '--crate-type', 'lib', '--verify-root', '--verify-function',
                               'known_answer_*', '--output-json', '--time-expanded', '--rlimit', '5', str(file)],
                              cwd=tmp, capture_output=True, text=True, timeout=180)
    try:
        report = json.loads(proc.stdout)
        functions = {f['def-path']: f for m in report['times-ms']['smt']['smt-run-module-times']
                     for f in m['function-breakdown'] if f['def-path'].startswith('known_answer_')}
        totals = report['verification-results']
    except (ValueError, KeyError) as exc:
        raise RuntimeError(proc.stderr or 'missing known-answer results') from exc
    cases = list(vectors())
    if proc.returncode or totals.get('verified') != len(cases) or totals.get('errors') != 0 or len(functions) != len(cases):
        raise RuntimeError(proc.stderr or f'incomplete known-answer check: {totals}')
    rows = []
    for i, (name, ref, message, expected) in enumerate(cases):
        f = functions[f'known_answer_{i}']
        rows.append(dict(name=name, source=ref, message=message, digest=expected, by='by (compute_only)',
                         ok=f['success'], seconds=f['time-micros'] / 1e6,
                         actual=expected if f['success'] else None, error=None))
    return rows


def change(source, altered):
    """Locate one substitution, including its containing item and both complete source lines."""
    at = next((i for i, (x, y) in enumerate(zip(source, altered)) if x != y), min(len(source), len(altered)))
    if source == altered: raise ValueError('mutant did not change the source')
    start = source.rfind('\n', 0, at) + 1
    end, other = len(source), len(altered)
    while end > at and other > at and source[end - 1] == altered[other - 1]:
        end -= 1
        other -= 1
    stop = source.find('\n', end)
    if stop < 0: stop = len(source)
    old, new = source[start:stop], altered[start:other + stop - end]
    prop = next((name for name, p in reader.properties(source).items() if p['start'] <= at < p['end']), None)
    if not prop:
        items = re.findall(r'\b(?:fn|static|const)\s+(\w+)', reader.code_only(source)[:at])
        if not items: raise ValueError(f'no source item at {at}')
        prop = items[-1]
    return prop, old, new


def failure_target(objects, names, f):
    """Verus reports a failed precondition under the caller. Use the resolved calls to credit the right clause."""
    caller, key = names.get(f['object']), f['clause']
    target = caller
    if caller and key:
        candidates = []
        if any(c['key'] == key and c['role'] == 'ensures' for c in objects[caller]['clauses']):
            candidates.append(caller)
        for callee in objects[caller]['calls']:
            if any(c['key'] == key and c['role'] == 'requires' for c in objects.get(callee, {}).get('clauses', [])):
                candidates.append(callee)
        # No credit for an ambiguous name, even when the caller has a clause with the same key.
        target = candidates[0] if len(candidates) == 1 else None
    return dict(object=target, name=objects[target]['name'] if target else f['object'],
                clause=key, reported=f['object'])


def mutation_rows(text, abc, runs, results):
    """Only failed_proof_notes attribute rejection to a clause. A proof failure can have no named clause."""
    rows = []
    for (group, description, altered), result in zip(runs, results, strict=True):
        _, errors, notes, diagnostics, _, failures = result
        owner, old, new = change(abc if group == 'definition' else text, altered)
        failed = []
        for note in notes:
            function, sep, clause = note.rpartition(': ')
            if not sep: raise ValueError(f'unrecognized failed clause: {note}')
            failed.append(dict(object=function, clause=clause))
        labelled = {f['object'] for f in failed}
        failed.extend(dict(object=name, clause=None) for name in sorted(set(failures) - labelled))
        reason = next((s for s in diagnostics if 'resource limit' not in s), diagnostics[0] if diagnostics else None)
        # A timeout or an unreadable mutation is not evidence that a contract rejects it.
        if not errors and not diagnostics: verdict = 'accepted'
        elif notes or (failures and (not reason or 'resource limit' not in reason)) or 'evaluates to false' in (reason or ''):
            verdict = 'rejected'
        else: verdict = 'inconclusive'
        rows.append(dict(id=group + '-' + fingerprint(description)[:12], grp=group, description=description,
                         old=old, new=new, object=owner, verus=verdict, failed=failed, reason=reason))
    return sorted(rows, key=lambda r: r['verus'])


def summary(report):
    """A count of tested inputs is never a count of clauses or of distinct minimized examples."""
    error = next((c.get('reason') or 'Clause was not evaluated.' for c in report.get('clauses', [])
                  if c['status'] == 'not evaluated'), None)
    if not report.get('runs') or not report.get('clauses'):
        error = error or report.get('error') or 'No input exercised the contract.'
    return dict(runs=report.get('runs', 0), counterexamples=report.get('counterexamples', 0),
                changes=report.get('changes', []), at=time.time(), error=error)


def baseline_tests(text):
    """The optional offline Rust fixture is populated by sha256/run/fetch.py."""
    if not (HERE / 'sha256/run/vendor').is_dir(): return {}
    from sha256.run import examples
    reports = {r['name']: summary(r) for r in examples.assumptions(text, tries=400)['contracts']}
    for name in reader.properties(text):
        reports[name] = summary(examples.tried(text, name))
    return reports


def record_mutants(path, text, abc, runs, results, verus=None):
    """Write results from build.py --check atomically, including accepted and inconclusive edits."""
    verus = verus or os.environ.get('VERUS', 'verus')
    rows = mutation_rows(text, abc, runs, results)
    kats = compute_answers(text, verus)
    tests = baseline_tests(text)
    data = dict(source_hash=fingerprint(text), abc_hash=fingerprint(abc), mutants=rows, kats=kats, tested=tests)
    tmp = path.with_suffix('.json.tmp')
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')
    tmp.replace(path)
    print(f"{sum(r['ok'] for r in kats)}/{len(kats)} known answers checked by Verus (compute_only).")
    print(f"{len(tests)} contracts run against concrete inputs." if tests else 'Rust fixture missing. Run sha256/run/fetch.py to enable property tests.')
    for name, result in tests.items():
        if result['error'] or result['counterexamples']: print(name, result)
    return (all(r['verus'] == 'rejected' for r in rows) and all(r['ok'] for r in kats)
            and all(not r['error'] and not r['counterexamples'] for r in tests.values()))


def manifest(source_hash):
    if EVIDENCE.exists():
        data = json.loads(EVIDENCE.read_text())
        if data['source_hash'] == source_hash: return data
    return {}


def test_key(objects, i):
    """A test executes callees. Their bodies matter even when only their contracts affect the proof."""
    seen, pending = set(), [i]
    while pending:
        j = pending.pop()
        if j in seen or j not in objects: continue
        seen.add(j)
        pending.extend(objects[j]['calls'])
    return fingerprint(json.dumps([(objects[j]['name'], objects[j]['check'], objects[j]['words']) for j in sorted(seen)]))


def save_test(store, key, result):
    store.db.execute('INSERT OR REPLACE INTO tested VALUES(?,?,?,?,?,?)',
                     (key, result['runs'], result['counterexamples'], result['at'], json.dumps(result['changes']), result['error']))


def examples_of(report, trusted):
    out, ordinal = [], {}
    for c in report.get('clauses', []):
        role = {'given': 'requires', 'then': 'ensures'}.get(c['role'], c['role'])
        ordinal[role] = ordinal.get(role, 0) + 1
        if role != 'ensures' or c['status'] != 'failed': continue
        if trusted:
            out.append(dict(clause=f'{role} {ordinal[role]}', line=c['text'], example=c['example']))
        else: out.append(dict(clause=c['key'], example=c['example']))
    return out


def try_out(store, n):
    """Cache all tested calls. Keep the example messages read by Store.states under their old key."""
    if not store.runner or not store.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']: return False
    source, objects = store.export(n), store.objects(n)
    saved = manifest(fingerprint(source)).get('tested', {})
    props = reader.properties(source)
    known = {r['key'] for r in store.rows('SELECT key FROM tested WHERE error IS NULL')}
    changed, assumptions = False, None
    for i, o in objects.items():
        trusted = o['kind'] == 'assumption'
        if not trusted and o['name'] not in props: continue
        key = test_key(objects, i)
        if key in known: continue
        if store.latest != n: break
        result, examples = saved.get(o['name']), []
        if not result or result['counterexamples'] or result['error']:
            try:
                if trusted:
                    if assumptions is None:
                        assumptions = {r['name']: r for r in store.runner.assumptions(source, tries=400)['contracts']}
                    report = assumptions.get(o['name'], {})
                else:
                    report = store.runner.tried(source, o['name'])
                result = summary(report)
                examples = examples_of(report, trusted)
            except (Exception, SystemExit) as exc:
                result = summary(dict(error=f'{type(exc).__name__}: {exc}'))
        with store.lock, store.db:
            save_test(store, key, result)
            if not result['error'] or examples:
                store.db.execute('INSERT OR REPLACE INTO tried VALUES(?,?,?)',
                                 (o['check'], json.dumps(examples), result['at']))
        changed |= bool(examples)
    return changed


def enrich(store, n, document, out):
    """Attach a receipt only to the exact source that produced it. An edit invalidates old mutant links."""
    objects = store.objects(n)
    names = {o['name']: i for i, o in objects.items() if i in out}
    if not store.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']: return
    source = store.export(n)
    digest = fingerprint(source)
    data = manifest(digest)
    tests = {r['key']: r for r in store.rows('SELECT * FROM tested')}
    props = reader.properties(source)
    for name, i in names.items():
        if test := data.get('tested', {}).get(name):
            if test_key(objects, i) not in tests:
                with store.lock, store.db: save_test(store, test_key(objects, i), test)
        else:
            if objects[i]['kind'] != 'assumption' and name not in props: continue
            row = tests.get(test_key(objects, i))
            if not row: continue
            test = dict(runs=row['runs'], counterexamples=row['counterexamples'], at=row['at'],
                        changes=json.loads(row['changes']), error=row['error'])
        if test.get('error'): out[i]['test_error'] = test['error']
        if not test.get('error') or test['counterexamples']:
            out[i]['tested'] = {k: v for k, v in test.items() if k != 'error'}

    if 'digest' in names and 'sha256' in names:
        saved = store.rows('SELECT * FROM kat WHERE source_hash=? ORDER BY rowid', digest)
        if not saved or data.get('kats') and saved[0]['by'] != data['kats'][0]['by']:
            answers = data.get('kats') or list(known_answers(source))
            with store.lock, store.db:
                for answer in answers:
                    store.db.execute('INSERT OR REPLACE INTO kat VALUES(?,?,?,?,?,?,?,?,?,?)',
                                     (digest, *[answer[k] for k in ('name','source','message','digest','by','ok','seconds','actual','error')]))
            saved = store.rows('SELECT * FROM kat WHERE source_hash=? ORDER BY rowid', digest)
        rows = [dict(r, time_basis='solver' if r['by'] == 'by (compute_only)' else 'wall') for r in saved]
        document['kats'] = dict(passed=sum(r['ok'] for r in rows), of=len(rows))
        out[names['digest']]['kats'] = rows
    existing = store.rows('SELECT * FROM mutant WHERE source_hash=? ORDER BY verus, rowid', digest)
    rows = []
    if 'mutants' in data:
        for r in data['mutants']:
            failures = [failure_target(objects, names, f) for f in r['failed']]
            rows.append(dict(r, object=names.get(r['object']), name=r['object'], failed=failures))
        payload = [(r['id'], r['grp'], r['description'], r['old'], r['new'], r['object'], r['verus'],
                    json.dumps(r['failed']), digest, r['reason']) for r in rows]
        if payload != [tuple(r) for r in existing]:
            with store.lock, store.db:
                store.db.execute('DELETE FROM mutant WHERE source_hash=?', (digest,))
                store.db.executemany('INSERT INTO mutant VALUES(?,?,?,?,?,?,?,?,?,?)', payload)
    elif existing:
        # A database remains readable even if its checkout now carries a newer receipt.
        for saved in existing:
            row = dict(saved)
            row.pop('source_hash')
            row['name'] = objects.get(row['object'], {}).get('name')
            row['failed'] = json.loads(row['failed'])
            rows.append(row)
    else: return

    totals = {}
    for r in rows:
        if i := r['object']:
            count = totals.setdefault(i, dict(planted=0, rejected=0))
            count['planted'] += 1
            count['rejected'] += int(r['verus'] == 'rejected')
        if r['verus'] == 'rejected':
            for f in r['failed']:
                for c in out.get(f['object'], {}).get('clauses', []):
                    if c['key'] == f['clause']: c.setdefault('rejects', []).append(r['id'])
    for i in names.values():
        out[i]['mutants'] = totals.get(i, dict(planted=0, rejected=0))
        for c in out[i].get('clauses', []): c.setdefault('rejects', [])
    document['mutants'] = rows
