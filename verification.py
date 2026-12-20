"""Record Verus's own evidence alongside, independently of, the notebook's item states.

A timing row is a function. A "verified" is a successful query (e.g. an
isolated loop, a bit-vector assertion, the main proof). Verus logs each query's
owner in AIR. Read those headers during the same run; do not keep the solver
inputs or try to infer a count from Rust syntax.
"""
from collections import Counter
import json
import re
import signal
import shutil
import subprocess
import time

import verus_reader as reader


SCHEMA = """
CREATE TABLE IF NOT EXISTS run(
  id INTEGER PRIMARY KEY, version INTEGER, started REAL, seconds REAL,
  args TEXT, verus TEXT, summary TEXT, verified INTEGER, errors INTEGER,
  partial INTEGER, no_cheating TEXT, notes TEXT, unassigned INTEGER);
CREATE INDEX IF NOT EXISTS run_scope ON run(partial, version, id);
CREATE TABLE IF NOT EXISTS run_item(
  run INTEGER, object TEXT, check_key TEXT, counted INTEGER, micros INTEGER, rlimit INTEGER,
  clauses TEXT, PRIMARY KEY(run, object));
CREATE INDEX IF NOT EXISTS run_cache ON run_item(object, check_key, run);
"""


def _json(s):
    try:
        data = json.loads(s)
        if isinstance(data, dict):
            return data
    except ValueError:
        pass
    return {}


def _summary(results):
    # --output-json suppresses the text line. Format the two reported numbers
    # exactly as this Verus release does; never fill in numbers on early exit.
    if 'verified' not in results or 'errors' not in results:
        return None
    line = f"verification results:: {results['verified']} verified, {results['errors']} errors"
    return line if results.get('is-verifying-entire-crate', True) else line + ' (partial verification with `--verify-*`)'


def _strict_result(code, results, err):
    ok = code == 0 and results.get('success') is True and results.get('is-verifying-entire-crate') is True
    first = next((d for d in map(_json, err.splitlines()) if d.get('level') == 'error'), {})
    message = first.get('rendered') or first.get('message') or err.strip() or 'Verus returned no full verification result.'
    return dict(ok=ok, summary=_summary(results), error=None if ok else message)


def strict(store, source):
    """A trial on unpublished text must never populate a saved version's run or result."""
    code, out, err, _ = store.verify(source, '--no-cheating')
    return _strict_result(code, _json(out).get('verification-results', {}), err)


def _notes(store, n, source, err):
    offsets = [0] + [m.end() for m in re.finditer('\n', source)]
    for d in map(_json, err.splitlines()):
        for msg in [d, *d.get('children', [])]:
            if msg.get('level') != 'note':
                continue
            note = dict(text=msg['message'], object=None, start=None, end=None)
            for span in sorted(msg.get('spans', []), key=lambda s: not s.get('is_primary')):
                if not span['file_name'].endswith('subject.rs') or not 1 <= span['line_start'] <= span['line_end'] <= len(offsets):
                    continue
                a = offsets[span['line_start'] - 1] + span['column_start'] - 1
                b = offsets[span['line_end'] - 1] + span['column_end'] - 1
                i, start = store.locate(n, a)
                j, end = store.locate(n, max(a, b - 1))
                if i and i == j:
                    note.update(object=i, start=start, end=end + (b > a))
                    break
            yield note


def _queries(directory, counts, failed):
    """AIR repeats the owner before each check, even in a separate prover's file.
    A recommends check is a diagnostic follow-up, never an additional proof.
    """
    for path in directory.glob('*.air'):
        owner = None
        # A new edit may stop the verifier mid-write. Incomplete logs
        # belong to a cancelled run and must not break the next one.
        with path.open(errors='replace') as lines:
            for line in lines:
                if line.startswith((';; Function-Def ', ';; Spec-Termination ')):
                    owner = line.split(' ', 2)[2].strip()
                elif line.startswith(';; Function-Recommends '):
                    failed.add(line.removeprefix(';; Function-Recommends ').strip())
                    owner = None
                elif line.startswith('(check-valid') and owner:
                    counts[owner] += 1
                    owner = None


def _keys(details, key):
    return {note.partition(':')[0] for note in details.get(key, [])}


def failed_clauses(out, name):
    """Names in Verus's JSON, independent of diagnostic text and display locations."""
    report = _json(out) if isinstance(out, str) else out
    return _keys(report.get('func-details', {}).get(reader.CRATE + '::' + name, {}), 'failed_proof_notes')


def _items(report, objects, counts, failed, partial, incomplete=False):
    total = report['verification-results']['verified']
    ids = {o['name']: i for i, o in objects.items()}
    paths = {o['path']: i for i, o in objects.items()}
    rows = []
    smt = report.get('times-ms', {}).get('smt', {})
    for module in smt.get('smt-run-module-times', []):
        for f in module['function-breakdown']:
            name = f['function']
            i = ids.get(name.removeprefix(reader.CRATE + '::')) or paths.get(name) or ids.get(f.get('def-path'))
            # --verify-function emits zero-cost "success" rows for all the
            # functions it skipped, even those whose postconditions are false.
            if not i or (partial and name not in counts):
                continue
            details = report.get('func-details', {}).get(name, {})
            # A call contributes its callee's preconditions to the caller's
            # obligations. Labels can share a key, even within one report.
            errors = set(details.get('failed_proof_notes', []))
            explicit = set(details.get('obligation_proof_notes', []))
            rejected = (name in failed and report['verification-results'].get('errors', 0) > 0) or not f['success'] or bool(errors)
            # A resource failure or the --multiple-errors ceiling can leave
            # unreported failures. In either case no positive verdict follows.
            other = None if rejected and (not errors or incomplete) else 'verified'
            status = {label: 'failed' if label in errors else other for label in sorted(explicit | errors)}
            rows.append(dict(object=i, check_key=objects[i]['check'], counted=counts[name],
                             rejected=rejected, micros=f['time-micros'], rlimit=f['rlimit'], clauses=json.dumps(status)))
    # Never attribute an ambiguous success. One failed function can have
    # several queries. Its share is known exactly when it is the only such
    # function, or when the number of failures matches the number of owners.
    rejected = [r for r in rows if r['rejected']]
    remaining = total - sum(r['counted'] for r in rows if not r['rejected'])
    for row in rejected:
        if len(rejected) == report['verification-results'].get('errors'):
            row['counted'] = max(0, row['counted'] - 1)
        elif len(rejected) == 1 and sum(counts.values()) == total + report['verification-results'].get('errors', 0):
            row['counted'] = max(0, remaining)
        else:
            row['counted'] = 0
    if sum(r['counted'] for r in rows) > total:
        for row in rows:
            row['counted'] = 0
    return rows, total - sum(r['counted'] for r in rows)


def verus_status(verus):
    """The installed wrapper can take tens of seconds to start the first time."""
    path = shutil.which(str(verus)) or str(verus)
    result = dict(path=path, version=None, ok=False, error=None)
    try:
        p = subprocess.run([path, '--version'], text=True, capture_output=True, timeout=60)
        version = (p.stdout or p.stderr).strip()
        if not p.returncode and version:
            result.update(ok=True, version=version)
        else:
            result['error'] = version[:300] or f'Verus exited with status {p.returncode}.'
    except subprocess.TimeoutExpired:
        result['error'] = 'Verus did not report its version within 60 seconds. Check the drive and try again.'
    except OSError as e:
        result['error'] = str(e)
    return result


def version_of(store):
    return verus_status(store.verus)['version']


def run(store, n, source, *extra):
    """Record a Store.check call; return the same tuple as Store.verify.

    Full runs request strict mode first. Old files may be readable only
    without it. Keep the rejection and first error next to the ordinary
    result. A partial question cannot be asked with --no-cheating.
    """
    partial = '--verify-function' in extra
    args = [*extra, '--log', 'air']
    if '--time-expanded' not in args:
        args.append('--time-expanded')
    if not partial:
        args.append('--no-cheating')
    strict_status = None
    while True:
        counts, failed = Counter(), set()
        started, tick = time.time(), time.monotonic()
        answer = store.verify(source, *args, logs=lambda path: _queries(path, counts, failed))
        seconds = time.monotonic() - tick
        code, out, err, _ = answer
        if code == -signal.SIGTERM:
            return answer
        report = _json(out)
        results = report.get('verification-results', {})
        if '--no-cheating' in args:
            strict_status = _strict_result(code, results, err)
        items, unassigned = [], None
        notes = list(_notes(store, n, source, err))
        if 'verified' in results and code in (0, 1):
            incomplete = any('--multiple-errors' in note['text'] for note in notes)
            items, unassigned = _items(report, store.objects(n), counts, failed, partial, incomplete)
        version = version_of(store) if code >= 0 else None
        full_args = ['--crate-type', 'lib', '--crate-name', reader.CRATE, '--output-json',
                     '--log-dir', '<temporary>', '--log', 'vir', *args, '--error-format=json', 'subject.rs']
        with store.lock, store.db:
            saved = store.db.execute(
                'INSERT INTO run(version,started,seconds,args,verus,summary,verified,errors,partial,no_cheating,notes,unassigned) '
                'VALUES(?,?,?,?,?,?,?,?,?,?,?,?)',
                (n, started, seconds, json.dumps(full_args), version, _summary(results), results.get('verified'),
                 results.get('errors'), partial, json.dumps(strict_status), json.dumps(notes), unassigned))
            store.db.executemany(
                'INSERT INTO run_item VALUES(:run,:object,:check_key,:counted,:micros,:rlimit,:clauses)',
                (dict(r, run=saved.lastrowid) for r in items))
        if '--no-cheating' in args and code == 1 and 'verified' not in results and results.get('encountered-vir-error'):
            args.remove('--no-cheating')
            continue
        return answer


def latest(store, n, *, earlier=False):
    condition = '<=' if earlier else '='
    rows = store.rows(f'SELECT * FROM run WHERE partial=0 AND version{condition}? ORDER BY version DESC, id DESC LIMIT 1', n)
    if not rows:
        return None
    row = dict(rows[0])
    for column in ('args', 'no_cheating', 'notes'):
        row[column] = json.loads(row[column])
    return dict(row, current=row['version'] == n, summary_source='verification-results')


def enrich(store, n, out):
    """Join the newest applicable result to each public item by object and check key."""
    full = latest(store, n, earlier=True)
    # Look up each *current* check key via run_cache. A cancelled edit or
    # an unreadable version has no applicable measurements, even though the
    # page can still be showing the previous version's resolved objects.
    rows = store.rows("""
        SELECT i.* FROM meaning m JOIN version v ON v.n=m.version
        JOIN run_item i ON i.rowid=(
            SELECT j.rowid FROM run_item j JOIN run r ON r.id=j.run
            WHERE j.object=m.object AND j.check_key=json_extract(m.record,'$.check')
              AND r.version<=m.version ORDER BY j.run DESC LIMIT 1)
        WHERE m.version=? AND v.resolved=1""", n)
    measured = {r['object']: r for r in rows}
    for i in out:
        if out[i].get('kind') == 'passage':
            continue
        r = measured.get(i)
        out[i]['counted'] = r['counted'] if r else 0
        out[i]['cost'] = dict(micros=r['micros'], rlimit=r['rlimit']) if r else None
        obligations = json.loads(r['clauses']) if r else {}
        out[i]['obligations'] = [dict(label=k, verus=v) for k, v in obligations.items()]
        for clause in out[i].get('clauses', []):
            # The preconditions here are assumed, even if a callee's
            # precondition has exactly the same label as one of them.
            label = clause['key'] + (': ' + clause['words'] if clause.get('words') else '')
            clause['verus'] = obligations.get(label) if clause['role'] in ('ensures', 'then') else None
    return full
