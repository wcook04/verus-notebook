#!/usr/bin/env python3
"""Serve the store locally, or export the bundled proof as a static reader.

  server.py [--port 8731] [--db sha256/store.db] [--verus verus]      fips.json and sha256.rs are read in if the store is empty
"""
import argparse, hashlib, json, os, queue, re, threading, time, traceback
from urllib.parse import unquote, urlsplit, parse_qsl
import evidence, nodes, requirements, verification
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import agents, sys
from store import Refused, Store
from verus_reader import code_only

HERE = Path(__file__).resolve().parent
TYPES = {'.html': 'text/html', '.css': 'text/css', '.js': 'text/javascript', '.woff2': 'font/woff2', '.svg': 'image/svg+xml', '.json': 'application/json'}


def hints(body):
    """Ranges of a body that only the prover reads. Verus erases them, so what is left is the code that runs."""
    body, out, i = code_only(body), [], 0
    while m := re.compile(r'\n[ \t]*(proof\s*\{|let ghost\b|hide\(|reveal\(|assert\(|assert forall\b|broadcast use\b|invariant\b|decreases\b)').search(body, i):
        a, j, depth = m.start(), m.start(1), 0
        loop = m[1] in ('invariant', 'decreases')
        while j < len(body):
            c = body[j]
            if loop and not depth and c == '{' and body[:j].rstrip()[-1:] in (',', ')') : break
            depth += (c in '([{') - (c in ')]}')
            j += 1
            if not loop and not depth and (c == ';' or c == '}' and m[1].startswith('proof')): break
        if loop: j = len(body[:j].rstrip())
        out.append([a, j]); i = max(j, m.end())
    return out


def runner():
    """The code that runs RustCrypto's published packages on examples, if they have been fetched (sha256/run/fetch.py)."""
    if not (HERE / 'sha256/run/vendor').exists(): return None
    sys.path.insert(0, str(HERE / 'sha256/run')); import examples
    return examples


class Live:
    """Keeps the newest version checked and tells every open page what changed."""
    def __init__(self, db, verus):
        self.listeners, self.wake = set(), threading.Event()
        self.store = Store(db, verus, self.tell, runner())
        self.store.emit = self.emit
        self.cache = None
        self.import_error = None
        self.stopping = threading.Event()
        self.worker = threading.Thread(target=self.keep_checked, daemon=True)
        self.worker.start()

    def open_notebook(self, source, document):
        """Keep saved work and diagnostics available if the initial import cannot run."""
        health = verification.verus_status(self.store.verus)
        self.import_error = None
        if health['ok']:
            try:
                self.store.open_notebook(Path(source).read_text(), json.loads(Path(document).read_text()))
            except (Refused, OSError, ValueError) as e:
                self.import_error = f'Notebook import failed. {e}'
            else:
                self.wake.set()
        else:
            self.import_error = f"Verus unavailable. {health['error']} Restart after reconnecting the drive."
        if self.import_error: print(self.import_error, file=sys.stderr)

    def close(self):
        """Stop background work before closing SQLite or removing a disposable store."""
        self.stopping.set()
        self.wake.set()
        self.store.stop_checks()
        self.worker.join()
        self.store.db.close()

    def emit(self, payload):
        for q in list(self.listeners): q.put(payload)

    def response(self):
        # Versions alone miss a completed proof, a saved note and edits by another connection.
        s = self.store
        with s.lock:
            stamp = lambda: (s.latest, s.db.total_changes, s.rows('PRAGMA data_version')[0][0], bool(s.running))
            if self.cache is None or self.cache[0] != stamp():
                data = json.dumps(self.document(), separators=(',', ':'), ensure_ascii=False).encode()
                tag = f'"{s.latest}-{hashlib.sha256(data).hexdigest()}"'
                self.cache = stamp(), tag, data
            return self.cache[1:]

    def tell(self):
        self.wake.set(); news = self.news()
        for q in list(self.listeners): q.put(news)

    def news(self):
        with self.store.lock: return self.news_of(self.store.latest)  # nobody can edit in between, so the marks and the version number agree

    def news_of(self, n):
        if not n: return {}
        states, messages = self.store.states(n)
        return dict(version=n, states=states, messages=messages, checking=bool(self.store.running), compiles=self.compiles(n),
                    working=agents.working(self.store), run=verification.latest(self.store, n, earlier=True),
                    proposals=self.store.proposals())

    def compiles(self, n):
        v = self.store.rows('SELECT resolved, problem FROM version WHERE n=?', n)[0]
        return bool(v['resolved'] or not v['problem'])

    def keep_checked(self):
        while True:
            self.wake.wait(); self.wake.clear()
            if self.stopping.is_set(): return
            try:
                n = self.store.latest
                if n and ('recheck' in self.store.states(n)[0].values() or not self.store.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']):
                    self.store.check(n); self.say(n)
                if n and n == self.store.latest and not self.wake.is_set():
                    before = self.store.db.total_changes
                    changed = self.store.try_out(n)
                    if changed or before != self.store.db.total_changes: self.say(n, refresh=True)
                if n and n == self.store.latest and not self.wake.is_set():
                    self.store.confirm(n)
                    self.say(n, refresh=True)
                if n and n == self.store.latest and not self.wake.is_set() and self.store.probe(n): self.say(n, refresh=True)
                if n and n == self.store.latest and not self.wake.is_set() and self.store.scan_removable(n, self.wake.is_set):
                    self.say(n, refresh=True)
            except Exception: traceback.print_exc()

    def say(self, n, refresh=False):
        news = self.news()
        if refresh and n == news.get('version'): news['refresh'] = True
        for q in list(self.listeners): q.put(news)

    def document(self):
        with self.store.lock: return self.document_of(self.store.latest)

    def document_of(self, n):
        s = self.store
        objects, text, document = s.objects(n), {p['object']: p for p in s.pieces(n) if p['object']}, s.document(n)
        states, _ = s.states(n)
        used_by = {i: [j for j, o in objects.items() if i in o['uses'] + o['calls'] and j != i] for i in objects}
        names = {o['name']: i for i, o in objects.items()}
        claimed = s.claimed_ids()
        out = {}
        for i, o in objects.items():
            if i not in text: continue
            statement, body = text[i]['statement'], text[i]['body']
            off = len(statement)
            erased = [[a - off, b - off] for a, b, _ in o.get('ghost', []) if off <= a < b <= off + len(body)]
            out[i] = dict(o, id=i, hash=o['meaning'], statement=statement, body=body, state=states[i],
                          hints=[[0, len(body)]] if o['kind'] == 'lemma' and body else erased if 'ghost' in o else hints(body),
                          used_by=used_by[i])
            if i in claimed: out[i]['claims'] = s.claims(i, n)
        requirements.enrich(document, out, s.rows('SELECT * FROM reading ORDER BY at DESC'))
        nodes.enrich(document, out)
        document['examined'] = s.findings(out)
        document['notes'] = s.notes(n)
        document['removable_lines'] = s.removable(n, out)
        document['run'] = verification.enrich(s, n, out)
        evidence.enrich(s, n, document, out)
        for o in out.values():
            for key in ('scope', 'check', 'meaning', 'words', 'own', 'path'): o.pop(key, None)
        for p in document.pop('passages'): out[p['id']] = p
        blocks = [b.get('passage') or names.get(b.get('object')) for b in document.pop('order')]
        placed = set(blocks)
        rest = [i for i in text if i not in placed]
        s.decorate_history(n, out)
        document.update(self.news_of(n))
        document.setdefault('title', '')
        document.setdefault('source', '')
        return dict(document, blocks=[b for b in blocks if b in out], rest=rest, objects=out)

    def about(self, i):
        with self.store.lock:
            i = self.store.lookup(i)
            item = json.loads(self.response()[1])['objects'][i]
            return dict(self.about_now(i), id=i, name=item['name'], hash=item['hash'], item=item,
                        claims=self.store.claims(i), steps=agents.steps(self.store,i))

    def about_now(self, i):
        """`specification`: the items an object's specification mentions, then the items those mention, level by level. `body`: the items its body
        mentions. `assumes`: the trusted contracts and unproved items reached through every body it calls."""
        s = self.store; n = s.latest; objects = s.objects(n)
        if i not in objects: return dict(changed=[])
        level, todo = {i: 0}, [i]
        while todo:
            j = todo.pop(0)
            for u in objects[j]['uses']:
                if u not in level: level[u] = level[j] + 1; todo.append(u)
        changed, last = [], None
        for r in s.rows('SELECT m.version, m.record, v.by, v.at, v.why FROM meaning m JOIN version v ON v.n=m.version WHERE m.object=? ORDER BY m.version', i):
            o = json.loads(r['record'])
            if last and o['meaning'] != last['meaning']: changed.append(dict(version=r['version'], by=r['by'], at=r['at'], why=r['why'], itself=o['own'] != last['own']))
            last = o
        read = [dict(by=r['person'], at=r['at'], current=r['meaning'] == objects[i]['meaning'] and r['saw'] == objects[i]['words']) for r in s.rows('SELECT * FROM reading WHERE object=? ORDER BY at', i)]
        direct = [j for j, o in objects.items() if i in o['uses'] + o['calls'] and j != i]
        return dict(specification=[[j for j in level if level[j] == d] for d in range(1, max(level.values()) + 1)], body=objects[i]['calls'], assumes=objects[i]['assumes'],
                    used_by=direct, all_used_by=[j for j in objects if i in s.beneath(objects, j)], changed=changed, read=read)


class Handler(BaseHTTPRequestHandler):
    live = None
    def log_message(self, *a): pass

    def reply(self, value, status=200, kind='application/json', tag=None):
        data = value if isinstance(value, bytes) else json.dumps(value).encode()
        if tag and self.headers.get('If-None-Match') == tag:
            self.send_response(304)
            self.send_header('ETag', tag)
            self.end_headers()
            return
        self.send_response(status)
        if tag: self.send_header('ETag', tag)
        self.send_header('Content-Type', kind + ('; charset=utf-8' if kind.startswith(('text', 'application')) else ''))
        self.send_header('Content-Length', str(len(data))); self.send_header('Cache-Control', 'private, no-cache' if tag else 'no-store'); self.end_headers(); self.wfile.write(data)

    def do_GET(self):
        url = urlsplit(self.path)
        s, path, q = self.live.store, url.path, dict(parse_qsl(url.query))
        try:
            if path == '/api/document' and not s.latest:
                return self.reply(dict(error=self.live.import_error or 'Waiting for import.'), 503)
            if path == '/api/document':
                tag, data = self.live.response()
                return self.reply(data, tag=tag)
            if path.startswith('/api/object/'): return self.reply(self.live.about(unquote(path[len('/api/object/'):])))
            if path == '/api/status':
                status = agents.status(s.verus)
                if self.live.import_error: status['import_error'] = self.live.import_error
                return self.reply(status)
            if path == '/api/history': return self.reply(s.history(q.get('before'), min(500, int(q.get('limit', 50)))))
            if path == '/api/diff': return self.reply(s.diff(int(q['from']), int(q['to'])))
            if path == '/api/query': return self.reply(s.query(q))
            if path == '/api/views': return self.reply(s.views())
            if path == '/api/proposals': return self.reply(s.proposals(q.get('decided') == '1'))
            if path == '/api/export':
                n = int(q.get('version', s.latest))
                if n < 1 or n > s.latest: raise Refused('Unknown version.')
                return self.reply(s.export(n).encode(), kind='text/plain')
            if path == '/api/events': return self.events()
            file = (HERE / 'page' / (path.lstrip('/') or 'index.html')).resolve()
            if HERE / 'page' in file.parents and file.is_file(): return self.reply(file.read_bytes(), kind=TYPES.get(file.suffix, 'application/octet-stream'))
            self.reply(dict(error='Nothing here.'), 404)
        except (BrokenPipeError, ConnectionResetError): pass
        except Refused as e: self.reply(dict(error=str(e)), 404)
        except (KeyError, TypeError, ValueError) as e: self.reply(dict(error=str(e)), 400)

    def events(self):
        q = queue.Queue(); self.live.listeners.add(q)
        self.send_response(200); self.send_header('Content-Type', 'text/event-stream'); self.send_header('Cache-Control', 'no-store'); self.end_headers()
        try:
            news, prior = self.live.news(), None
            while True:
                if news and 'states' in news:
                    full = news
                    if prior and news['version'] == prior['version']:
                        changed = lambda key, default: {k: news[key].get(k,default) for k in prior[key].keys() | news[key].keys()
                                                         if prior[key].get(k) != news[key].get(k)}
                        news = dict(news, delta=True, states=changed('states', None), messages=changed('messages', []))
                    prior = full
                self.wfile.write(f'data: {json.dumps(news)}\n\n'.encode() if news else b': still here\n\n'); self.wfile.flush()
                try: news = q.get(timeout=15)
                except queue.Empty: news = None
        except (BrokenPipeError, ConnectionResetError): pass
        finally: self.live.listeners.discard(q)

    def do_DELETE(self):
        path = urlsplit(self.path).path
        if self.headers.get('Origin', f'http://{self.headers["Host"]}') != f'http://{self.headers["Host"]}':
            return self.reply(dict(error='Use this notebook to delete notes.'), 403)
        if not path.startswith('/api/note/'): return self.reply(dict(error='Nothing here.'), 404)
        try: self.live.store.delete_note(path.rsplit('/',1)[1])
        except Refused as e: return self.reply(dict(error=str(e)), 404)
        self.reply({})

    def do_POST(self):
        # Only this page and programs on this machine: a web page elsewhere can't send JSON here without the browser asking first.
        if self.headers.get('Content-Type', '').split(';')[0] != 'application/json' or self.headers.get('Origin', f'http://{self.headers["Host"]}') != f'http://{self.headers["Host"]}':
            return self.reply(dict(error='Send JSON from this page or this machine.'), 403)
        s, path = self.live.store, self.path
        try:
            q = json.loads(self.rfile.read(int(self.headers.get('Content-Length', 0))) or b'{}')
            if not isinstance(q, dict): raise ValueError('Expected a JSON object.')
            if path == '/api/note': return self.reply(s.add_note(q))
            if path == '/api/context': return self.reply(s.context(q['object'], int(q['at'])))
            if path == '/api/eval': return self.reply(s.evaluate(q['expr']))
            if path == '/api/rename': return self.reply(dict(version=s.rename(q['object'],q['to'],q['by'])))
            if path == '/api/move': return self.reply(dict(version=s.move(q['object'], q.get('after'), q.get('by','reader'))))
            if path == '/api/views': return self.reply(s.save_view(q['name'], q['query'], q['by']))
            if path == '/api/edit':
                n = s.edit(q['object'], q['field'], q['text'], q['by'], q.get('why', ''))
                return self.reply(dict(version=n, recheck=[i for i, x in s.states(n)[0].items() if x == 'recheck']))
            if path == '/api/add': return self.reply(s.add(q['after'], q['text'], q['by']))
            if path == '/api/remove': return self.reply(dict(version=s.remove(q['object'], q['by'])))
            if path == '/api/go-to': return self.reply(dict(version=s.go_to(q['version'], q['by'])))
            if path == '/api/propose': return self.reply(s.propose(q['object'], q['field'], q['text'], q['by'], q.get('why', '')))
            if path.startswith('/api/proposals/'): s.decide(path.rsplit('/', 1)[1], q['accept'], q['by']); return self.reply({})
            if path == '/api/working': s.work_on(q['object'], q['by'], q.get('doing', '')); return self.reply({})
            if path == '/api/read': s.read(q['object'], q['by']); return self.reply({})
            if path == '/api/holds': return self.reply(s.holds(q['object'], int(q['at']), q['claim'], by=q.get('by'), person=q.get('person','reader')))
            if path == '/api/ask': return self.reply(agents.ask(s, q['object'], q.get('clause'), q['question'], q.get('id')))
            if path == '/api/work':
                agents.validate_work(s, q['object'], q['task'])
                threading.Thread(target=self.work, args=(s, q['object'], q['task']), daemon=True).start(); return self.reply({})
            self.reply(dict(error='Nothing here.'), 404)
        except Refused as e: self.reply(dict(error=str(e)), 409)
        except (TypeError, ValueError) as e: self.reply(dict(error=str(e)), 400)
        except KeyError as e: self.reply(dict(error=f'The request has no field {e}.'), 400)

    @staticmethod
    def work(store, i, task):
        try: agents.work(store, i, task)
        except Refused: pass  # stored as a gave_up step
        except Exception: traceback.print_exc()


def export_site(destination, verus):
    """Build a read-only site from the public inputs, never a user's saved database."""
    import shutil
    import subprocess

    if destination.exists():
        raise FileExistsError(f'Choose a new directory for the site: {destination}')
    live = Live(':memory:', verus)
    try:
        store = live.store
        n = store.start((HERE / 'sha256/sha256.rs').read_text(), json.loads((HERE / 'sha256/fips.json').read_text()))
        store.check(n)
        doc = live.document()
        strict = (doc['run'] or {}).get('no_cheating') or {}
        if not strict.get('ok') or 'recheck' in doc['states'].values():
            raise Refused('A successful full --no-cheating run is required for publication.')
        for i, item in doc['objects'].items():
            if item['kind'] != 'passage':
                item['about'] = live.about_now(i)
    finally:
        live.close()

    # Only version-controlled browser assets and notices belong in the deployment.
    files = subprocess.check_output(['git', 'ls-files', '-z', 'page', ':!page/test'], cwd=HERE).decode().split('\0')
    destination.mkdir(parents=True)
    for name in filter(None, files):
        relative = Path(name).relative_to('page')
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(HERE / name, target)
    for name in ('LICENSE', 'NOTICE'):
        shutil.copyfile(HERE / name, destination / name)
    (destination / '.nojekyll').touch()
    (destination / 'document.json').write_text(json.dumps(doc, ensure_ascii=False, separators=(',', ':')))
    page = destination / 'index.html'
    html = page.read_text().replace('<html lang="en">', '<html lang="en" data-snapshot>')
    page.write_text(html.replace('<title>Notebook</title>', '<title>A Verus notebook for SHA-256</title>'))
    print(doc['run']['summary'], destination)


def main():
    a = argparse.ArgumentParser(); a.add_argument('--port', type=int, default=8731); a.add_argument('--db', default=str(HERE / 'sha256/store.db'))
    a.add_argument('--verus', default=os.environ.get('VERUS', 'verus')); a.add_argument('--source', default=str(HERE / 'sha256/sha256.rs')); a.add_argument('--document', default=str(HERE / 'sha256/fips.json'))
    a.add_argument('--export-site', type=Path, metavar='NEW_DIRECTORY', help='Export a static reader for the bundled proof and exit')
    o = a.parse_args()
    if o.export_site:
        return export_site(o.export_site, o.verus)
    # A second launch must not clear the running server's work locks or migrate its database.
    with ThreadingHTTPServer(('127.0.0.1', o.port), Handler) as server:
        live = Live(o.db, o.verus)
        try:
            live.store.write('DELETE FROM working')
            live.open_notebook(o.source, o.document)
            Handler.live = live
            print(f'http://localhost:{server.server_port}', flush=True)
            server.serve_forever()
        except KeyboardInterrupt:
            pass
        finally:
            live.close()


if __name__ == '__main__':
    main()
