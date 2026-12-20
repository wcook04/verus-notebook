"""Run with python3 -m unittest test_agents. No sign-in, network or model calls required."""
import json, subprocess, sys, unittest
from subprocess import CompletedProcess
from unittest.mock import Mock, patch

import agents
from store import Refused, Store


def chunks(answer, width=3):
    """Claude CLI structured output. Do not publish prose, other tools or the used list."""
    def event(kind, **fields):
        return dict(type='stream_event', event=dict(type=kind, index=1, **fields))
    yield event('content_block_start', content_block=dict(name='StructuredOutput', type='tool_use'))
    data = json.dumps(answer)
    for n in range(0, len(data), width):
        yield event('content_block_delta', delta=dict(type='input_json_delta', partial_json=data[n:n+width]))
    yield event('content_block_stop')


class Agents(unittest.TestCase):
    def setUp(self):
        s = self.s = Store(':memory:', 'verus')
        self.addCleanup(s.db.close)
        self.events = []
        s.emit = self.events.append
        self.objects = {'i': dict(name='BlockBuffer::digest_pad', check='a', uses=['j'], calls=[]),
                        'j': dict(name='blocks', check='b', uses=[], calls=[])}
        self.document = dict(passages=[dict(id='p', section='5.1.1', text='Passage.',
                                             phrases=[dict(to=[dict(object='BlockBuffer::digest_pad')])])])
        self.pieces = [dict(object='i', statement='fn digest_pad()', body='{}'),
                       dict(object='j', statement='spec fn blocks()', body='{}')]
        s.save(self.pieces, self.document, 'test', 'fixture')
        s.objects = Mock(return_value=self.objects)
        s.states = Mock(return_value=({'i': 'assumes', 'j': ''}, {}))
        s.propose, s.decide = Mock(), Mock()

    def test_migration_without_losing_active_lock(self):
        s = self.s
        s.write('DROP TABLE working')
        s.write('CREATE TABLE working(object TEXT PRIMARY KEY, by TEXT, doing TEXT, at REAL)')
        s.write("INSERT INTO working VALUES('i','Ada','reading',123)")
        agents.setup(s)
        agents.setup(s)
        self.assertEqual(agents.working(s)['i'], dict(by='Ada', doing='reading', since=123, attempt=1, of=1))
        with self.assertRaises(Refused): agents.work(s, 'i', 'resolve')
        self.assertEqual(agents.working(s)['i']['by'], 'Ada')

    def test_verus_cold_start_and_timeout_use_the_same_probe(self):
        import verification
        calls = []
        def run(args, **kw):
            if args[-1] == '--version':
                calls.append(kw['timeout'])
                if kw['timeout'] < 21: raise subprocess.TimeoutExpired(args, kw['timeout'])
                return CompletedProcess(args, 0, '', 'Verus version 1\n')
            return CompletedProcess(args, 0, '{"credential":null}')
        with patch('subprocess.run', side_effect=run):
            result = agents.status(self.s.verus)
            self.assertTrue(result['verus']['ok'])
            self.assertEqual(result['verus']['version'], verification.version_of(self.s))
            self.assertEqual(calls, [60, 60])
        with patch('subprocess.run', side_effect=subprocess.TimeoutExpired(['verus'], 60)):
            self.assertIn('60 seconds', agents.status(self.s.verus)['verus']['error'])
            self.assertIsNone(verification.version_of(self.s))

    def test_health_without_account_fields(self):
        with patch('agents.subprocess.run', side_effect=[CompletedProcess([], 0, 'Version: 1'),
                CompletedProcess([], 1, '{"loggedIn":false,"email":"private"}')]):
            health = agents.status('verus')
            self.assertTrue(health['verus']['ok'])
            self.assertEqual(health['claude'], dict(ok=False, error='not signed in', cli=agents.CLI, model=agents.MODEL))
        with patch('agents.subprocess.run', side_effect=FileNotFoundError('not found')):
            health = agents.status('missing')
            for item in health.values():
                self.assertFalse(item['ok'])
                self.assertEqual(item['error'], 'not found')

    def test_partial_answer_escapes_and_validated_result(self):
        answer = dict(used=['blocks'], answer='The postcondition of "blocks".\nℓ and \U0001f4a1')
        records = [dict(type='stream_event', event=dict(type='content_block_delta', index=2, delta=dict(text='private'))),
                   *chunks(answer, 1), dict(type='result', is_error=False, structured_output=answer)]
        deltas = []
        out = agents.stream(map(json.dumps, records), deltas.append)
        self.assertEqual(out, answer)
        self.assertGreater(len(deltas), 1)
        self.assertEqual(''.join(deltas), answer['answer'])

    def test_structured_output_retry(self):
        good = dict(answer='Valid', used=[])
        records = [*chunks(dict(answer='Unvalidated')), *chunks(good), dict(type='result', structured_output=good)]
        deltas = []
        def publish(value, reset=False):
            if reset: deltas.clear()
            deltas.append(value)
        agents.stream(map(json.dumps, records), publish)
        self.assertEqual(''.join(deltas), 'Valid')
        with self.assertRaisesRegex(Refused, 'not signed in'):
            agents.stream([json.dumps(dict(type='result', subtype='success', result='Not logged in'))], publish)
        with self.assertRaises(Refused):
            agents.stream([json.dumps(dict(type='result', is_error=True, structured_output=good))], publish)

    def test_ask_cache_bound_to_check_and_supplied_text(self):
        def answer(prompt, system, schema, publish):
            self.assertIn(agents.TERMS, system)
            self.assertIn('spec fn blocks()', prompt)
            self.assertIn('Passage.', prompt)
            self.assertNotIn('## 5. ', system)
            publish('Hello')
            return dict(answer='Hello', used=['blocks', 'unknown'])
        def ask(): return agents.ask(self.s, 'i', 'length', 'Which clause?', 'qa')
        with patch('agents.claude', side_effect=answer) as cli:
            self.assertFalse(ask()['cached'])
            cached = ask()
            self.assertTrue(cached['cached'])
            self.assertEqual((cached['object'], cached['clause']), ('i', 'length'))
            self.assertEqual(cached['used'], ['j'])
            self.assertEqual(cli.call_count, 1)
            self.assertEqual(self.events, [dict(answer=dict(id='qa', delta='Hello'))] * 2)
            self.objects['i']['check'] = 'c'
            self.assertFalse(ask()['cached'])
            self.pieces[0]['body'] = '{ /* Revised */ }'
            self.s.save(self.pieces, self.document, 'test', '')
            self.assertFalse(ask()['cached'])
            self.assertFalse(agents.ask(self.s, 'p', None, 'Which passage?')['cached'])
            self.assertEqual(cli.call_count, 4)

    @patch.object(agents, 'CLI', 'claude')
    def test_cli_stream_to_cache_and_question_version(self):
        reply = dict(answer='One message block.', used=['blocks'])
        records = [*chunks(reply), dict(type='result', is_error=False, structured_output=reply)]
        start = subprocess.Popen
        def process(args, **kwargs):
            self.assertEqual(args[args.index('--tools') + 1], '')
            self.assertIn('--strict-mcp-config', args)
            self.assertIn('--include-partial-messages', args)
            self.assertIn('--no-session-persistence', args)
            self.assertIn(agents.TERMS, args[args.index('--system-prompt') + 1])
            self.assertIn('whole_blocks', kwargs['stdin'].read())
            self.s.save(self.pieces, self.document, 'test', 'concurrent edit')
            return start([sys.executable, '-c', 'import sys; print(sys.argv[1])', '\n'.join(map(json.dumps, records))], **kwargs)
        with patch('agents.subprocess.Popen', side_effect=process):
            result = agents.ask(self.s, 'i', 'whole_blocks', 'How long?', 'q1')
        self.assertTrue(result['stale'])
        self.assertEqual(result['version'], 1)
        self.assertEqual(''.join(e['answer']['delta'] for e in self.events), reply['answer'])
        self.assertTrue(all(e['answer']['id'] == 'q1' for e in self.events))
        self.assertGreater(len(self.events), 1)
        self.assertEqual(len(self.s.rows('SELECT * FROM answer')), 1)

    @patch.object(agents, 'CLI', 'ant')
    def test_ant_health_no_credential_is_signed_out_even_with_zero_exit(self):
        for credential in (None, 'oauth', 'api_key'):
            private = json.dumps(dict(credential=credential, organization_id='private', config_dir='private'))
            with patch('agents.subprocess.run', side_effect=[CompletedProcess([], 0, 'Verus'), CompletedProcess([], 0, private)]):
                h = agents.status('verus')
                self.assertEqual(h['claude']['ok'], bool(credential))
                self.assertNotIn('private', json.dumps(h))

    @patch.object(agents, 'CLI', 'ant')
    def test_ant_stream_uses_stdin_and_validates_the_response(self):
        first = dict(answer='Two blocks. ℓ', used=['blocks'])
        def reply(args, **kw):
            self.assertIn('--stream', args)
            self.assertNotIn('blocks', ' '.join(args))
            data = json.load(kw['stdin'])
            self.assertEqual(data['model'], agents.MODEL)
            self.assertNotIn('tools', data)
            self.assertIn('whole_blocks', data['messages'][0]['content'])
            self.assertFalse(data['output_config']['format']['schema']['additionalProperties'])
            events = [dict(type='content_block_delta', delta=dict(type='thinking_delta', thinking='private'))]
            events.extend(dict(type='content_block_delta', delta=dict(type='text_delta', text=ch)) for ch in json.dumps(first))
            events.extend([dict(type='message_delta', delta=dict(stop_reason='end_turn')),dict(type='message_stop')])
            return start([sys.executable, '-c', 'import sys; print(sys.argv[1])', '\n'.join(map(json.dumps, events))], **kw)
        start = subprocess.Popen
        with patch('agents.subprocess.Popen', side_effect=reply) as p:
            a = agents.ask(self.s,'i','whole_blocks','How many?')
            self.assertEqual(a['answer'],first['answer'])
            self.assertEqual(''.join(e['answer']['delta'] for e in self.events),first['answer'])
            self.assertTrue(agents.ask(self.s,'i','whole_blocks','How many?')['cached'])
            self.assertEqual(p.call_count,1)

    @patch.object(agents, 'CLI', 'ant')
    def test_ant_cut_off_or_invalid_answers_are_never_cached(self):
        start = subprocess.Popen
        for data,stop in ((dict(answer='Some text',used=[]),'max_tokens'),(dict(answer='Some text',used='name'),'end_turn')):
            def reply(args, **kw):
                events = [dict(type='content_block_delta',delta=dict(type='text_delta', text=json.dumps(data))),
                          dict(type='message_delta', delta=dict(stop_reason=stop)),dict(type='message_stop')]
                return start([sys.executable, '-c', 'import sys; print(sys.argv[1])', '\n'.join(map(json.dumps, events))], **kw)
            with patch('agents.subprocess.Popen',side_effect=reply), self.assertRaises(Refused):
                agents.ask(self.s,'i','whole_blocks','How many?')
            self.assertTrue(self.events[-1]['answer']['reset'])
            self.assertFalse(self.s.rows('SELECT * FROM answer'))
        self.assertNotIn('private',agents._ant_error('401 Unauthorized private'))

    def test_one_line_comment_preserves_original_body(self):
        original = '{\n    let x = 0;\n\n    if x == 0 {\n        f();\n    }\n}'
        self.pieces[0]['body'] = original
        self.s.save(self.pieces, self.document, 'test', 'multiline')
        self.s.propose.return_value = dict(needs_person=False, state='proved', messages={})
        with patch('agents.claude', return_value=dict(before='if x == 0 {', comment='// The zero case.', why='Explains the branch.')) as call:
            agents.work(self.s, 'i', 'Add a one-line comment explaining this branch.')
        self.assertEqual(call.call_args.args[2]['required'], ['before', 'comment', 'why'])
        self.assertEqual(self.s.propose.call_args.args[2], original.replace('    if', '    // The zero case.\n    if'))
        self.assertFalse(agents.working(self.s))

    def test_comment_anchor_is_unique_and_in_code(self):
        code = '{\n f();\n f();\n let a = "a\n b";\n /*\n c();\n */\n g();\n}'
        for anchor in ('{', 'f();', 'b";', 'c();', 'missing'):
            with self.assertRaises(Refused):
                agents.insert_comment(code, anchor, 'A comment.')
        for comment in ('//', 'a\nb', 'a\rb', 'a\u2028b', 4):
            with self.assertRaises(Refused):
                agents.insert_comment(code, 'g();', comment)

    def test_work_retry_and_unlock(self):
        def answer(prompt, system, schema):
            self.assertIn(agents.TERMS, system)
            self.assertNotIn('## 5. ', system)
            locks.append(agents.working(self.s)['i'])
            if len(locks) > 1: self.assertIn('assertion failed', prompt)
            return dict(why='One statement.', body='{ }')
        locks = []
        self.s.propose.side_effect = [
            dict(needs_person=True, state='failed', proposal='p1', messages={'i': [dict(text='assertion failed')]}),
            dict(needs_person=False, state='assumes', messages={})]
        with patch('agents.claude', side_effect=answer):
            self.assertTrue(agents.work(self.s, 'i', 'resolve')['done'])
        self.assertEqual([(l['attempt'], l['of']) for l in locks], [(1, 4), (2, 4)])
        self.assertEqual(locks[0]['since'], locks[1]['since'])
        self.assertEqual(agents.working(self.s), {})
        self.s.decide.assert_called_once_with('p1', False, 'Verus')
        steps = agents.steps(self.s, 'i')
        self.assertEqual([s['kind'] for s in steps], ['asked', 'proposed', 'verus'] * 2)
        self.assertEqual(self.events, [dict(step=s) for s in steps])

    def test_work_leaves_a_trust_change_for_a_person(self):
        self.s.propose.return_value = dict(needs_person=True, state='assumed', proposal='p2', trust_added={'assume': 1},
                                           messages={'i': [dict(text='assume is disallowed')]})
        with patch('agents.claude', return_value=dict(why='Change.', body='{ assume(true); }')):
            result = agents.work(self.s, 'i', 'resolve')
        self.assertEqual(result['proposal'], 'p2')
        self.s.decide.assert_not_called()
        self.assertEqual(agents.steps(self.s, 'i')[-1]['text'], 'assume is disallowed')
        self.assertFalse(agents.working(self.s))

    def test_work_stops_if_edited_during_call(self):
        def edit(*args):
            self.s.save(self.pieces, self.document, 'test', 'concurrent edit')
            return dict(why='Changed.', body='{ }')
        with patch('agents.claude', side_effect=edit), self.assertRaisesRegex(Refused, 'changed'):
            agents.work(self.s, 'i', 'resolve')
        self.s.propose.assert_not_called()
        self.assertEqual(agents.steps(self.s, 'i')[-1]['kind'], 'gave_up')
        self.assertFalse(agents.working(self.s))

    def test_unavailable_cli_and_last_ten_steps(self):
        with patch('agents.claude', side_effect=Refused('not signed in')):
            with self.assertRaises(Refused): agents.ask(self.s, 'i', None, 'Question')
            for _ in range(6):
                with self.assertRaises(Refused): agents.work(self.s, 'i', 'Review')
        self.assertFalse(self.s.rows('SELECT 1 FROM answer'))
        self.assertEqual(agents.steps(self.s, 'i'), [e['step'] for e in self.events[-10:]])
        self.assertFalse(agents.working(self.s))
        self.s.propose.assert_not_called()


def live_trial():
    """Explicit opt-in. A signed-in CLI submits the selected code to the model and may incur usage charges."""
    import os, threading
    from http.client import HTTPConnection
    from pathlib import Path
    import server

    # Keep this test independent of concurrent background probes. Store.propose still runs its full checks.
    with patch.object(server.Live, 'keep_checked', lambda self: None):
        live = server.Live(':memory:', os.environ.get('VERUS', 'verus'))
    here = Path(__file__).parent / 'sha256'
    s = live.store
    source = (here / 'sha256.rs').read_text()
    document = json.loads((here / 'fips.json').read_text())
    seed = os.environ.get('VERUS_TRIAL_SEED_DB')
    if seed:
        # Exercise the packaged evidence cache, leaving the original database untouched.
        import contextlib, sqlite3
        with contextlib.closing(sqlite3.connect(Path(seed).resolve().as_uri() + '?mode=ro', uri=True)) as db:
            db.backup(s.db)
        if s.latest != 1 or s.export(1) != source or s.document(1) != document or any(
                s.rows('SELECT 1 FROM ' + table + ' LIMIT 1') for table in ('answer', 'proposal', 'working', 'step')):
            raise RuntimeError('Expected a fresh import of the bundled example.')
    else:
        s.start(source, document)
    i = s.lookup('BlockBuffer::digest_pad')
    server.Handler.live = live
    http = server.ThreadingHTTPServer(('127.0.0.1', 0), server.Handler)
    threading.Thread(target=http.serve_forever, daemon=True).start()

    def request(endpoint, **payload):
        client = HTTPConnection(*http.server_address, timeout=660)
        try:
            if payload:
                client.request('POST', '/api/' + endpoint, json.dumps(payload), {'Content-Type': 'application/json'})
            else:
                client.request('GET', '/api/' + endpoint)
            result = client.getresponse()
            return result.status, json.loads(result.read())
        finally:
            client.close()

    events = HTTPConnection(*http.server_address, timeout=660)
    try:
        status, health = request('status')
        assert status == 200 and health['verus']['ok'], health['verus']['error']
        signed_in = health['claude']['ok']
        print('Claude', health['claude'])
        if signed_in: s.check(s.latest, always=True)
        events.request('GET', '/api/events')
        stream = events.getresponse()

        def packet():
            for line in stream:
                if line.startswith(b'data: '): return json.loads(line[6:])
            raise RuntimeError('The event stream closed.')

        assert packet()['version'] == s.latest
        question = dict(object=i, clause='whole_blocks', question='What does the whole_blocks postcondition require of each message block?')
        status, result = request('ask', id='trial', **question)
        print('ask', status, result)
        if signed_in:
            assert status == 200 and result['answer'] and not result['cached']
            received = ''
            fragments = 0
            while received != result['answer']:
                part = packet().get('answer')
                if part and part['id'] == 'trial':
                    received = ('' if part.get('reset') else received) + part['delta']
                    fragments += 1
            assert request('ask', **question)[1]['cached']
            print('answer matched the stream in', fragments, 'events and was cached')
        else:
            assert status == 409 and 'not signed in' in result['error']
        status, result = request('work', object=i, task='Add a one-line comment explaining when a second message block is needed. Keep every executable and proof statement unchanged.')
        print('work', status, result)
        assert status == 200
        log = []
        while True:
            event = packet()
            if 'step' in event:
                log.append(event['step'])
                print(log[-1]['kind'], log[-1]['text'])
            if log and event.get('working') == {}: break
        assert request('object/' + i)[1]['steps'] == log[-10:]
        assert not agents.working(s)
        if signed_in:
            assert log[-1]['kind'] == 'verus' and s.rows('SELECT 1 FROM proposal')
            proposal = s.rows('SELECT * FROM proposal ORDER BY rowid DESC LIMIT 1')[0]
            report = json.loads(proposal['report'])
            print('strict', report['no_cheating']['ok'], 'outcome', proposal['outcome'], 'version', s.latest)
            assert report['no_cheating']['ok'] and not report['trust_added'] and not report['worse']
            old = s.field_text(1, i, 'body').splitlines()
            new = proposal['text'].splitlines()
            import difflib
            changes = [line for line in difflib.ndiff(old, new) if line.startswith(('+ ', '- '))]
            print('changed lines', changes)
            assert len(changes) == 1 and changes[0].startswith('+ ') and changes[0][2:].lstrip().startswith('//')
        else:
            assert [row['kind'] for row in log] == ['asked', 'gave_up']
            assert s.latest == 1 and not s.rows('SELECT 1 FROM proposal') and not s.rows('SELECT 1 FROM answer')
    finally:
        events.close()
        http.shutdown()
        http.server_close()
        s.db.close()


if __name__ == '__main__':
    if sys.argv[1:] == ['--live']: live_trial()
    else: unittest.main()
