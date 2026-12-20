"""Run with VERUS=... python3 -m unittest test_store. These tests run Verus."""
import json, os, random, re, tempfile, threading, time, unittest
from pathlib import Path
from store import Refused, Store

HERE = Path(__file__).resolve().parent
SOURCE = (HERE / 'examples/rustcrypto/release_0_12_0.rs').read_text()
VERUS = os.environ.get('VERUS', 'verus')
GREEN = ('proved', 'assumes')
# (object, field, from, to): code bugs, specification edits, assumption edits, harmless edits, broken syntax
EDITS = [('digest_pad', 'body', 'pos - 1 < suffix.len()', 'pos - 1 <= suffix.len()'), ('digest_pad', 'body', 'buf.fill(0);\n', ''),
         ('len64_padding_be', 'body', '0x80', '0x01'), ('big_endian', 'statement', '(n % 256) as u8', '(n % 255) as u8'),
         ('zeros', 'statement', '0u8', '1u8'), ('fewest_zeros', 'statement', 'tail_bytes + 1 + 8', '1 + 8 + tail_bytes'),
         ('get_pos', 'statement', 'position < 64', 'position < 56'), ('reset', 'statement', '.len() == 0', '.len() == 1'),
         ('message_bits', 'statement', '512 * earlier_blocks', '512 * earlier_blocks + 0'), ('digest_pad', 'body', 'let pos =', 'let pos  ='),
         ('size', 'body', 'BS::USIZE', 'BS::USIZE +'), ('joined_blocks_are_padded', 'body', 'reveal_with_fuel(joined, 3);', ''),
         ('digest_pad', 'statement', 'suffix@.len() == 8', 'suffix@.len() == 4'), ('pad_with_zeros', 'body', 'self.reset();', '')]


def named(store, short):
    return next(i for i, o in store.objects().items() if o['name'].split('::')[-1] == short)


class Live(unittest.TestCase):
    SOURCE = SOURCE
    PROVED = {'joined_blocks_are_padded', 'default', 'size', 'pad_with_zeros', 'digest_pad', 'len64_padding_be'}

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        self.store = Store(Path(self.tmp.name) / 's.db', VERUS); self.addCleanup(self.store.db.close)
        self.store.start(self.SOURCE, dict(passages=[], order=[]))

    def swap(self, short, field, a, b):
        i = named(self.store, short)
        piece = next(p for p in self.store.pieces(self.store.latest) if p['object'] == i)
        if a not in piece[field]: return None
        self.store.edit(i, field, piece[field].replace(a, b, 1), 'test'); return i

    def state(self):
        return {self.store.objects()[i]['name'].split('::')[-1]: s for i, s in self.store.states()[0].items()}

    def test_import_then_export_gives_the_same_bytes(self):
        self.assertEqual(self.store.export(), self.SOURCE)

    def test_green_goes_at_once_from_the_edit_and_all_that_relied_on_it_and_stays_elsewhere(self):
        self.store.check(1)
        self.assertEqual({n for n, s in self.state().items() if s in GREEN},
                         self.PROVED)
        self.swap('digest_pad', 'body', 'pos - 1 < suffix.len()', 'pos - 1 <= suffix.len()')
        s = self.state()
        self.assertEqual((s['digest_pad'], s['len64_padding_be'], s['pad_with_zeros']), ('recheck', 'recheck', 'assumes'))
        self.store.check(self.store.latest); s = self.state()
        self.assertEqual((s['digest_pad'], s['len64_padding_be'], s['pad_with_zeros']), ('failed', 'blocked', 'assumes'))
        self.store.go_to(1, 'test'); self.store.resolve(self.store.latest)
        self.assertEqual(self.state()['len64_padding_be'], 'assumes')  # known already, so green without asking again

    def test_rewording_is_not_rechecked_and_a_rename_keeps_its_id(self):
        self.store.check(1); i = named(self.store, 'zeros')
        self.store.edit(i, 'statement', '/// Nothing but zero bytes.\npub open spec fn zeros(count: int) -> Seq<u8> {\n    Seq::new(count as nat, |i: int| 0u8)\n}', 'test')
        self.store.resolve(self.store.latest)
        self.assertEqual(self.state()['len64_padding_be'], 'assumes')
        whole = self.store.export().replace('fewest_zeros', 'least_zeros')
        old = named(self.store, 'fewest_zeros')
        n = self.store.save([dict(p, statement=p['statement'].replace('fewest_zeros', 'least_zeros'), body=p['body'].replace('fewest_zeros', 'least_zeros'))
                             for p in self.store.pieces(self.store.latest)], self.store.document(), 'test', 'rename')
        self.store.resolve(n)
        self.assertEqual((self.store.export(), named(self.store, 'least_zeros')), (whole, old))

    def test_text_that_does_not_parse_fails_where_the_mistake_is(self):
        self.store.check(1); self.swap('size', 'body', 'BS::USIZE', 'BS::USIZE +'); self.store.check(self.store.latest); s = self.state()
        self.assertEqual((s['size'], s['digest_pad'], s['pad_with_zeros']), ('failed', 'blocked', 'assumes'))

    def test_an_agent_may_change_a_proof_but_not_what_is_promised(self):
        self.store.check(1); body = lambda i: next(p['body'] for p in self.store.pieces(self.store.latest) if p['object'] == i)
        i = named(self.store, 'pad_with_zeros')
        ok = self.store.propose(i, 'body', body(i).replace('let mut res', '// a note\n        let mut res'), 'agent', 'tidy')
        self.assertFalse(ok['needs_person']); self.assertIn('// a note', self.store.export())
        j = named(self.store, 'get_pos'); before = self.store.export()
        statement = next(p['statement'] for p in self.store.pieces(self.store.latest) if p['object'] == j)
        no = self.store.propose(j, 'statement', statement.replace('position < 64', 'position < 56'), 'agent', 'makes the proof easier')
        names = {self.store.objects()[x]['name'].split('::')[-1] for x in no['changes']['trust']}
        self.assertTrue(no['needs_person']); self.assertEqual(names, {'digest_pad', 'len64_padding_be'}); self.assertEqual(self.store.export(), before)
        k = named(self.store, 'len64_padding_be')
        cheat = self.store.propose(k, 'body', body(k).replace('proof {', 'proof { admit();', 1), 'agent', 'fixed the proof')
        self.assertTrue(cheat['needs_person']); self.assertEqual(self.store.export(), before)

    def test_a_failing_attempt_to_mend_a_failing_proof_is_not_accepted(self):
        i = self.swap('digest_pad', 'body', 'buf.fill(0);\n', ''); self.store.check(self.store.latest); before = self.store.export()
        body = next(p['body'] for p in self.store.pieces(self.store.latest) if p['object'] == i)
        tried = self.store.propose(i, 'body', body.replace('let pos =', 'let pos  ='), 'agent', 'nothing useful')
        self.assertTrue(tried['needs_person']); self.assertEqual((tried['state'], self.store.export()), ('failed', before))

    def test_random_edits_in_any_order_end_where_a_cold_check_ends(self):
        rng, tried = random.Random(int(os.environ.get('SEED', 1))), 0
        for _ in range(int(os.environ.get('ROUNDS', 4))):
            self.store.go_to(1, 'test')
            for step in rng.sample(EDITS, rng.randint(2, 5)):
                if not self.swap(*step): continue
                tried += 1
                if rng.random() < .6: self.store.check(self.store.latest)  # sometimes the next edit comes first
                else: self.store.resolve(self.store.latest)
            n = self.store.latest; self.store.check(n)
            if not self.store.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved']: continue
            with tempfile.TemporaryDirectory() as tmp:
                cold = Store(Path(tmp) / 'c.db', VERUS); cold.start(self.store.export(), dict(passages=[], order=[])); cold.check(1, always=True)
                want = {cold.objects()[i]['name']: s for i, s in cold.states()[0].items()}
            self.assertEqual({self.store.objects()[i]['name']: s for i, s in self.store.states()[0].items()}, want)
        print(f'{tried} edits')


class Macro(Live):
    """The same tests on the file whose contracts are written with property!, and some of its own."""
    SOURCE = (HERE / 'sha256/padding.rs').read_text()
    PROVED = {'joined_blocks_are_padded', 'default', 'size', 'pad_with_zeros', 'digest_pad', 'len64_padding_be', 'equal_if_equal_everywhere',
              'pad_with_zeros_equals_original', 'digest_pad_equals_original', 'original_blocks_imply_clauses',
              'clauses_imply_original_blocks', 'joined_two', 'len64_padding_be_equals_original'}

    def test_each_block_is_one_object_with_named_clauses(self):
        o = {v['name'].split('::')[-1]: v for v in self.store.objects().values()}
        self.assertFalse({'precondition', 'postcondition'} & set(o))
        self.assertEqual([c['key'] for c in o['len64_padding_be']['clauses'] if c['role'] == 'ensures'],
                         ['tail_is_prefix', 'one_bit', 'zeros', 'length', 'zero_bytes_under_64', 'whole_blocks', 'earlier_blocks_unchanged'])

    def test_a_code_bug_is_reported_at_the_named_clause(self):
        for short, a, b, clause in [('digest_pad', 'pos - 1 < suffix.len()', 'pos - 1 <= suffix.len()', 'one_block'),
                                    ('len64_padding_be', '0x80', '0x01', 'one_bit'), ('digest_pad', 'buf.fill(0);\n', '', 'zeros')]:
            with self.subTest(clause):
                self.store.go_to(1, 'test'); i = self.swap(short, 'body', a, b); self.store.check(self.store.latest)
                states, messages = self.store.states()
                self.assertEqual(states[i], 'failed'); self.assertIn(clause, [m['clause'] for m in messages[i]])

    def test_a_guarantee_that_says_nothing_loses_its_green_though_verus_accepts_it(self):
        self.store.check(1); self.assertTrue(self.store.probe(1)); self.assertFalse(self.store.probe(1))
        self.assertEqual({n for n, s in self.state().items() if s in GREEN}, self.PROVED)
        whole = self.store.export(); a = whole.rindex('\n\n', 0, whole.index('proof fn len64_padding_be_equals_original')) + 2; whole = whole[:a] + '} // verus!\n'
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        s = self.store = Store(Path(tmp.name) / 't.db', VERUS); self.addCleanup(s.db.close); s.start(whole, dict(passages=[], order=[])); s.check(1)
        i = self.swap('len64_padding_be', 'statement', '[padded[tail_len] == 0x80]', '[padded[tail_len] == 0x80 || padded[tail_len] != 0x80]')
        s.check(s.latest); self.assertEqual(self.state()['len64_padding_be'], 'assumes')
        s.probe(s.latest); self.assertEqual((s.states()[0][i], [m['clause'] for m in s.states()[1][i]]), ('hollow', ['one_bit']))

    def test_brackets_in_comments_and_unfinished_text_lose_no_object(self):
        i = named(self.store, 'digest_pad'); body = next(p['body'] for p in self.store.pieces(1) if p['object'] == i); all = set(self.store.objects())
        for note in (' // x', "\n        // it's", ' /* a } */', ' /* { /* ( */ */', ' // {\n'):
            with self.subTest(note):
                self.store.edit(i, 'body', body[:-1].rstrip() + note + '}', 'test'); self.store.resolve(self.store.latest)
                self.assertEqual({p['object'] for p in self.store.pieces(self.store.latest) if p['object']}, all)
                self.store.edit(i, 'body', body, 'test'); self.assertTrue(self.store.resolve(self.store.latest)); self.assertEqual(self.store.export(), self.SOURCE)

    def test_no_report_puts_an_earlier_versions_green_on_newer_text(self):
        from server import Live as Server
        with tempfile.TemporaryDirectory() as tmp:
            live = Server(Path(tmp) / 'l.db', VERUS); s = live.store; s.start(self.SOURCE, dict(passages=[], order=[])); s.check(1)
            i = named(s, 'digest_pad'); body = next(p['body'] for p in s.pieces(1) if p['object'] == i); stop = threading.Event(); wrong = []
            def watch():
                while not stop.is_set():
                    for got in (live.news(), live.document()):
                        if got['version'] % 2 == 0 and got['states'][i] in GREEN: wrong.append(got['version'])
            watchers = [threading.Thread(target=watch) for _ in range(3)]; [w.start() for w in watchers]
            for _ in range(60):  # even versions hold the bug, odd ones the real code
                s.edit(i, 'body', body.replace('pos - 1 < suffix.len()', 'pos - 1 <= suffix.len()') if s.latest % 2 else body, 'test'); time.sleep(.02)
            stop.set(); [w.join() for w in watchers]; live.close()
            self.assertEqual(wrong, [])

    def test_a_claim_can_be_asked_at_a_line_and_leaves_nothing_behind(self):
        i = named(self.store, 'digest_pad'); body = next(p['body'] for p in self.store.pieces(1) if p['object'] == i)
        after = lambda line: body.index(line) + len(line)
        for line, claim, want in [('buf[pos] = delim;', 'pos < 64', 'true'), ('buf[pos] = delim;', 'pos == 64', 'false'), ('buf[pos] = delim;', 'pos < 56', 'unproved'), ('} else {', 'pos < 56', 'true')]:
            with self.subTest(claim): self.assertEqual(self.store.holds(i, after(line), claim)['answer'], want)
        for claim in ('pos <', 'posn < 3', 'true); admit(', 'pos'):
            with self.subTest(claim), self.assertRaises(Refused): self.store.holds(i, after('buf[pos] = delim;'), claim)
        self.assertEqual((self.store.latest, self.store.export()), (1, self.SOURCE))

    def test_a_failure_comes_with_an_example_and_a_false_assumption_is_refuted(self):
        from server import runner
        self.store.runner = runner()
        if not self.store.runner: self.skipTest('run sha256/run/fetch.py first')
        self.store.check(1); self.assertFalse(self.store.try_out(1)); self.assertEqual({n for n, s in self.state().items() if s in GREEN}, self.PROVED)
        i = self.swap('digest_pad', 'body', 'pos - 1 < suffix.len()', 'pos - 1 <= suffix.len()'); n = self.store.latest; self.store.check(n)
        self.assertTrue(self.store.try_out(n)); m = next(m for m in self.store.states()[1][i] if m['clause'] == 'one_block')
        self.assertEqual(m['example']['sentence'], 'Counterexample: `tail_len = 55`, `blocks.len() = 2`.')
        self.store.go_to(1, 'test'); j = self.swap('get_pos', 'statement', 'position < 64', 'position < 60'); n = self.store.latest; self.store.check(n)
        self.assertEqual(self.state()['len64_padding_be'], 'assumes')  # Verus alone believes it
        self.store.try_out(n); s = self.state()
        self.assertEqual((s['get_pos'], s['digest_pad'], s['len64_padding_be'], s['pad_with_zeros']), ('refuted', 'blocked', 'blocked', 'assumes'))
        self.assertIn('`self.data().len() = 60`', self.store.states()[1][j][0]['example']['sentence'])


class Cells(unittest.TestCase):
    """Adding and deleting cells."""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        self.store = Store(Path(self.tmp.name) / 's.db', VERUS)
        self.store.start((HERE / 'sha256/sha256.rs').read_text(), json.loads((HERE / 'sha256/fips.json').read_text()))

    def order(self): return [b.get('object') or b.get('passage') for b in self.store.document()['order']]

    def test_a_cell_goes_in_below_its_neighbour_and_comes_out_leaving_the_text_usable(self):
        before, names = self.order(), {o['name'] for o in self.store.objects().values()}
        # after a plain definition, and after one written with property! inside an impl
        for after, name in (('Ch', 'cell_one'), ('BlockBuffer::digest_pad', 'cell_two')):
            i = next(i for i, o in self.store.objects().items() if o['name'] == after); ids = set(self.store.objects())
            r = self.store.add(i, f'spec fn {name}(x: int) -> int {{ x + 1 }}\n\nproof fn {name}_grows(x: int) ensures {name}(x) > x {{}}', 'test')
            self.assertEqual(len(r['added']), 2); self.assertTrue(ids <= set(self.store.objects()))
            at = self.order().index(after); self.assertEqual(self.order()[at + 1:at + 3], [name, name + '_grows'])
        self.store.check(self.store.latest); states = {self.store.objects()[i]['name']: s for i, s in self.store.states()[0].items()}
        self.assertEqual((states['cell_one_grows'], states['cell_two_grows']), ('proved', 'proved'))
        self.assertIn(states['Sha256VarCore::finalize'], GREEN)
        find = lambda n: next(i for i, o in self.store.objects().items() if o['name'] == n)
        with self.assertRaisesRegex(Refused, 'referenced by cell_one_grows'): self.store.remove(find('cell_one'), 'test')
        for n in ('cell_one_grows', 'cell_one', 'cell_two_grows', 'cell_two'): self.store.remove(find(n), 'test')
        self.assertEqual((self.order(), {o['name'] for o in self.store.objects().values()}), (before, names))
        self.assertNotRegex(self.store.export(), r'verus! \{\s*\}')

    def test_a_cell_can_hold_a_function_with_named_guarantees(self):
        text = '''property! {
    /// One more.
    fn up(x: u32) -> (y: u32)

    requires { "room: there is room for one more" => [x < 100], }
    ensures { "one_more: the result is one more than x" => [y == x + 1], }
    implementation { x + 1 }
}'''
        for after in ('Ch', 'BlockBuffer::digest_pad'):
            source = self.store.export(); i = next(i for i, o in self.store.objects().items() if o['name'] == after)
            new, = self.store.add(i, text, 'test')['added']; self.store.check(self.store.latest)
            self.assertEqual([c['key'] for c in self.store.objects()[new]['clauses']], ['room', 'one_more'])
            self.assertEqual((self.store.states()[0][new], self.store.states()[0][i] if after != 'Ch' else 'assumes'), ('proved', 'assumes'))
            self.store.remove(new, 'test'); self.store.check(self.store.latest)
            self.assertEqual({o['name'] for o in self.store.objects().values() if o['name'] == 'up'}, set())

    def test_a_cell_that_cant_be_read_or_holds_nothing_changes_nothing(self):
        i, n = named(self.store, 'Ch'), self.store.latest
        for text in ('spec fn broken( {', '// only a comment', '}', 'spec fn Ch(x: u32) -> u32 { x }', ''):
            with self.assertRaises(Refused, msg=text): self.store.add(i, text, 'test')
        self.assertEqual(self.store.latest, n)

    def test_every_cell_nothing_uses_can_be_deleted_or_is_refused_whole(self):
        done = []
        for i, o in list(self.store.objects().items()):
            if any(i in x['uses'] + x['calls'] for x in self.store.objects().values()): continue
            source = self.store.export()
            try: self.store.remove(i, 'test')
            except Refused: self.assertEqual(self.store.export(), source); continue
            done.append(o['name']); self.assertNotIn(i, self.store.objects())
            self.store.go_to(1, 'test'); self.store.resolve(self.store.latest); self.assertIn(i, self.store.objects())
        self.assertTrue(done); print(len(done), 'deleted:', ', '.join(done))


class Stopped(unittest.TestCase):
    def test_half_a_reading_is_not_a_reading(self):
        with tempfile.TemporaryDirectory() as tmp:
            s = Store(Path(tmp) / 's.db', VERUS); s.start(SOURCE, dict(passages=[], order=[])); all = set(s.objects())
            i = named(s, 'digest_pad'); body = next(p['body'] for p in s.pieces(1) if p['object'] == i)
            n = s.edit(i, 'body', body.replace('let pos =', 'let pos  ='), 'test')
            # a Verus that is stopped by the next keystroke while it writes down what it read
            stub = Path(tmp) / 'verus'; whole = Path(tmp) / 'whole.vir'
            stub.write_text(f'#!/bin/bash\nwhile [ "$1" != --log-dir ]; do shift; done\n{VERUS} --crate-type lib --crate-name subject --no-verify --log-dir "$2" --log vir "${{@: -1}}" >/dev/null 2>&1\n'
                            f'cp "$2/crate.vir" {whole}; head -n 200 {whole} > "$2/crate.vir"; kill -TERM $$\n'); stub.chmod(0o755)
            s.verus = str(stub); self.assertFalse(s.resolve(n)); self.assertTrue(whole.exists())
            self.assertIsNone(s.rows('SELECT problem FROM version WHERE n=?', n)[0]['problem'])
            self.assertEqual(set(s.objects()), all)
            s.verus = VERUS; self.assertTrue(s.resolve(n)); self.assertEqual(set(s.objects()), all)

    def test_an_edit_stops_the_search_for_empty_guarantees(self):
        with tempfile.TemporaryDirectory() as tmp:
            s = Store(Path(tmp) / 's.db', VERUS); s.start(SOURCE, dict(passages=[], order=[])); s.check(1)
            learnt = []; t = threading.Thread(target=lambda: learnt.append(s.probe(1))); t.start()
            while not s.running: time.sleep(.01)
            time.sleep(.5); i = named(s, 'digest_pad'); body = next(p['body'] for p in s.pieces(1) if p['object'] == i); at = time.time()
            s.edit(i, 'body', body.replace('let pos =', 'let pos  ='), 'test'); t.join()
            self.assertLess(time.time() - at, 1); self.assertEqual((learnt, s.rows('SELECT * FROM probed')), ([False], []))
            self.assertTrue(s.resolve(2)); s.check(2); self.assertTrue(s.probe(2))


class Joined(unittest.TestCase):
    """The whole of SHA-256: compression reaches the final theorem only through a trait."""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(); self.addCleanup(self.tmp.cleanup)
        self.store = Store(Path(self.tmp.name) / 'store.db', VERUS)
        self.store.start((HERE / 'sha256/sha256.rs').read_text(), json.loads((HERE / 'sha256/fips.json').read_text()))
        self.store.check(1)
        self.ids = {o['name']: i for i, o in self.store.objects().items()}

    def change(self, name, field, a, b):
        i = self.ids[name]; p = next(p for p in self.store.pieces(self.store.latest) if p['object'] == i)
        self.assertEqual(p[field].count(a), 1)
        self.store.edit(i, field, p[field].replace(a, b), 'test')

    def state(self, *names):
        states = self.store.states()[0]
        return [states[self.ids[n]] for n in names]

    def test_the_final_theorem_rests_on_compression(self):
        CHAIN = ('compress_u32', 'compress', 'Compressor::call', 'Sha256VarCore::finalize')
        self.assertEqual(self.state(*CHAIN), ['proved', 'assumes', 'assumes', 'assumes'])
        objects = self.store.objects(); final = objects[self.ids['Sha256VarCore::finalize']]
        self.assertEqual(len(final['assumes']), sum(bool(o['trusted']) for o in objects.values()))
        self.change('compress_u32', 'body', 'state[5] = state[5].wrapping_add(f);', 'state[5] = f;')
        self.store.resolve(self.store.latest)
        self.assertNotIn(self.state('Sha256VarCore::finalize')[0], GREEN)  # before Verus has answered
        self.store.check(self.store.latest)
        self.assertEqual(self.state(*CHAIN), ['failed', 'blocked', 'blocked', 'blocked'])
        self.assertEqual(self.state('BlockBuffer::len64_padding_be'), ['assumes'])  # padding does not use it
        self.store.go_to(1, 'test'); self.store.check(self.store.latest)
        self.assertEqual(self.state(*CHAIN), ['proved', 'assumes', 'assumes', 'assumes'])

    def test_what_a_trait_promises_is_part_of_what_its_users_mean(self):
        before = self.store.objects()
        name = 'Compress::call'
        self.change(name, 'statement', 'old(self).seen().push(block@)', 'old(self).seen().push(block@).push(block@)')
        n = self.store.latest; self.store.resolve(n); after = self.store.objects()
        for user in ('BlockBuffer::len64_padding_be', 'BlockBuffer::digest_pad', 'Compressor::call'):
            self.assertNotEqual(before[self.ids[user]]['meaning'], after[self.ids[user]]['meaning'], user)
        self.assertEqual(before[self.ids['compress']]['meaning'], after[self.ids['compress']]['meaning'])

    # Across the whole file: compression, the trait, the type's invariant, the definitions, what is taken on trust.
    EDITS = [('compress_u32', 'body', 'state[2] = state[2].wrapping_add(c);', 'state[2] = c;'), ('Compressor::call', 'body', 'let one = [*block];', 'let one = [*block]; let two = 2u8;'),
             ('Compressor::seen', 'body', 'self.arrays@.map', 'self.arrays@.drop_last().map'), ('Compressor::state_follows_the_blocks', 'body', 'H0()', 'self.state@'),
             ('Sigma1', 'body', 'ROTR(25, x)', 'ROTR(26, x)'), ('digest', 'body', 'bytes_of(H[7])', 'bytes_of(H[6])'), ('Maj', 'body', '(x & z) ^ (y & z)', '(y & z) ^ (x & z)'),
             ('u32::from_be_bytes', 'statement', 'r == word(bytes@)', 'r == word(bytes@) || false'), ('to_u32s', 'body', '4 * i..][..4]', '4 * i..][..3]'),
             ('Sha256VarCore::finalize', 'body', 'self.state = compress.state;', ''), ('Compress::call', 'statement', '.push(block@)', '.push(block@).push(block@)'),
             ('H256_256', 'statement', 'H0()', 'H0().reverse()'), ('digest_of_earlier_and_padded_tail', 'body', 'let last = arrays.skip(earlier.len() as int);', 'assume(false); let last = arrays.skip(earlier.len() as int);'), ('BlockBuffer::digest_pad', 'body', 'pos - 1 < suffix.len()', 'pos - 1 <= suffix.len()')]

    def test_running_out_of_time_because_of_errors_elsewhere_is_not_a_rejection(self):
        for name in ('BlockBuffer::digest_pad', 'Compressor::state_follows_the_blocks', 'Maj', 'compress_u32'):
            _, field, a, b = next(e for e in self.EDITS if e[0] == name)
            p = next(p for p in self.store.pieces(self.store.latest) if p['object'] == self.ids[name])
            field = next(f for f in (field, 'statement', 'body') if a in p[f])
            self.store.edit(self.ids[name], field, p[field].replace(a, b, 1), 'test')
        source = self.store.export(); ids = lambda s: {o['name']: i for i, o in s.objects().items()}
        cold = Store(Path(self.tmp.name) / 'cold.db', VERUS); cold.start(source, dict(passages=[], order=[]))
        ask, stopped = cold.verify, []
        def stop_the_second_question(text, *extra, **kwargs):
            if '--verify-function' not in extra: return ask(text, *extra, **kwargs)
            stopped.append(extra); return -15, '', '', None
        cold.verify = stop_the_second_question; cold.check(1, always=True)
        self.assertTrue(stopped); self.assertEqual(cold.rows('SELECT * FROM result'), [])  # a stopped question has no answer
        cold.verify = ask; cold.check(1, always=True)
        self.assertEqual(cold.states()[0][ids(cold)['padding_after_whole_blocks']], 'assumes')
        self.assertEqual(cold.states()[0][ids(cold)['compress_u32']], 'failed')

    def test_a_crash_in_verus_is_reported_and_nothing_turns_green(self):
        self.change('compress_u32', 'body', 'state[2] = state[2].wrapping_add(c);', 'state[2] = c.wrapping_add(state[2]);')
        n = self.store.latest; self.store.resolve(n); ask, i = self.store.verify, self.ids['compress_u32']
        self.store.verify = lambda *a, **kw: (-6, '', 'thread main has overflowed its stack', None); self.store.check(n)
        states, messages = self.store.states()
        self.assertEqual((states[i], messages[i][0]['text']), ('recheck', 'Verus terminated abnormally and returned no result.'))
        self.assertNotIn(states[self.ids['Sha256VarCore::finalize']], GREEN)
        self.store.verify = lambda *a, **kw: (-15, '', '', None); self.store.check(n)  # a newer edit stopping it is not a crash
        self.store.verify = ask; self.store.check(n); states, messages = self.store.states()
        self.assertEqual((states[i], messages.get(i)), ('proved', None))

    def test_a_body_that_breaks_a_traits_promise_is_what_fails(self):
        self.change('Compressor::seen', 'statement', 'self.arrays@.map', 'self.arrays@.drop_last().map')
        self.store.check(self.store.latest); messages = self.store.states()[1]
        self.assertEqual(self.state('Compressor::call', 'Compress::call', 'BlockBuffer::len64_padding_be'), ['failed', '', 'assumes'])
        self.assertIn('push(block@)', messages[self.ids['Compressor::call']][0]['line'])
        self.store.go_to(1, 'test'); self.store.check(self.store.latest)
        body = next(p['body'] for p in self.store.pieces(self.store.latest) if p['object'] == self.ids['Compressor::call'])
        self.assertEqual(body.count('self.arrays@.push(*block)'), 1)
        tried = self.store.propose(self.ids['Compressor::call'], 'body', body.replace('self.arrays@.push(*block)', 'self.arrays@'), 'agent', 'shorter')
        self.assertTrue(tried['needs_person']); self.assertEqual(tried['state'], 'failed')  # an agent can't slip it in

    def test_a_wrong_saved_result_does_not_survive_a_check_of_the_whole_text(self):
        self.change('compress_u32', 'body', 'state[2] = state[2].wrapping_add(c);', 'state[2] = c;')
        n = self.store.latest; self.store.resolve(n)
        for o in self.store.objects(n).values():  # as if what each result depends on had been worked out wrongly
            self.store.write('INSERT OR REPLACE INTO result VALUES(?,1,"[]",0)', o['check'])
        self.store.check(n); self.assertEqual(self.state('compress_u32'), ['proved'])  # nothing looks as if it needs asking
        self.assertTrue(self.store.confirm(n)); self.assertFalse(self.store.confirm(n))
        self.assertEqual(self.state('compress_u32', 'Sha256VarCore::finalize'), ['failed', 'blocked'])

    def test_random_edits_anywhere_in_sha256_end_where_a_cold_check_ends(self):
        rng, tried = random.Random(int(os.environ.get('SEED', 1))), 0
        for _ in range(int(os.environ.get('ROUNDS', 3))):
            self.store.go_to(1, 'test')
            for name, field, a, b in rng.sample(self.EDITS, rng.randint(1, 4)):
                p = next(p for p in self.store.pieces(self.store.latest) if p['object'] == self.ids[name])
                field = next(f for f in (field, 'statement', 'body') if a in p[f])  # a definition's whole text is its statement
                self.store.edit(self.ids[name], field, p[field].replace(a, b, 1), 'test'); tried += 1
                if rng.random() < .5: self.store.check(self.store.latest)
                else: self.store.resolve(self.store.latest)
            n = self.store.latest; self.store.check(n)
            self.assertTrue(self.store.rows('SELECT resolved FROM version WHERE n=?', n)[0]['resolved'])
            with tempfile.TemporaryDirectory() as tmp:
                cold = Store(Path(tmp) / 'c.db', VERUS); cold.start(self.store.export(), dict(passages=[], order=[])); cold.check(1, always=True)
                want = {cold.objects()[i]['name']: s for i, s in cold.states()[0].items()}
            self.assertEqual({self.store.objects()[i]['name']: s for i, s in self.store.states()[0].items()}, want)
        print(f'{tried} edits')


class Startup(unittest.TestCase):
    def test_import_error_reaches_the_reader_and_status_without_a_second_probe(self):
        import server
        from http.client import HTTPConnection
        from unittest.mock import patch
        with patch.object(server.Live, 'keep_checked', lambda current: None):
            live = server.Live(':memory:', VERUS)
        self.addCleanup(live.close)
        with patch.object(server.verification, 'verus_status', return_value=dict(ok=True)) as health, \
                patch.object(live.store, 'open_notebook', side_effect=Refused('invalid proof')), patch('sys.stderr'):
            live.open_notebook(HERE / 'sha256/sha256.rs', HERE / 'sha256/fips.json')
            self.assertEqual(live.store.latest, 0)
            self.assertFalse(live.wake.is_set())
            bound = type('Bound', (server.Handler,), dict(live=live))
            with server.ThreadingHTTPServer(('127.0.0.1', 0), bound) as http:
                with patch.object(server.agents, 'status', return_value={}):
                    for path, code, key in [('document', 503, 'error'), ('status', 200, 'import_error')]:
                        worker = threading.Thread(target=http.handle_request, daemon=True)
                        worker.start()
                        conn = HTTPConnection(*http.server_address, timeout=5)
                        try:
                            conn.request('GET', '/api/' + path)
                            response = conn.getresponse()
                            self.assertEqual(response.status, code)
                            self.assertIn('invalid proof', json.loads(response.read())[key])
                        finally:
                            conn.close()
                            worker.join(timeout=5)
            health.assert_called_once_with(VERUS)
        with patch.object(server.verification, 'verus_status', return_value=dict(ok=True)), \
                patch.object(live.store, 'open_notebook', return_value=1):
            live.open_notebook(HERE / 'sha256/sha256.rs', HERE / 'sha256/fips.json')
        self.assertIsNone(live.import_error)
        self.assertTrue(live.wake.is_set())


    def test_busy_port_does_not_touch_an_existing_notebook(self):
        import server
        from http.server import ThreadingHTTPServer
        from unittest.mock import patch
        with ThreadingHTTPServer(('127.0.0.1', 0), server.Handler) as first:
            with patch('sys.argv', ['server.py', '--port', str(first.server_port)]), patch.object(server, 'Live') as live:
                with self.assertRaises(OSError): server.main()
                live.assert_not_called()


class NotebookAPI(unittest.TestCase):
    """Actual HTTP responses over a disposable, versioned Verus notebook."""

    def setUp(self):
        from unittest.mock import patch
        import server
        with patch.object(server.Live, 'keep_checked', lambda current: None):
            self.live = server.Live(':memory:', VERUS)
        self.s = self.live.store
        self.addCleanup(self.live.close)
        self.s.runner = None
        self.source = '''use vstd::prelude::*;
verus! {
pub struct Item {}
impl Item {
    pub open spec fn three() -> int {
        3
    }

    pub fn read() -> (r:u8)
        ensures r == Self::three(),
    {
        3
    }
}
}
'''
        passage = dict(id='one', text='Return three.', phrases=[
            dict(text='three', to=[dict(object='Item::read', clause='ensures 1',
                                       relation='states', note='The return value is specified.')])])
        self.s.start(self.source, dict(root=['Item::read'], passages=[passage], order=[dict(passage='one')]))
        self.s.check(1, always=True)
        self.i = self.s.lookup('Item::read')
        self.server = server.ThreadingHTTPServer(('127.0.0.1',0), type('Bound', (server.Handler,), dict(live=self.live)))
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        self.addCleanup(self.server.server_close)
        self.addCleanup(self.server.shutdown)

    def call(self, path, data=None, *, method=None, headers=None, status=200):
        from http.client import HTTPConnection
        conn = HTTPConnection(*self.server.server_address, timeout=180)
        try:
            conn.request(method or ('POST' if data is not None else 'GET'), '/api/' + path,
                         json.dumps(data) if data is not None else None, headers or {'Content-Type':'application/json'})
            response = conn.getresponse()
            raw = response.read()
            self.assertEqual(response.status, status, raw[:300])
            self.tag = response.getheader('ETag')
            if raw and response.getheader('Content-Type','').startswith('application/json'): return json.loads(raw)
            return raw.decode()
        finally: conn.close()

    def test_notes_readings_dedented_offsets_etag_and_old_exports(self):
        doc = self.call('document')
        tag = self.tag
        self.assertEqual(len(doc['notes']), 1)
        self.assertFalse(doc['notes'][0]['stale'])
        self.assertEqual(doc['root'], [self.i])
        item = doc['objects'][self.i]
        self.assertEqual(item['indent'], 4)
        self.assertTrue(item['statement'].startswith('pub fn'))
        self.assertEqual(self.call('export?version=1'), self.source)
        for key in ('@'+item['hash'], self.i, 'Item::read'):
            self.assertEqual(self.call('object/'+key)['id'], self.i)
        self.assertEqual(self.call('document', headers={'If-None-Match':tag}, status=304), '')
        a,b = item['clauses'][0]['expr']
        self.assertEqual(item['statement'][a:b], 'r == Self::three()')
        self.assertEqual(self.s.locate(1,self.s.offset(1,self.i,a)),(self.i,a))
        body = dict(object=self.i, start=a, end=b, text='See the definition.', by='reader')
        note = self.call('note',body)
        self.assertEqual(note['quote'],'r == Self::three()')
        self.call('note',dict(body, end=9999), status=409)
        self.call('read',dict(object=self.i, by='reader'))
        current = self.call('document',headers={'If-None-Match':tag})
        self.assertNotEqual(self.tag, tag)
        self.assertEqual(current['objects'][self.i]['review']['read'],1)
        k = self.s.lookup('Item::three')
        old = doc['objects'][k]['statement']
        n = self.s.edit(k,'statement',old.replace('3','4'),'reader')
        self.s.check(n)
        new = self.call('document')
        self.assertTrue(all(r['stale'] for r in new['notes']))
        self.assertFalse(new['objects'][self.i]['read']['current'])
        self.assertEqual(self.call('history?before=3&limit=1')[0]['version'],2)
        self.assertTrue(self.call('diff?from=1&to=2')['changes'])
        self.assertEqual(self.call('export?version=1'),self.source)
        self.call('note/'+note['id'],method='DELETE')
        self.assertEqual(len(self.call('document')['notes']),1)

    def test_a_trust_increase_is_never_automatically_applied(self):
        before = self.call('document')
        body = before['objects'][self.i]['body']
        proposal = self.call('propose',dict(object=self.i,field='body',text='{ assume(false); 4 }',by='agent'))
        self.assertTrue(proposal['needs_person'])
        self.assertFalse(proposal['no_cheating']['ok'])
        self.assertTrue(proposal['no_cheating']['error'])
        self.assertEqual(proposal['trust_added'], {'assume':1})
        self.assertEqual(self.s.export(),self.source)
        pending, = self.call('proposals')
        self.assertEqual((pending['old'],pending['base_version'],pending['stale']), (body,1,False))
        self.s.edit(self.i, 'body', '{ 2 + 1 }', 'reader')
        self.assertTrue(self.call('proposals')[0]['stale'])
        self.call('proposals/'+pending['id'],dict(accept=True, by='reader'),status=409)
        self.call('proposals/'+pending['id'],dict(accept=False, by='reader'))
        self.assertEqual(self.call('proposals?decided=1')[0]['outcome'],'declined by reader')


if __name__ == '__main__':
    unittest.main()
