#!/usr/bin/env python3
"""Join the padding proof and the compression proof into one file, sha256.rs, that ends in one theorem.

  build.py           write sha256.rs and abc.rs
  build.py --check   also run Verus ($VERUS, default `verus` on the PATH) on both, plant every bug and
                     check the annotation vocabulary and links, and record clause failures and known answers

Nothing here is retyped. padding_build.py writes the padding proof and compress/build.py the compression proof; this
script runs both, cuts their output into items (one definition, function or proof each), keeps each item once and
puts the items in the order of FIPS 180-4. The text this script adds is listed in ADDED below: the four compression
contracts as named clauses, the last-step model of RustCrypto's finalize_variable_core, the 32 digest bytes and the
proofs that join the two halves.
"""
import importlib.util, json, re, sys, textwrap, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import padding_build as padding  # noqa: E402


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


compression = load('compress_build', HERE / 'compress' / 'build.py')
compression.WITH_ABC = False          # the "abc" example goes to abc.rs
mutants = load('compress_mutants', HERE / 'compress' / 'mutants.py') if (HERE / 'compress' / 'mutants.py').exists() else None
VERUS = padding.VERUS
UPSTREAM = HERE / 'upstream' / 'block_api.rs'


# ---------------------------------------------------------------- cutting a file into items

def closing(text, at):
    """The index just past the bracket that matches the one at `at`. Comments are skipped."""
    depth, i = 0, at
    while i < len(text):
        if text.startswith('//', i): i = text.index('\n', i); continue
        depth += (text[i] in '([{') - (text[i] in ')]}')
        i += 1
        if not depth: return i
    raise ValueError('unbalanced')


def item_end(text, i):
    """Where the item starting at i ends: at a ';' outside brackets, or at the '}' closing its body."""
    while i < len(text):
        if text.startswith('//', i): i = text.index('\n', i); continue
        c = text[i]
        if c == ';': return i + 1
        if c in '([':
            i = closing(text, i); continue
        if c == '{':
            i = closing(text, i)
            after = text[i:].lstrip()
            if after.startswith(('else', ',', ')')) or not text[i:].startswith('\n'): continue
            return i
        i += 1
    return i


def name_of(item):
    code = '\n'.join(l for l in item.splitlines() if not l.lstrip().startswith(('///', '//', '#[')))
    if code.startswith('property!'):
        return re.search(r'\bfn\s+(\w+)', code)[1]
    if m := re.search(r'assume_specification\s*(?:<[^\[]*>)?\s*\[', code):
        return code[m.end():closing(code, m.end() - 1) - 1].strip()
    if m := re.match(r'\s*impl(?:<[^>]*>)?\s+(\w+(?:<[^>]*>)?)(?:\s+for\s+(\w+))?', code):
        return f'impl {m[1]} for {m[2]}' if m[2] else f'impl {m[1]} ' + re.search(r'\b(?:const|fn)\s+(\w+)', code)[1]
    return re.search(r'\b(?:fn|struct|trait|type|static|const)\s+(\w+)', code)[1]


def items(text):
    """Every item of a Verus file, with the /// comments and #[..] attributes in front of it, by name."""
    out, i = {}, 0
    while i < len(text):
        m = re.compile(r'[ \t]*((?:///|#\[)[^\n]*\n[ \t]*)*').match(text, i)
        start, j = m.start(), m.end()
        rest = text[j:]
        if not rest.strip(): break
        if rest.startswith('\n'): i = j + 1; continue
        if rest.startswith(('//', '#![', 'use ')):
            i = text.index('\n', j) + 1; continue
        if rest.startswith('verus! {'):
            i = j + len('verus! {'); continue
        if rest.startswith('}'):            # the end of a verus! block
            i = text.index('\n', j) + 1 if '\n' in text[j:] else len(text); continue
        if rest.startswith(('macro_rules!', '#[allow(unused_macros)]')):
            i = closing(text, text.index('{', j)); continue
        if rest.startswith('property! {'):
            end = closing(text, j + len('property! '))
        else:
            end = item_end(text, j)
        item = textwrap.dedent(text[start:end]).strip('\n')
        name = name_of(item)
        assert name not in out, f'two items named {name}'
        out[name] = item
        i = end
    return out


# ---------------------------------------------------------------- the pieces

def pieces(source):
    """The items of padding.rs and compress.rs, as their own scripts write them."""
    pad = items(padding.build(source))
    comp = items(compression.build())
    for name in set(pad) & set(comp):
        if name not in ('BS', 'impl BS USIZE', 'impl BS U64'):
            assert pad[name] == comp[name], f'{name} differs between padding.rs and compress.rs'
    return pad, comp


def body(name):
    """A compression function's body: RustCrypto's text with compress/build.py's changes and proof hints."""
    up = compression.upstream()
    if name == 'message_length_in_bits':
        return '{\n' + compression.apply_changes('finalize_bits', up['finalize_bits']) + '\n        bit_len\n    }'
    return indented(text_of(name, up))


def indented(text):
    """A body cut from a function at the left margin, indented to sit inside property! { }."""
    first, _, rest = text.partition('\n')
    return first + '\n' + textwrap.indent(rest, '    ')


def text_of(name, up):
    text = compression.apply_changes(name, up[name])
    for before, hint, where in compression.PROOF.get(name, []):
        text = compression.place(text, before, hint, where)
    return text


def original(name):
    """The requires and ensures clauses compress/template.rs gave this function, each as one line."""
    template = (HERE / 'compress' / 'template.rs').read_text()
    at = template.index(f'fn {name}(')
    stop = min(i for i in (template.find('\n    {\n', at), template.find('\n@', at)) if i > 0)
    sections, current = {'requires': '', 'ensures': ''}, None
    for line in template[template.index('\n', at) + 1:stop].splitlines():
        word = line.strip().split(' ', 1)[0]
        if word in sections:
            current, line = word, line.strip()[len(word):]
        if current: sections[current] += line + '\n'
    return {k: ' && '.join(f'({c})' for c in padding.split_top(v)) or 'true' for k, v in sections.items()}


def finalize_upstream():
    """RustCrypto's finalize_variable_core for SHA-256, exactly as published."""
    api = UPSTREAM.read_text()
    return compression.block_at(api, api.index('fn finalize_variable_core('))


# Every change from RustCrypto's finalize_variable_core to `finalize` below, with the reason.
FINALIZE_CHANGES = [
    ('let bs = Self::BlockSize::U64;\n        let bit_len = 8 * (buffer.get_pos() as u64 + bs * self.block_len);',
     'let bit_len = self.message_length_in_bits(buffer);',
     'the two lines are message_length_in_bits above, unchanged apart from BS::U64, so their condition and result have '
     'named clauses of their own'),
    ('buffer.len64_padding_be(bit_len, |b| compress256(&mut self.state, &[b.0]));',
     'let mut compress = Compressor::new(self.state, Ghost(earlier));\n'
     '        buffer.len64_padding_be(bit_len, &mut compress, Ghost(self.block_len as int));\n'
     '        self.state = compress.state;',
     'the closure becomes a Compressor object, as in the padding proof: it holds the state while the padding runs, '
     'calls compress on it with the one block, and records the block; the state is moved in and back out because '
     'Verus cannot hold a mutable borrow of self.state inside another object. The ghost argument is the number of '
     'earlier blocks, which the padding contract uses to state the length'),
    ('for (chunk, v) in out.chunks_exact_mut(4).zip(self.state.iter()) {\n            chunk.copy_from_slice(&v.to_be_bytes());\n        }',
     'for i in 0..8 {\n            out[4 * i..4 * i + 4].copy_from_slice(&self.state[i].to_be_bytes());\n        }',
     'Verus does not support chunks_exact_mut or zip; the loop writes the same four bytes of the same word to the same '
     'place in out, one word at a time'),
]

FINALIZE_HINTS = [
    ('let bit_len =', """hide(hash_block);
hide(hash_blocks);
hide(parse);
hide(sha256);
hide(fips_padded);
hide(big_endian);
let ghost b0 = *buffer;
let ghost tail = buffer.data();
proof { blocks_of_joined(earlier); }"""),
    ('let mut compress =', 'let ghost state0 = self.state;'),
    ('buffer.len64_padding_be(', 'let ghost c0 = compress;'),
    ('self.state = compress.state;', """proof {
    use_type_invariant(&compress);
    len64_padding_be_equals_original(b0, *buffer, c0, compress, bit_len, self.block_len as int);
    digest_of_earlier_and_padded_tail(earlier, tail, compress.arrays@);
}"""),
    ('for i in 0..8', """let ghost H = sha256(joined(earlier.map_values(|b: [u8; 64]| b@)) + tail);"""),
    ('for i in 0..8 {', """
            invariant
                self.state@ == H,
                forall|w: int, k: int| 0 <= w < i && 0 <= k < 4 ==> out[4 * w + k] == #[trigger] bytes_of(H[w])[k],"""),
    (None, 'proof { digest_bytes(H, out@); }'),
]


def finalize_body():
    text = finalize_upstream()
    text = text[text.index('{'):]
    for a, b, _why in FINALIZE_CHANGES:
        assert text.count(a) == 1, a
        text = text.replace(a, b)
    for before, hint in FINALIZE_HINTS:
        if before == 'for i in 0..8 {':
            text = text.replace(before, before[:-2] + hint + '\n        {', 1); continue
        if before is None:
            at = text.rindex('\n', 0, text.rindex('}')) + 1
            text = text[:at] + textwrap.indent(hint, ' ' * 8) + '\n' + text[at:]; continue
        text = compression.place(text, before, hint, 'before')
    return text


# ---------------------------------------------------------------- the text this script adds

ADDED_DEFINITIONS = {
    'bytes_of': """/// `spec fn` in the trusted closure of `u32::to_be_bytes`. Section 3.1. The 4-byte big-endian encoding of a 32-bit
/// word.
#[verus::trusted(spec)]
pub open spec fn bytes_of(x: u32) -> Seq<u8> {
    seq![(x / 0x100_0000) as u8, ((x / 0x1_0000) % 256) as u8, ((x / 0x100) % 256) as u8, (x % 256) as u8]
}""",
    'digest': """/// Section 6.2.2, after the last block: the 256-bit message digest `H_0(N) || H_1(N) || … || H_7(N)`, each word as 4
/// bytes in the big-endian convention of section 3.1.
pub open spec fn digest(message: Seq<u8>) -> Seq<u8> {
    let H = sha256(message);
    bytes_of(H[0]) + bytes_of(H[1]) + bytes_of(H[2]) + bytes_of(H[3])
        + bytes_of(H[4]) + bytes_of(H[5]) + bytes_of(H[6]) + bytes_of(H[7])
}""",
    'u32::to_be_bytes': """/// `assume_specification` for `u32::to_be_bytes`: the result is the 4-byte big-endian encoding of x.
#[verus::trusted]
pub assume_specification[ u32::to_be_bytes ](x: u32) -> (bytes: [u8; 4])
    ensures bytes@ == bytes_of(x);""",
}

PROPERTIES = {
    'to_u32s': f"""property! {{
    /// sha2 soft.rs. Parses a 64-byte message block into the sixteen words of section 5.2.1.
    fn to_u32s(block: &[u8; 64]) -> (words: [u32; 16])

    ensures {{
        "sixteen_words: words is the sixteen 32-bit words `M_0(i)` to `M_15(i)` of the message block `block` (section 5.2.1)"
            => [words@ == parse(block@)],
    }}
    implementation {body('to_u32s')}
}}""",
    'compress_u32': f"""property! {{
    /// sha2 compact.rs. Section 6.2.2, steps 1 to 4, for one message block.
    fn compress_u32(state: &mut [u32; 8], mut block: [u32; 16])

    on entry {{
        "before: `H(i-1)`: the view of state on entry" => [let before = state@],
    }}
    on return {{
        "after: `H(i)`: the view of state on return" => [let after = state@],
    }}
    ensures {{
        "next_hash_value: after is the hash value `H(i)` that section 6.2.2, steps 1 to 4, computes from `H(i-1)` = before and `M(i)` = block"
            => [after == hash_block(before, block@)],
    }}
    implementation {body('compress_u32')}
}}""",
    'compress': f"""property! {{
    /// sha2 compact.rs: section 6.2.2, steps 1 to 4, applied to each message block of `blocks` in order.
    pub fn compress(state: &mut [u32; 8], blocks: &[[u8; 64]])

    on entry {{
        "before: the hash value: the view of state on entry" => [let before = state@],
    }}
    on return {{
        "after: the hash value: the view of state on return" => [let after = state@],
    }}
    ensures {{
        "every_block_in_order: after is the hash value reached from before by processing each message block of blocks in order (section 6.2.2)"
            => [after == hash_blocks(before, words(blocks@))],
    }}
    implementation {body('compress')}
}}""",
    'message_length_in_bits': f"""property! {{
    /// block_api.rs, the first two statements of finalize_variable_core: the message length in bits.
    impl Sha256VarCore
    fn message_length_in_bits(&self, buffer: &BlockBuffer) -> (bit_len: u64)

    on entry {{
        "earlier_blocks: the number of message blocks processed before finalization" => [let earlier_blocks = self.block_len as int],
        "buffered_len: the number of buffered bytes" => [let buffered_len = buffer.data().len() as int],
    }}
    requires {{
        "message_under_2_64_bits: ℓ < 2^64, the bound of section 6.2"
            => [message_bits(earlier_blocks, buffered_len) < 0x1_0000_0000_0000_0000],
    }}
    ensures {{
        "length: bit_len is ℓ, the length of the whole message in bits"
            => [bit_len == message_bits(earlier_blocks, buffered_len)],
    }}
    implementation {body('message_length_in_bits')}
}}""",
}

COMPRESSOR = """
/// Models the callback `|b| compress256(&mut self.state, &[b.0])` in `finalize_variable_core`. `state` holds the hash
/// value. `call` processes one message block. `arrays` is a ghost field: every message block processed so far, in
/// order.
struct Compressor {
    state: [u32; 8],
    arrays: Ghost<Seq<[u8; 64]>>,
}

impl Compressor {
    /// Type invariant: the view of `state` is the hash value `H(n)` reached from the initial hash value `H(0)` by
    /// processing the n message blocks of `arrays` in order.
    #[verifier::type_invariant]
    spec fn state_follows_the_blocks(self) -> bool {
        self.state@ == hash_blocks(H0(), words(self.arrays@))
    }
}
} // verus!

property! {
    /// Constructs a Compressor from the hash value after the earlier blocks.
    impl Compressor
    fn new(state: [u32; 8], ghost earlier: Seq<[u8; 64]>) -> (c: Compressor)

    requires {
        "state_is_hash_of_earlier: state is the hash value `H(n)` reached from the initial hash value `H(0)` by processing the n message blocks of earlier in order"
            => [state@ == hash_blocks(H0(), words(earlier))],
    }
    ensures {
        "earlier_recorded: the ghost field arrays equals earlier"
            => [c.arrays@ == earlier],
        "earlier_seen: the history `seen()` equals earlier, each array as its view"
            => [c.seen() == earlier.map_values(|b: [u8; 64]| b@)],
    }
    implementation {
        Compressor { state, arrays: Ghost(earlier) }
    }
}

verus! {

impl Compress for Compressor {
    /// The history of processed message blocks, each array as its view.
    closed spec fn seen(&self) -> Seq<Seq<u8>> {
        self.arrays@.map_values(|b: [u8; 64]| b@)
    }

    /// Processes one message block and appends it to the ghost field `arrays`.
    fn call(&mut self, block: &[u8; 64]) {
        hide(hash_block);
        hide(parse);
        proof { use_type_invariant(&*self); }
        let mut state = self.state;
        let one = [*block];
        compress(&mut state, &one);
        let ghost arrays = self.arrays@.push(*block);
        proof {
            let before = words(self.arrays@);
            assert(one@ =~= seq![*block]);
            assert(words(seq![*block]).drop_last() =~= Seq::<Seq<u32>>::empty());
            assert(words(seq![*block]).last() == parse(block@));
            assert(hash_blocks(self.state@, Seq::<Seq<u32>>::empty()) == self.state@);
            assert(state@ == hash_block(self.state@, parse(block@)));
            assert(words(arrays).drop_last() =~= before);
            assert(words(arrays).last() == parse(block@));
            assert(hash_blocks(H0(), words(arrays)) == hash_block(hash_blocks(H0(), before), parse(block@)));
            assert(arrays.map_values(|b: [u8; 64]| b@) =~= self.arrays@.map_values(|b: [u8; 64]| b@).push(block@));
        }
        *self = Compressor { state, arrays: Ghost(arrays) };
    }
}"""

FINALIZE = f"""property! {{
    /// sha2 block_api.rs, `finalize_variable_core`: pads the buffered bytes, processes the final one or two message blocks
    /// and writes the message digest to `out`. Called once, after every complete message block has been processed.
    /// `earlier` is a ghost parameter, erased from the compiled code: the message blocks `M(1)` to `M(n)` processed before
    /// this call, in order.
    #[verifier::spinoff_prover]
    impl Sha256VarCore
    fn finalize(&mut self, buffer: &mut BlockBuffer, out: &mut [u8; 32], ghost earlier: Seq<[u8; 64]>)

    on entry {{
        "block_len: the block count in self.block_len on entry" => [let block_len = self.block_len],
        "state: `H(n)`: the view of self.state on entry" => [let state = self.state@],
        "message: M, the whole message: the concatenation of earlier followed by the buffered bytes"
            => [let message = joined(earlier.map_values(|b: [u8; 64]| b@)) + buffer.data()],
    }}
    on return {{
        "written: the view of out, 32 bytes, on return" => [let written = out@],
    }}
    requires {{
        "block_len_counts_earlier: block_len equals the length of earlier" => [block_len == earlier.len()],
        "state_is_hash_of_earlier: state is the hash value `H(n)` reached from the initial hash value `H(0)` by processing the n message blocks of earlier in order"
            => [state == hash_blocks(H0(), words(earlier))],
        "message_under_2_64_bits: ℓ = 8 * message.len() is less than 2^64, the bound of section 6.2" => [8 * message.len() < 0x1_0000_0000_0000_0000],
    }}
    ensures {{
        "digest: written is the 256-bit message digest of message: `H_0(N) || … || H_7(N)` of section 6.2.2, as 32 bytes"
            => [written == digest(message)],
    }}
    implementation {finalize_body()}
}}"""

EQUIVALENCE = """
/// Equivalence lemma: `to_u32s::postcondition` equals the single `ensures` clause, with the expression written out.
proof fn to_u32s_equals_original(block: &[u8; 64], words: [u32; 16])
    ensures to_u32s::postcondition(block, words) == (@ORIGINAL ensures to_u32s@),
{
    if to_u32s::postcondition(block, words) { assert(words@ =~= parse(block@)); }
}

/// Equivalence lemma: `compress_u32::postcondition` equals the single `ensures` clause, with the expression written
/// out.
proof fn compress_u32_equals_original(s0: [u32; 8], s1: [u32; 8], block: [u32; 16])
    ensures compress_u32::postcondition((s0, s1), block) == (@ORIGINAL ensures compress_u32@),
{
}

/// Equivalence lemma: `compress::postcondition` equals the single `ensures` clause, with the expression written out.
proof fn compress_equals_original(s0: [u32; 8], s1: [u32; 8], blocks: &[[u8; 64]])
    ensures compress::postcondition((s0, s1), blocks) == (@ORIGINAL ensures compress@),
{
}

/// Equivalence lemma for the precondition and the postcondition of `message_length_in_bits`. Both arguments are shared
/// references, so their values on entry and on return are equal.
proof fn message_length_in_bits_equals_original(core: Sha256VarCore, buffer: &BlockBuffer, bit_len: u64)
    ensures
        message_length_in_bits::precondition(core, buffer) == (@ORIGINAL requires message_length_in_bits@),
        message_length_in_bits::postcondition((core, core), buffer, bit_len) == (@ORIGINAL ensures message_length_in_bits@),
{
}

/// If `arrays` is `earlier` followed by blocks whose concatenation is `tail` padded as section 5.1.1 specifies, then
/// processing `arrays` from `H(0)` gives the final hash value `H(N)` of the message `earlier` followed by `tail`.
proof fn digest_of_earlier_and_padded_tail(earlier: Seq<[u8; 64]>, tail: Seq<u8>, arrays: Seq<[u8; 64]>)
    requires
        arrays.len() >= earlier.len(),
        arrays.map_values(|b: [u8; 64]| b@).take(earlier.len() as int) == earlier.map_values(|b: [u8; 64]| b@),
        joined(arrays.map_values(|b: [u8; 64]| b@).skip(earlier.len() as int))
            == fips_padded(tail, message_bits(earlier.len() as int, tail.len() as int)),
    ensures
        hash_blocks(H0(), words(arrays)) == sha256(joined(earlier.map_values(|b: [u8; 64]| b@)) + tail),
{
    hide(hash_block);
    hide(parse);
    hide(sha256);
    hide(fips_padded);
    let last = arrays.skip(earlier.len() as int);
    let A = arrays.take(earlier.len() as int);
    assert(last.map_values(|b: [u8; 64]| b@) =~= arrays.map_values(|b: [u8; 64]| b@).skip(earlier.len() as int));
    assert(A.map_values(|b: [u8; 64]| b@) =~= arrays.map_values(|b: [u8; 64]| b@).take(earlier.len() as int));
    hash_of_earlier_and_last_is_sha256(earlier, tail, last);
    assert forall|i: int| 0 <= i < earlier.len() implies #[trigger] words(A)[i] == words(earlier)[i] by {
        assert(A.map_values(|b: [u8; 64]| b@)[i] == earlier.map_values(|b: [u8; 64]| b@)[i]);
    }
    assert(words(A) =~= words(earlier));
    assert(words(arrays) =~= words(A) + words(last));
    hash_blocks_append(H0(), words(earlier), words(last));
}

/// 32 bytes that are the big-endian encodings of H[0] to H[7], in order, equal the concatenation H0 || ... || H7.
proof fn digest_bytes(H: Seq<u32>, out: Seq<u8>)
    ensures
        (out.len() == 32 && forall|w: int, k: int| 0 <= w < 8 && 0 <= k < 4 ==> out[4 * w + k] == #[trigger] bytes_of(H[w])[k])
            ==> out == bytes_of(H[0]) + bytes_of(H[1]) + bytes_of(H[2]) + bytes_of(H[3])
                + bytes_of(H[4]) + bytes_of(H[5]) + bytes_of(H[6]) + bytes_of(H[7]),
{
    let d = bytes_of(H[0]) + bytes_of(H[1]) + bytes_of(H[2]) + bytes_of(H[3])
        + bytes_of(H[4]) + bytes_of(H[5]) + bytes_of(H[6]) + bytes_of(H[7]);
    if out.len() == 32 && forall|w: int, k: int| 0 <= w < 8 && 0 <= k < 4 ==> out[4 * w + k] == #[trigger] bytes_of(H[w])[k] {
        assert forall|j: int| 0 <= j < 32 implies out[j] == d[j] by {
            let (w, k) = (j / 4, j % 4);
            assert(j == 4 * w + k);
            assert(out[4 * w + k] == bytes_of(H[w])[k]);
        }
        assert(out =~= d);
    }
}"""


def with_original(text):
    for name in ('to_u32s', 'compress_u32', 'compress', 'message_length_in_bits'):
        contract = original(name)
        for key in ('requires', 'ensures'):
            clause = contract[key]
            for a, b in [('old(state)', 's0'), ('final(state)', 's1'), ('old(self)', 'core'), ('old(buffer)', 'buffer')]:
                clause = clause.replace(a, b)
            text = text.replace(f'@ORIGINAL {key} {name}@', ' '.join(clause.split()))
    assert '@ORIGINAL' not in text
    return text


# ---------------------------------------------------------------- the order of the file

# FIPS 180-4's definitions, in the order the standard gives them.
FIPS_ORDER = [
    ('Section 3.1: bit strings and integers', ['word', 'bytes_of']),
    ('Section 3.2: operations on words', ['add', 'ROTR', 'SHR']),
    ('Section 4.1.2: the SHA-256 functions', ['Ch', 'Maj', 'Sigma0', 'Sigma1', 'sigma0', 'sigma1']),
    ('Section 4.2.2: the SHA-256 constants', ['K']),
    ('Section 5.1.1: padding the message', ['zeros', 'fewest_zeros', 'big_endian', 'fips_padded']),
    ('Section 5.2.1: parsing the message', ['parse', 'blocks_of']),
    ('Section 5.3.3: the initial hash value', ['H0']),
    ('Section 6.2: the SHA-256 hash computation', ['W', 'Vars', 'start', 'round', 'rounds', 'hash_block', 'hash_blocks',
                                                  'sha256', 'digest']),
]
WORDS_USED = ('Definitions used in the contracts', ['message_bits', 'joined', 'new_blocks', 'words', 'starts_with', 'ends_with'])
CODE_ORDER = [
    ('RustCrypto sha2 0.11.0, consts.rs: the constants', ['K32', 'State256', 'H256_256']),
    ("Rust standard library: assumed specifications", [
        'u32::from_be_bytes', 'ExTryFromSliceError', '<[T; N] as core::convert::TryFrom<&\'a [T]>>::try_from',
        'core::array::from_fn', 'u32::to_be_bytes', 'u64::to_be_bytes', '<[T]>::fill']),
    ('RustCrypto sha2 0.11.0, soft.rs and compact.rs: compression', ['to_u32s', 'compress_u32', 'compress']),
    ('RustCrypto block-buffer 0.12.0: buffering and padding', [
        'BS', 'impl BS USIZE', 'impl BS U64', 'Array', 'impl Array<u8, BS> default', 'Compress', 'BlockBuffer',
        'impl BlockBuffer data', 'pad_with_zeros', 'digest_pad', 'len64_padding_be']),
    ('RustCrypto sha2 0.11.0, block_api.rs: finalization', ['Sha256VarCore', 'message_length_in_bits', 'Compressor',
                                                             'impl Compressor state_follows_the_blocks',
                                                             'new',
                                                             'impl Compress for Compressor', 'finalize']),
]
LEMMA_ORDER = [
    ('Lemmas: the compression function', ['equal_if_equal_everywhere', 'add4', 'add5', 'rotate_right_is_ROTR',
                                          'wrapping_add_is_add', 'schedule_start', 'schedule_word', 'code_round',
                                          'rounds_none', 'rounds_step', 'last_step']),
    ('Lemmas: equivalence of the named clauses and the closed forms', [
        'pad_with_zeros_equals_original', 'digest_pad_equals_original', 'digest_pad_blocks',
        'original_blocks_imply_clauses', 'clauses_imply_original_blocks', 'joined_two',
        'len64_padding_be_equals_original', 'to_u32s_equals_original', 'compress_u32_equals_original',
        'compress_equals_original', 'message_length_in_bits_equals_original']),
    ('Lemmas: from the padded blocks to the digest', ['blocks_of_joined', 'hash_of_padded_blocks_is_sha256',
                                              'hash_blocks_append', 'joined_append', 'padding_after_whole_blocks',
                                              'hash_of_earlier_and_last_is_sha256', 'digest_of_earlier_and_padded_tail',
                                              'digest_bytes']),
]
# Items of the two old files that this file does not use, with the reason.
LEFT_OUT = {
    'joined_blocks_are_padded': 'an older form of joined_two that no proof calls',
    'Buffer': 'compress.rs modelled only the position of the buffer; BlockBuffer from the padding proof replaces it',
    'impl Buffer data': 'goes with Buffer',
    'impl Sha256VarCore message_length_in_bits': 'replaced by the property! block of the same name',
    'to_u32s@': '', 'compress_u32@': '', 'compress@': '',
}

HEADER = """// SHA-256 as RustCrypto computes it (sha2 0.11.0 and block-buffer 0.12.0, MIT or Apache-2.0), checked against
// FIPS 180-4 in one file. Written by build.py from the pieces padding_build.py and compress/build.py write.
// The function bodies and constants are copied from the published crates. Nobody retyped them.
//
// Read it beside the standard. First come the standard's definitions, in the standard's order. Then RustCrypto's
// code, each function under a contract written as named clauses. Then the proofs. The last function, finalize,
// says: if the state is the hash value of the earlier whole blocks, the 32 bytes it writes are the SHA-256 digest
// of the whole message. fips.json links the standard's phrases to the definitions and clauses that state them.
#![recursion_limit = "1024"]
#![allow(non_snake_case, non_upper_case_globals, unused_mut, unused_variables, dead_code)]
use vstd::prelude::*;
use vstd::wrapping::u32_specs as std32;

"""


def emit(sections, pool):
    """Items in order under section headings. property! blocks sit outside verus! { }, everything else inside."""
    out, inside = [], False
    for title, names in sections:
        for k, name in enumerate(names):
            item = pool.pop(name)
            prop = item.startswith('property!')
            if prop and inside: out.append('} // verus!\n'); inside = False
            if not prop and not inside: out.append('verus! {\n'); inside = True
            if k == 0: out.append(f'// ===================== {title} =====================\n')
            out.append(item + '\n')
    if inside: out.append('} // verus!\n')
    return '\n'.join(out)


def build(source):
    pad, comp = pieces(source)
    pool = {**comp, **pad, **ADDED_DEFINITIONS, **PROPERTIES, 'finalize': FINALIZE}
    pool.update(items('verus! {\n' + COMPRESSOR + '\n' + with_original(EQUIVALENCE) + '\n}\n'))
    for name in ('to_u32s', 'compress_u32', 'compress', 'message_length_in_bits'):
        pool[name] = PROPERTIES[name]
    pool['fips_padded'] += '\n\n' + (HERE / 'padding_bits.rs').read_text().strip()
    fips = emit(FIPS_ORDER, pool)
    rest = emit([WORDS_USED] + CODE_ORDER + LEMMA_ORDER, pool)
    unused = sorted(set(pool) - set(LEFT_OUT))
    assert not unused, f'items placed nowhere: {unused}'
    macro = (HERE / 'readable.rs').read_text()
    out = HEADER + macro + '\n' + fips + '\n' + rest
    assert not re.search(r'\b(assume|admit)\s*\(', out), 'sha256.rs must not assume or admit anything'
    return out, fips


ABC_HEADER = """// NIST's worked example for the message "abc", checked against the definitions of FIPS 180-4 in sha256.rs.
// Written by build.py. The definitions below are the same text as the first part of sha256.rs, written by the same
// script from the same items, and build.py checks that they are identical. RustCrypto's code is not used here.
#![allow(non_snake_case, non_upper_case_globals, unused_variables, dead_code)]
use vstd::prelude::*;

"""


def build_abc(fips, pool_lemmas):
    lemmas, steps = compression.abc_hints()
    abc = compression.NIST_ABC.replace('@ABC_LEMMAS@', lemmas).replace('@ABC_STEPS@', steps)
    return ABC_HEADER + fips + '\nverus! {\n\n' + '\n\n'.join(pool_lemmas) + '\n\n' + abc + '\n} // verus!\n'


def abc_lemmas(source):
    _, comp = pieces(source)
    return [comp[n] for n in ('schedule_start', 'rounds_none', 'rounds_step')]


# ---------------------------------------------------------------- checks

def verus(text, name):
    """Run Verus; return (seconds, errors, failed clauses, other error lines, verified, functions that failed)."""
    began = time.monotonic()
    result = padding.verus(text, name, '--no-cheating')
    return time.monotonic() - began, *result


def swap(text, a, b):
    """Replace a with b. a must occur once. Its runs of spaces and newlines may differ from the text, because the
    bodies here are indented one level deeper than in compress.rs."""
    pattern = re.compile(r'\s+'.join(re.escape(part) for part in re.split(r'\s+', a)) + (r'\s*' if a[-1:].isspace() else ''))
    found = pattern.findall(text)
    assert len(found) == 1, (len(found), a)
    return pattern.sub(lambda m: b, text)


FINALIZE_BUGS = {
    'the length passed in bytes, not bits': ('buffer.len64_padding_be(bit_len,', 'buffer.len64_padding_be(bit_len / 8,'),
    'the earlier blocks taken in reverse order': (
        '=> [state == hash_blocks(H0(), words(earlier))]', '=> [state == hash_blocks(H0(), words(Seq::new(earlier.len(), |i: int| earlier[earlier.len() - 1 - i])))]'),
    'the output words written in reverse order': ('self.state[i].to_be_bytes()', 'self.state[7 - i].to_be_bytes()'),
    'the state left as it was before the padding': ('        self.state = compress.state;\n', ''),
}


def bug_runs(text):
    runs = [('padding', name, swap(text, a, b)) for name, (a, b) in padding.rustcrypto.BUGS.items()]
    runs += [('compression', name, swap(text, a, b)) for name, (a, b) in mutants.CODE_BUGS.items()]
    runs += [('finalize', name, swap(text, a, b)) for name, (a, b) in FINALIZE_BUGS.items()]
    return runs


def describe(result):
    """The named clauses that fail; if none, the functions that fail and Verus's first message."""
    _, errors, failed, others, _, functions = result
    if errors == 0 and not others: return 'ACCEPTED'
    if failed: return '; '.join(failed)
    first = next((o for o in others if 'resource limit' not in o), others[0] if others else '')
    return f"no clause named; fails in {', '.join(functions) or 'the file'}: {short(first)}"


def short(text, n=110):
    text = ' '.join(text.split())
    return text if len(text) <= n else text[:n - 3] + '...'



# Passages kept in fips.json with no phrase linked to sha256.rs, and why.
CONTEXT = {'3.2-e': 'begins the definition of x + y that 3.2-h and 3.2-j finish',
           '3.2-f': 'says what X and Y are in 3.2-h',
           '3.2-g': 'says what mod means in 3.2-h'}


# Keep the annotation checks next to the generator. They apply to the generated
# notebook source, not to arbitrary Rust syntax or to the macro definition.
BANNED = re.compile(r'\b(?:absorb(?:s|ed|ing)?|original contracts?|the same statement|opaque to Verus|'
                    r'the hash value computed from H\(0\) over earlier|left inverse of joined)\b', re.I)


def check_annotations(source):
    """Check the terminology, documentation and labels that the reader displays."""
    from verus_reader import properties
    problems = []

    def terms(where, text):
        if m := BANNED.search(' '.join(text.replace('`', '').split())):
            problems.append(f'{where}: replace {m[0]!r} (ANNOTATION_TERMS.md)')

    # The generated format puts attributes and property! impl headers between
    # doc lines and their item. Check members too, including trait declarations.
    declaration = re.compile(r'^(?:pub(?:\(crate\))? )?(?:(?:open|closed|exec|proof|spec|uninterp) )*'
                             r'(fn|type|trait|struct|static|const|assume_specification)\b')
    docs, attrs = [], []
    for number, raw in enumerate(source.splitlines(), 1):
        line = raw.strip()
        if line.startswith('///'):
            docs.append(line[3:].strip())
            continue
        if docs: terms(f'line {number - 1}', ' '.join(docs))
        if line.startswith('#[') or re.fullmatch(r'impl \w+', line):
            attrs.append(line)
            continue
        if '$' not in line and (m := declaration.match(line)):
            construct = None
            where = f'line {number}: {line[:75]}'
            if not docs or not docs[0]:
                problems.append(f'{where}: missing doc line')
            elif '#[verifier::external_type_specification]' in attrs: construct = 'external_type_specification'
            elif '#[verifier::external_body]' in attrs: construct = 'external_body'
            elif m[1] == 'assume_specification': construct = 'assume_specification'
            elif 'uninterp spec fn ' in line: construct = 'uninterp spec fn'
            elif any(a.startswith('#[verus::trusted') for a in attrs): construct = 'spec fn'
            if construct and not docs[0].startswith(f'`{construct}`'):
                problems.append(f'{where}: begin the doc with `{construct}`')
        docs, attrs = [], []

    # Use the same property parser as the reader, including the nested brackets in expressions.
    for name, prop in properties(source).items():
        seen = set()
        for c in prop['clauses']:
            key = c['key']
            terms(f'{name} {key}', key + ' ' + c['words'])
            if not re.fullmatch(r'\w+', key) or not c['words']:
                problems.append(f'{name}: invalid label for {key!r}')
            if key in seen: problems.append(f'{name}: duplicate key {key}')
            seen.add(key)
            binding = re.match(r'\s*let\s+(\w+)\s*=', source[c['start']:c['end']])
            if binding and binding[1] != key:
                problems.append(f'{name}: label {key} binds {binding[1]}')
    if problems: raise ValueError('\n'.join(problems))


def check_fips(sha_text):
    """Every passage occurs in fips.txt in document order, word for word. Every link names an item or clause of sha256.rs."""
    data = json.loads((HERE / 'fips.json').read_text())
    lines = (HERE / 'fips.txt').read_text().splitlines()
    source = padding.letters_and_digits('\n'.join(l for l in lines if not re.fullmatch(r'\s{30,}\d{1,2}\s*', l)))
    from verus_reader import code_only, properties
    objects = set(re.findall(r'\b(?:fn|struct|trait|static|const|type)\s+(\w+)', code_only(sha_text)))
    labels = {name: {c['key'] for c in p['clauses']} for name, p in properties(sha_text).items()}
    at, problems, reordered = 0, [], []
    for passage in data['passages']:
        want = padding.letters_and_digits(passage['text'])
        end = at + 20000 + len(want) if at else len(source)
        found = source.find(want, at, end)
        if found < 0:
            target = sorted(want)
            found = next((i for i in range(at, min(len(source), end)) if sorted(source[i:i + len(want)]) == target), -1)
            if found >= 0: reordered.append(passage['id'])
        if found < 0:
            problems.append(f"{passage['id']}: not in fips.txt after the previous passage")
        else:
            at = found + len(want)
        if not any(ph['to'] for ph in passage['phrases']) and passage['id'] not in CONTEXT:
            problems.append(f"{passage['id']}: no phrase is linked")
        for phrase in passage['phrases']:
            if passage['text'].count(phrase['text']) <= phrase['nth']:
                problems.append(f"{passage['id']}: phrase not in passage: {phrase['text']!r}")
            if not phrase['to'] and not phrase.get('note'):
                problems.append(f"{passage['id']}: phrase with no link and no note: {phrase['text']!r}")
            if phrase['to'] and phrase.get('note'):
                problems.append(f"{passage['id']}: a note on a linked phrase: {phrase['text']!r}")
            for link in phrase['to']:
                relation = link.get('relation')
                if relation not in {'defines', 'states', 'specialises', 'implied by', 'assumed', 'not stated'}:
                    problems.append(f"{passage['id']}: unknown relation {relation!r}")
                if relation != 'defines' and not link.get('note', '').strip():
                    problems.append(f"{passage['id']}: missing note for {link.get('object', 'unlinked phrase')}")
                if relation == 'not stated' and not link.get('object'): continue
                name = link['object'].split('::')[-1]
                if 'clause' in link and link['clause'] not in labels.get(link['object'], ()):
                    problems.append(f"{passage['id']}: no clause {link['object']} {link['clause']}")
                if name not in objects:
                    problems.append(f"{passage['id']}: no object {link['object']}")
    ids = [p['id'] for p in data['passages']]
    if [e['passage'] for e in data['order'] if 'passage' in e] != ids:
        problems.append('order: the passages are not all there in document order')
    lemmas = set(re.findall(r'\bproof fn\s+(\w+)', sha_text))
    for entry in data['order']:
        if 'object' in entry:
            name = entry['object'].split('::')[-1]
            if name not in objects: problems.append(f"order: no object {entry['object']}")
            if name in lemmas: problems.append(f"order: {entry['object']} is a lemma")
    phrases = [ph for p in data['passages'] for ph in p['phrases']]
    print(f"\nfips.json: {len(data['passages'])} passages in document order, {len(phrases)} phrases, "
          f"{sum(len(ph['to']) for ph in phrases)} links, {sum('note' in link for ph in phrases for link in ph['to'])} notes")
    print(f"  word for word: {len(data['passages']) - len(reordered)}; same letters and digits with sub- or superscripts "
          f"moved by the extraction: {', '.join(reordered) or 'none'}")
    for problem in problems: print('  PROBLEM', problem)
    return not problems


def main():
    source = padding.download()
    text, fips = build(source)
    abc = build_abc(fips, abc_lemmas(source))
    assert abc.count(fips) == 1 and text.count(fips) == 1, 'abc.rs and sha256.rs must hold the same definitions'
    (HERE / 'sha256.rs').write_text(text)
    (HERE / 'abc.rs').write_text(abc)
    print(f'wrote sha256.rs ({text.count(chr(10))} lines) and abc.rs')
    if '--check' not in sys.argv: return
    check_annotations(text)
    if not check_fips(text): sys.exit(1)
    with ThreadPoolExecutor(2) as pool:
        main_run, abc_run = pool.map(lambda r: verus(*r), [(text, 'sha256.rs'), (abc, 'abc.rs')])
    for name, (seconds, errors, failed, others, verified, _) in [('sha256.rs', main_run), ('abc.rs', abc_run)]:
        print(f'Verus --no-cheating on {name}: {verified} verified, {errors} errors, {seconds:.1f} s')
        for line in failed + others: print('   ', line)
    if main_run[1] or abc_run[1]: sys.exit(1)
    runs = bug_runs(text)
    runs += [('definition', name, swap(abc, a, b)) for name, (a, b) in mutants.SPEC_EDITS.items()]
    with ThreadPoolExecutor(3) as pool:
        results = list(pool.map(lambda r: verus(r[2], 'abc.rs' if r[0] == 'definition' else 'sha256.rs'), runs))
    kind = None
    for (k, name, _), result in zip(runs, results):
        if k != kind:
            kind = k
            print({'padding': '\nBugs in the padding (from ../examples/rustcrypto/build.py), and the clause each one fails',
                   'compression': '\nBugs in the compression (from compress/mutants.py)',
                   'finalize': '\nBugs in finalize',
                   'definition': '\nEdits to the FIPS definitions (from compress/mutants.py), checked by abc.rs'}[k])
        print(f'  {name}: {describe(result)}')
    from evidence import record_mutants
    if not record_mutants(HERE / 'evidence.json', text, abc, runs, results):
        sys.exit(1)


if __name__ == '__main__':
    main()
