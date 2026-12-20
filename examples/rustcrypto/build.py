#!/usr/bin/env python3
"""Put RustCrypto's published padding code under the FIPS contract in template.rs, then break it on purpose.

  build.py           download block-buffer 0.11.0 and 0.12.0, check them against crates.io's checksums, write the .rs files
  build.py --check   also run Verus ($VERUS) on every file and on six bugs planted in the code
"""
import hashlib, io, os, re, subprocess, sys, tarfile, tempfile, textwrap, urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
CRATES = {'0.11.0': '96eb4cdd6cf1b31d671e9efe75c5d1ec614776856cefbe109ca373554a6d514f',
          '0.12.0': 'cdd35008169921d80bc60d3d0ab416eecb028c4cd653352907921d95084790be'}
# The only change to RustCrypto's function bodies: the callback is an object that records each block.
CHANGES = [('compress(&buf);', 'compress.call(&buf);')]

# Hints for the prover, placed before the given upstream line (or at the end). Verus erases them, so the compiled code is RustCrypto's.
PROOF = {
    'pad_with_zeros': [('self.reset();', 'proof { assert(res@ =~= old(self).data() + zeros(64 - old(self).data().len())); }')],
    'digest_pad': [
        ('let n = self.size() - suffix.len();', """let ghost tail = old(self).data();
let ghost seen = old(compress).seen();
proof { assert(buf@ =~= tail + seq![delim] + zeros(63 - tail.len())); }"""),
        ('self.reset();', """proof {
    if tail.len() < 56 {
        assert(buf@ =~= tail + seq![delim] + zeros(55 - tail.len()) + suffix@);
        assert(compress.seen() =~= seen + seq![buf@]);
    } else {
        assert(buf@ =~= zeros(56) + suffix@);
        assert(compress.seen() =~= seen + seq![tail + seq![delim] + zeros(63 - tail.len()), buf@]);
    }
}"""),
    ],
    'len64_padding_be': [('self.digest_pad(', 'hide(big_endian);'), (None, """proof {
    let seen = old(compress).seen();
    joined_blocks_are_padded(old(self).data(), big_endian(data_len as int), new_blocks(seen, compress.seen()));
    assert(compress.seen().take(seen.len() as int) =~= seen);
}""")],
}


def body(source, name):
    at = source.index('{\n', source.index(f'pub fn {name}(')); depth = 0
    for i in range(at, len(source)):
        depth += (source[i] == '{') - (source[i] == '}')
        if not depth: return source[at:i + 1]


def build(version, source):
    out = (HERE / 'template.rs').read_text().replace('@VERSION@', version)
    for name in PROOF:
        text = body(source, name)
        for a, b in CHANGES: text = text.replace(a, b)
        for before, hint in PROOF[name]:
            assert before is None or text.count(before) == 1, before
            at = text.rindex('\n', 0, text.rindex('}') if before is None else text.index(before)) + 1
            text = text[:at] + textwrap.indent(hint, ' ' * 8) + '\n' + text[at:]
        out = out.replace(f'@{name}@', text)
    return out


def swap(text, a, b):
    assert text.count(a) == 1, (text.count(a), a)
    return text.replace(a, b)


def reverse_big_endian(text):
    lines = re.search(r'seq!\[\n((?: {8}\(.*\n){8})', text)[1]
    return swap(text, lines, ''.join(reversed(lines.splitlines(True))))


BUGS = {
    'two blocks when one is enough': ('pos - 1 < suffix.len()', 'pos - 1 <= suffix.len()'),
    'the wrong byte after the message': ('self.digest_pad(0x80,', 'self.digest_pad(0x01,'),
    'that byte never written': ('        buf[pos] = delim;\n', ''),
    'the first block never handed over': ('compress.call(&buf);\n            buf.fill(0);', 'buf.fill(0);'),
    'the second block not cleared': ('            buf.fill(0);\n', ''),
    'the length one byte early': ('let n = self.size() - suffix.len();', 'let n = self.size() - suffix.len() - 1;'),
}
# From NIST's one-block example for the message "abc".
ABC = """
proof fn nist_abc()
    ensures fips_padded(seq![0x61u8, 0x62, 0x63], 24) == seq![0x61u8, 0x62, 0x63, 0x80] + zeros(52) + seq![0u8, 0, 0, 0, 0, 0, 0, 24],
{
    assert(fips_padded(seq![0x61u8, 0x62, 0x63], 24) =~= seq![0x61u8, 0x62, 0x63, 0x80] + zeros(52) + seq![0u8, 0, 0, 0, 0, 0, 0, 24]);
}

} // verus!"""


def verus(text):
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, 'subject.rs').write_text(text)
        run = subprocess.run([os.environ.get('VERUS', 'verus'), '--crate-type', 'lib', 'subject.rs'], cwd=tmp, capture_output=True, text=True)
    found = re.search(r'results:: (\d+) verified, (\d+) errors', run.stdout + run.stderr)
    if not found: raise SystemExit(run.stderr)
    return 'accepts' if run.returncode == 0 and found[2] == '0' else 'rejects'


def main():
    files = {}
    for version, checksum in CRATES.items():
        data = urllib.request.urlopen(f'https://static.crates.io/crates/block-buffer/block-buffer-{version}.crate').read()
        assert hashlib.sha256(data).hexdigest() == checksum, version
        source = tarfile.open(fileobj=io.BytesIO(data)).extractfile(f'block-buffer-{version}/src/lib.rs').read().decode()
        files['release_' + version.replace('.', '_')] = build(version, source)
    real = files['release_0_12_0']
    files['edited_definition'] = reverse_big_endian(real)
    files['edited_assumption'] = swap(real, 'position == self.data().len(), position < 64', 'position == self.data().len(), position < 56')
    for name, text in files.items(): (HERE / f'{name}.rs').write_text(text)
    if '--check' not in sys.argv: return
    for name, text in files.items(): print(f'Verus {verus(text)} {name}')
    print('\nBugs planted in RustCrypto 0.12.0')
    for name, (a, b) in BUGS.items(): print(f'Verus {verus(swap(real, a, b))} {name}')
    print('\nWith NIST\'s "abc" example added')
    for name, text in files.items(): print(f'Verus {verus(text.replace(chr(10) + "} // verus!", ABC))} {name}')


if __name__ == '__main__':
    main()
