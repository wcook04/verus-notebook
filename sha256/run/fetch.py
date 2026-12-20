#!/usr/bin/env python3
"""Download the published crates the runner needs into vendor/, each checked against the checksum crates.io gives for it."""
import hashlib, io, json, shutil, tarfile, urllib.request
from pathlib import Path

VENDOR = Path(__file__).resolve().parent / 'vendor'
CRATES = {'sha2': '0.11.0', 'block-buffer': '0.12.0', 'cfg-if': '1.0.5', 'cpufeatures': '0.3.2', 'digest': '0.11.3', 'hybrid-array': '0.4.16',
          'libc': '0.2.191', 'crypto-common': '0.2.2', 'typenum': '1.20.1'}


def get(url):
    return urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'crate-fetch'})).read()


for name, version in CRATES.items():
    want = json.loads(get(f'https://crates.io/api/v1/crates/{name}/{version}'))['version']['checksum']
    data = get(f'https://static.crates.io/crates/{name}/{name}-{version}.crate')
    got = hashlib.sha256(data).hexdigest()
    if got != want: raise SystemExit(f'{name} {version}: the download does not match crates.io ({got}, expected {want})')
    home = VENDOR / f'{name}-{version}'
    if home.exists(): shutil.rmtree(home)
    with tarfile.open(fileobj=io.BytesIO(data)) as t: t.extractall(VENDOR, filter='data')
    (home / '.cargo-checksum.json').write_text(json.dumps(dict(files={}, package=want)))
    print(f'{name} {version}: {len(data)} bytes, checksum matches')
