#!/usr/bin/env python3
"""Materialize the pinned upstream modules in the slim distribution."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
REV = 'bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f'
REPO = 'https://github.com/begcdn/erdos-708.git'


def restore(src, name, spec):
    files = [src / f for f in spec['inputs']]
    data = b''.join(p.read_bytes() for p in files)
    if sha256(data).hexdigest() != spec['input_hash']:
        raise SystemExit('Upstream hash mismatch for ' + name)
    lines = data.decode('utf-8').splitlines(keepends=True)
    # Pairs select half-open line intervals. Strings supply replacements.
    out = ''.join(op if isinstance(op, str) else ''.join(lines[op[0]:op[1]])
                  for op in spec['lines']).encode('utf-8')
    if sha256(out).hexdigest() != spec['output_hash']:
        raise SystemExit('Reconstruction failed for ' + name)
    with (ROOT / name).open('xb') as f:
        f.write(out)
    print('Restored', name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, help='local checkout at ' + REV)
    args = parser.parse_args()
    specs = json.loads((ROOT / 'upstream.json').read_text(encoding='utf-8'))
    needed = {}
    for name, spec in specs.items():
        path = ROOT / name
        if not path.exists():
            needed[name] = spec
        elif sha256(path.read_bytes()).hexdigest() != spec['output_hash']:
            raise SystemExit('Refusing to overwrite local changes in ' + name)
    if not needed:
        print('All upstream modules match the pinned digests.')
        return
    with tempfile.TemporaryDirectory() as tmp:
        src = args.source
        if src is None:
            src = Path(tmp) / 'source'
            subprocess.run(['git', 'clone', '--no-checkout', REPO, src], check=True)
            subprocess.run(['git', '-C', src, 'checkout', '--detach', REV], check=True)
        for name, spec in needed.items():
            restore(src, name, spec)


if __name__ == '__main__':
    main()
