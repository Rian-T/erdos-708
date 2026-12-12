#!/usr/bin/env python3
"""Build and check the statements. Use --replay to recheck exported proof terms."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TARGETS = ['erdos708', 'erdos708_int', 'erdos708_eps', 'Erdos708.attained',
           'Erdos708.erdos_708.variants.two_n', 'Erdos708.erdos_708']
AXIOMS = ['propext', 'Classical.choice', 'Quot.sound']


def run(*cmd, **kw):
    print('+', *map(str, cmd), flush=True)
    return subprocess.run(cmd, check=True, cwd=ROOT, **kw)


def audit_export(path):
    names = {0: ''}
    axioms = set()
    targets = set()
    with path.open('rb') as stream:
        for line in stream:
            if b'"in":' not in line and not line.startswith((b'{"thm":', b'{"axiom":')):
                continue
            row = json.loads(line)
            if 'in' in row:
                part = row.get('str') or row.get('num')
                parent = names[part['pre']]
                last = str(part.get('str', part.get('i')))
                names[row['in']] = (parent + '.' if parent else '') + last
            if 'thm' in row:
                name = names[row['thm']['name']]
                if name in TARGETS:
                    targets.add(name)
            if 'axiom' in row:
                axioms.add(names[row['axiom']['name']])
    if targets != set(TARGETS) or axioms != set(AXIOMS):
        raise SystemExit(f'Unexpected theorem or axiom set: {targets}, {axioms}')
    print('Export contains all requested theorems and exactly the expected axioms.', flush=True)


def replay():
    bindir = Path(run('lean', '--print-prefix', capture_output=True, text=True).stdout.strip()) / 'bin'
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'proof.ndjson'
        cfg = Path(tmp) / 'nanoda.json'
        with path.open('wb') as out:
            run('lake', 'env', 'leanexport', 'Erdos708', '--', *TARGETS, stdout=out)
        audit_export(path)
        cfg.write_text(json.dumps(dict(use_stdin=False, export_file_path=str(path),
            permitted_axioms=AXIOMS, unpermitted_axiom_hard_error=True,
            num_threads=4, nat_extension=True, string_extension=True)))
        for tool, *args in [('leanchecker', '--from-export', path),
                            ('leanchecker-paranoid', '--from-export', path),
                            ('lean4lean', '--import', path), ('nanoda_bin', cfg),
                            ('con-leche', path), ('con-ron', path)]:
            run(bindir / tool, *args, env=dict(os.environ, LEAN_ABORT_ON_PANIC='1'))
            print('PASS', tool, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    run('lake', '--wfail', 'build')
    result = run('lake', 'env', 'lean', '-DautoImplicit=false', '-DwarningAsError=true',
                 'tests/Statement.lean', stdout=subprocess.PIPE, text=True)
    print(result.stdout, end='')
    expected = [f"'{t}' depends on axioms: [{', '.join(AXIOMS)}]" for t in TARGETS]
    if sorted(result.stdout.strip().splitlines()) != sorted(expected):
        raise SystemExit('Unexpected axiom report')
    if args.replay:
        replay()


if __name__ == '__main__':
    main()
