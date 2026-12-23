#!/usr/bin/env python3
"""Check that the Creusot publication crate is derived from the profile.

File identity and metadata only; this does not run Creusot.
"""
from pathlib import Path
import hashlib
import json
import sys
import tomllib

HERE = Path(__file__).resolve().parent
PROFILE = HERE.parent
CRATE = HERE / 'crate'
errors = []


def check(cond, msg):
    if not cond:
        errors.append(msg)


for name in ('src/lib.rs', 'src/util.rs', 'why3find.json'):
    check((CRATE / name).read_bytes() == (PROFILE / name).read_bytes(), f'{name} differs from the profile')
for name in ('Cargo.toml', 'Cargo.lock'):
    expected = (PROFILE / name).read_text().replace('name = "bit-vec-creusot"', 'name = "bit-vec"', 1)
    check((CRATE / name).read_text() == expected, f'{name} differs from the profile beyond the package name')
present = {p.relative_to(CRATE).as_posix() for p in CRATE.rglob('*') if p.is_file()}
check(present == {'src/lib.rs', 'src/util.rs', 'why3find.json', 'Cargo.toml', 'Cargo.lock', 'proofs.toml'},
      f'unexpected files: {sorted(present)}')
config = tomllib.loads((CRATE / 'proofs.toml').read_text())
check(config['tool'] == {'name': 'creusot', 'version': '0.14.0', 'target': 'annotated'}, 'unexpected [tool]')
for key in ('title', 'explanation', 'trusted_assumptions', 'limitations', 'environment'):
    check(config.get('report', {}).get(key, '').strip(), f'missing report.{key}')
evidence = json.loads((PROFILE / 'evidence/summary.json').read_text())
for name, digest in evidence['inputs_sha256'].items():
    check(hashlib.sha256((PROFILE / name).read_bytes()).hexdigest() == digest, f'stale proof input: {name}')
targets = json.loads((PROFILE / 'targets.json').read_text())
claimed = targets['claimed']
check(evidence['claimed_closed'] and evidence['status'] == 'proved', 'profile claims did not close')
check(len(set(claimed)) == len(claimed) == evidence['claimed_count'], 'claimed count mismatch')
check(sum(len(targets['roots'][k]) for k in claimed) == evidence['claimed_root_count'], 'root count mismatch')
for path in HERE.rglob('*'):
    if path.is_file():
        check(b'/Users/' not in path.read_bytes() or path.name == 'check.py', f'local path in {path}')
if errors:
    for e in errors:
        print('error:', e, file=sys.stderr)
    sys.exit(1)
print('creusot publication crate derivation and metadata: ok')
