#!/usr/bin/env python3
"""Check that the Creusot publication crate is derived from the verified profile."""
from pathlib import Path
import hashlib, json, re, sys, tomllib

HERE = Path(__file__).resolve().parent
PROFILE = HERE.parent
CRATE = HERE / 'crate'
errors = []


def tree(root):
    return {p.relative_to(root).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(root.rglob('*')) if p.is_file()}


def check(ok, msg):
    if not ok:
        errors.append(msg)


# The recording crate and its module list are frozen at the pre-C4 run.
# Compare every source digest to the original verified input inventory.
ORIGINAL = PROFILE / 'evidence/run-hpay5hhp'
original = json.loads((ORIGINAL / 'summary.json').read_text())
sources = {name[4:]: value for name, value in original['source_files_sha256'].items() if name.startswith('src/')}
check(tree(CRATE / 'src') == sources, 'crate/src differs from the original verified src/')
check((CRATE / 'why3find.json').read_bytes() == (PROFILE / 'why3find.json').read_bytes(), 'why3find.json differs')
expected = (PROFILE / 'Cargo.toml').read_text().replace('name = "bit-set-creusot"', 'name = "bit-set"')
expected = re.sub(r'\n\[dev-dependencies\]\nrelease = .*\n', '\n', expected)
check((CRATE / 'Cargo.toml').read_text() == expected, 'Cargo.toml differs beyond the package name and dev-dependency')
verified = {p['name']: p for p in tomllib.loads((PROFILE / 'Cargo.lock').read_text())['package']}
published = {p['name']: p for p in tomllib.loads((CRATE / 'Cargo.lock').read_text())['package']}
for name, package in published.items():
    if name == 'bit-set':
        continue
    check(name in verified and verified[name].get('version') == package.get('version')
          and verified[name].get('checksum') == package.get('checksum'),
          f'Cargo.lock entry differs from the verified lock: {name}')
for name in ('creusot-std', 'creusot-std-proc', 'pearlite-syn'):
    check(published.get(name, {}).get('version') == '0.14.0', f'{name} is not 0.14.0')
config = tomllib.loads((CRATE / 'proofs.toml').read_text())
check(config['tool'] == {'name': 'creusot', 'version': '0.14.0', 'target': 'annotated'}, 'unexpected [tool]')
for field in ('title', 'explanation', 'trusted_assumptions', 'limitations', 'environment'):
    check(config['report'].get(field, '').strip() != '', f'missing report.{field}')
check('findings' not in config['report'], 'the pinned recorder does not accept report.findings')
summary = json.loads((PROFILE / 'evidence/publication-scoped-summary.json').read_text())
for name, digest in summary['proof_input_sha256'].items():
    check(hashlib.sha256((CRATE / name).read_bytes()).hexdigest() == digest, f'stale proof input: {name}')
for name, path in [('targets_sha256', ORIGINAL / 'targets.json'), ('record_script_sha256', ORIGINAL / 'record.py.txt')]:
    check(hashlib.sha256(path.read_bytes()).hexdigest() == summary[name], f'stale selection: {path.name}')
# Validate the actual commands too. Both must keep the recorded module order.
sys.dont_write_bytecode = True
import record
import record_release
approved = json.loads((ORIGINAL / 'targets.json').read_text())['closed']
approved = {k: roots for k, roots in approved.items()
            if k.rsplit('/', 1)[-1] not in {'clone_from', 'from_bytes', 'from_bytes_general'}}
check(len(approved) == summary['module_count'] and sum(map(len, approved.values())) == summary['root_count'],
      'historical proof selection disagrees with evidence')
cmd = ['cargo', 'creusot', '--no-cache', '--why3session', '-j', '4',
       *(f'verif/bit_set_rlib/{k}.coma' for k in approved)]
check(record.command() == cmd, 'recording command differs from the original selection')
check(record_release.command() == ['cargo', 'proofs', 'run', '--',
                                   *(arg for arg in cmd if not arg.startswith('verif/bit_set_rlib/bit_vec/'))],
      'release command differs from report 81')
check(summary['proof_json_and_why3session_checked'], 'missing proof validation')
present = {p.relative_to(CRATE).as_posix() for p in CRATE.rglob('*') if p.is_file()}
allowed = {'Cargo.toml', 'Cargo.lock', 'why3find.json', 'proofs.toml'} | {'src/' + k for k in sources}
check(present == allowed, f'unexpected files in crate/: {sorted(present ^ allowed)}')
for p in HERE.rglob('*'):
    if p.is_file():
        check(b'/' + b'Users/' not in p.read_bytes(), f'absolute local path in {p.relative_to(HERE)}')
if errors:
    print('\n'.join('error: ' + e for e in errors), file=sys.stderr)
    sys.exit(1)
print('creusot publication crate derivation and metadata: ok')
