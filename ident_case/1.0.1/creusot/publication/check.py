#!/usr/bin/env python3.11
"""Check the standalone fixture against the pinned release and proof evidence."""
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

HERE = Path(__file__).resolve().parent
PROFILE = HERE.parent
VERSION = PROFILE.parent
CRATE = HERE / 'crate'
MODULE = 'impl_Default_for_RenameRule/default'


def check(condition, message):
    if not condition:
        raise SystemExit(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


release = VERSION / 'publication/release/src/lib.rs'
if not release.is_file():
    release = VERSION / '.work/source/src/lib.rs'
locked = json.loads((VERSION / 'source.lock.json').read_text())['files']['src/lib.rs']
check(sha(release) == locked['sha256'], 'Unrecognized release source')
patch = PROFILE / 'source.patch'
check(not any(line.startswith('-') for line in patch.read_text().splitlines()[2:]),
      'The proof patch must be add-only')
with tempfile.TemporaryDirectory() as directory:
    target = Path(directory) / 'src/lib.rs'
    target.parent.mkdir()
    shutil.copyfile(release, target)
    subprocess.run(['patch', '-p1', '-f', '-F', '0', '-s', '-i', str(patch)],
                   cwd=directory, check=True)
    check(target.read_bytes() == (CRATE / 'src/lib.rs').read_bytes(), 'Source drift')

for name in ('Cargo.toml', 'Cargo.lock', 'why3find.json'):
    check(sha(PROFILE / name) == sha(CRATE / name), f'Profile mismatch in {name}')
config = tomllib.loads((CRATE / 'proofs.toml').read_text())
check(config['tool'] == {'name': 'creusot', 'version': '0.14.0', 'target': 'annotated'},
      'Tool mismatch')
for key in ('title', 'explanation', 'trusted_assumptions', 'limitations', 'environment'):
    check(config['report'][key].strip(), f'Empty report field: {key}')
proof = json.loads((PROFILE / 'evidence/summary.json').read_text())
check(proof['success'] and proof['claims'] == [MODULE], 'Unexpected claims')
check(proof['scoped_roots'] == ['vc_default_RenameRule'], 'Unexpected recording roots')
for name, digest in proof['profile_inputs_sha256'].items():
    check(sha(PROFILE / name) == digest, f'Stale evidence for {name}')
check(sha(CRATE / 'src/lib.rs') == proof['source_sha256'], 'Wrong annotated source')
print('Release patch, proof selection, recorded evidence hashes and draft metadata match.')
