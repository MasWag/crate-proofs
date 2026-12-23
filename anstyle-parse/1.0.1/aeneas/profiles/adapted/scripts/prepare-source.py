#!/usr/bin/env python3
"""Derive .work/adapted from the locked release plus the recorded add-only patches.

The release tree in .work/source is never modified. A fresh copy is patched in a
temporary directory and every resulting file is compared byte for byte with the
SHA-256 inventory in adapted-source.json. The patches must not remove any release
line. Without --check the verified tree replaces .work/adapted; with --check the
existing .work/adapted (excluding Cargo's target directory) must equal it. This
establishes patch identity only, not equivalence of the adapted bodies.
"""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

profile = Path(__file__).resolve().parents[1]
root = profile.parents[2]
release = root / '.work/source'
destination = root / '.work/adapted'
patches = ['cargo-workspace.patch', 'adapted-additions.patch']


def inventory(tree):
    return {p.relative_to(tree).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(tree.rglob('*'))
            if p.is_file() and p.relative_to(tree).parts[0] != 'target'}


def main():
    expected = json.loads((profile / 'adapted-source.json').read_text())
    digests = {name: hashlib.sha256((profile / 'patches' / name).read_bytes()).hexdigest()
               for name in patches}
    if expected['patches'] != digests:
        raise ValueError('Recorded patch digests differ from adapted-source.json')
    for name in patches:
        for line in (profile / 'patches' / name).read_text().splitlines():
            if line.startswith('-') and not line.startswith('--- '):
                raise ValueError(f'Patch {name} removes a release line: {line!r}')
    (root / '.work').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root / '.work') as temporary:
        trial = Path(temporary) / 'adapted'
        shutil.copytree(release, trial, symlinks=False)
        for name in patches:
            subprocess.run(['patch', '--batch', '--forward', '-p1', '-i', str(profile / 'patches' / name)],
                           cwd=trial, check=True, stdout=subprocess.DEVNULL)
        actual = inventory(trial)
        if actual != expected['files']:
            changed = sorted(set(actual.items()) ^ set(expected['files'].items()))
            raise ValueError(f'Adapted source differs from the recorded inventory: {changed[:6]}')
        if '--check' in sys.argv:
            if inventory(destination) != actual:
                raise ValueError(f'Adapted source drift in {destination}')
        else:
            if destination.exists():
                shutil.rmtree(destination)
            shutil.copytree(trial, destination)
    print('Adapted source equals the locked release plus the recorded add-only patches (not formal equivalence).')


if __name__ == '__main__':
    main()
