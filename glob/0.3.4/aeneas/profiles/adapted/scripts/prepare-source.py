#!/usr/bin/env python3
"""Derive .work/adapted from the locked glob 0.3.4 release plus the recorded patches.

The release tree in .work/source is never modified. A fresh copy is patched in a
temporary directory and every resulting file is compared byte for byte with the
SHA-256 inventory in adapted-source.json. Without --check the verified tree
replaces .work/adapted; with --check the existing .work/adapted must equal it.
--record rewrites adapted-source.json from the current patches (maintenance
only, after reviewing a patch change). This establishes patch identity only, not
equivalence to the release bodies.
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
patches = ['cargo-workspace.patch', 'adapted-module.patch']
IGNORED = ('target',)


def inventory(tree):
    return {p.relative_to(tree).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(tree.rglob('*'))
            if p.is_file() and p.relative_to(tree).parts[0] not in IGNORED}


def patch_digests():
    return {name: hashlib.sha256((profile / 'patches' / name).read_bytes()).hexdigest() for name in patches}


def main():
    record = '--record' in sys.argv
    record_path = profile / 'adapted-source.json'
    expected = None if record else json.loads(record_path.read_text())
    if not record and expected['patches'] != patch_digests():
        raise ValueError('Recorded patch digests differ from adapted-source.json')
    (root / '.work').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root / '.work') as temporary:
        trial = Path(temporary) / 'adapted'
        shutil.copytree(release, trial, symlinks=False)
        for name in patches:
            subprocess.run(['patch', '--batch', '--forward', '-p1', '-i', str(profile / 'patches' / name)],
                           cwd=trial, check=True, stdout=subprocess.DEVNULL)
        leftovers = [p for p in trial.rglob('*') if p.suffix in ('.orig', '.rej')
                     and not (release / p.relative_to(trial)).exists()]
        if leftovers:
            raise ValueError(f'Patch left backup or reject files: {leftovers}')
        actual = inventory(trial)
        if record:
            record_path.write_text(json.dumps({
                'release': '.work/source (checked by source.lock.json)',
                'patches': patch_digests(), 'files': actual}, indent=1, sort_keys=True) + '\n')
            print(f'Recorded {record_path}')
            return
        if actual != expected['files']:
            changed = sorted(set(actual.items()) ^ set(expected['files'].items()))
            raise ValueError(f'Adapted source differs from the recorded inventory: {changed[:6]}')
        if '--check' in sys.argv:
            if inventory(destination) != actual:
                raise ValueError(f'Adapted source drift in {destination}')
        else:
            if destination.exists():
                for child in destination.iterdir():
                    if child.name in IGNORED:
                        continue
                    shutil.rmtree(child) if child.is_dir() else child.unlink()
            else:
                destination.mkdir()
            shutil.copytree(trial, destination, dirs_exist_ok=True)
    print('Adapted source equals the locked release plus the recorded patches (not formal equivalence).')


if __name__ == '__main__':
    main()
