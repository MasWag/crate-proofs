#!/usr/bin/env python3
"""Derive .work/adapted from the checksum-pinned release and the add-only adaptation.

The release tree in .work/source is checked against source.lock.json and never
modified. A fresh copy receives:

* ``Cargo.toml``: the release manifest followed by an empty ``[workspace]`` table
  (checked here byte for byte), so the copy is its own Cargo workspace;
* ``Cargo.lock``: the version root's lockfile (checked byte for byte);
* ``src/lib.rs``: the release ``src/lib.rs`` followed by ``adaptation/adapted.rs``.

No release byte is removed or changed; every other file is copied unchanged.
Without --check the derived tree replaces .work/adapted when it differs; with
--check the existing .work/adapted must equal it. This establishes how the
adapted source was derived, not semantic equivalence to the release bodies.
"""
import argparse
import hashlib
import json
import shutil
import sys
import tempfile
from pathlib import Path

PROFILE = Path(__file__).resolve().parents[1]
ROOT = PROFILE.parents[2]
sys.path.insert(0, str(ROOT.parents[1] / 'scripts'))
from aeneas_management import source  # noqa: E402

ADAPTATION = PROFILE / 'adaptation'
DESTINATION = ROOT / '.work/adapted'


def inventory(tree):
    return {p.relative_to(tree).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(tree.rglob('*')) if p.is_file() and 'target' not in p.relative_to(tree).parts}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    release = source.directory(ROOT)
    source.check(release, json.loads((ROOT / 'source.lock.json').read_text()))
    manifest = (ADAPTATION / 'Cargo.toml').read_bytes()
    if manifest != (release / 'Cargo.toml').read_bytes() + b'\n[workspace]\n':
        raise SystemExit('adaptation/Cargo.toml is not the release manifest plus [workspace]')
    if (ADAPTATION / 'Cargo.lock').read_bytes() != (ROOT / 'Cargo.lock').read_bytes():
        raise SystemExit('adaptation/Cargo.lock differs from the version Cargo.lock')
    (ROOT / '.work').mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='derive-', dir=ROOT / '.work') as temporary:
        derived = Path(temporary) / 'adapted'
        shutil.copytree(release, derived, symlinks=False)
        shutil.copyfile(ADAPTATION / 'Cargo.toml', derived / 'Cargo.toml')
        shutil.copyfile(ADAPTATION / 'Cargo.lock', derived / 'Cargo.lock')
        lib = derived / 'src/lib.rs'
        lib.write_bytes((release / 'src/lib.rs').read_bytes() + (ADAPTATION / 'adapted.rs').read_bytes())
        expected = inventory(derived)
        if DESTINATION.exists() and inventory(DESTINATION) == expected:
            print('Adapted source equals the release plus the add-only adaptation (not formal equivalence).')
            return
        if args.check:
            raise SystemExit(f'Adapted source drift in {DESTINATION}')
        if DESTINATION.exists():
            shutil.rmtree(DESTINATION)
        derived.rename(DESTINATION)
    print('Derived .work/adapted from the release plus the add-only adaptation.')


if __name__ == '__main__':
    main()
