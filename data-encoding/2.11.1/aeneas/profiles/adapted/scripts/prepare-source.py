#!/usr/bin/env python3
"""Derive .work/adapted from the locked release plus the add-only adaptation.

The release tree in .work/source is never modified. A fresh copy receives
exactly these additions:
  * src/adapted.rs, copied from aeneas/profiles/adapted/src/adapted.rs;
  * three lines appended to src/lib.rs: a blank line, `#[doc(hidden)]` and
    `pub mod adapted;` (the module is declared last so that the release macros
    `check!` and `dispatch!` are in scope);
  * a `[workspace]` table appended to Cargo.toml, so the copy is its own Cargo
    workspace;
  * Cargo.lock replaced by the version root's Cargo.lock (no dependencies; it
    differs from the release lock only by the `[[patch.unused]]` entry required
    by the repository Cargo configuration).
No release line is changed or removed. Every resulting file is compared with
the SHA-256 inventory in adapted-source.json. Without --check the verified
tree replaces .work/adapted; with --check the existing .work/adapted must equal
it. --record rewrites the inventory (maintenance only, reviewed by hand).
This establishes the identity of the adapted tree, not its equivalence to the
release bodies.
"""
import hashlib
import json
import shutil
import sys
import tempfile
from pathlib import Path

profile = Path(__file__).resolve().parents[1]
root = profile.parents[2]
release = root / '.work/source'
destination = root / '.work/adapted'
LIB_SUFFIX = b'\n#[doc(hidden)]\npub mod adapted;\n'
CARGO_SUFFIX = b'\n[workspace]\nresolver = "2"\n'


def inventory(tree):
    return {p.relative_to(tree).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(tree.rglob('*')) if p.is_file()}


def build(trial):
    shutil.copytree(release, trial, symlinks=False)
    lib = trial / 'src/lib.rs'
    lib.write_bytes(lib.read_bytes() + LIB_SUFFIX)
    cargo = trial / 'Cargo.toml'
    cargo.write_bytes(cargo.read_bytes() + CARGO_SUFFIX)
    shutil.copyfile(root / 'Cargo.lock', trial / 'Cargo.lock')
    shutil.copyfile(profile / 'src/adapted.rs', trial / 'src/adapted.rs')


def main():
    record = profile / 'adapted-source.json'
    with tempfile.TemporaryDirectory(dir=root / '.work') as temporary:
        trial = Path(temporary) / 'adapted'
        build(trial)
        actual = inventory(trial)
        if '--record' in sys.argv:
            record.write_text(json.dumps({'release': '.work/source (checked by source.lock.json)',
                                          'files': actual}, indent=1, sort_keys=True) + '\n')
            print('Recorded adapted inventory (maintenance only).')
            return
        expected = json.loads(record.read_text())['files']
        if actual != expected:
            changed = sorted(set(actual.items()) ^ set(expected.items()))
            raise ValueError(f'Adapted source differs from the recorded inventory: {changed[:6]}')
        if '--check' in sys.argv:
            if not destination.exists() or inventory(destination) != actual:
                raise ValueError(f'Adapted source drift in {destination}')
        else:
            if destination.exists():
                shutil.rmtree(destination)
            shutil.copytree(trial, destination)
    print('Adapted source equals the locked release plus the recorded additions (not formal equivalence).')


if __name__ == '__main__':
    main()
