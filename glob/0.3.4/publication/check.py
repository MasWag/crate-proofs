#!/usr/bin/env python3
"""Check that the proofs.rs publication package is derived from the managed default profile.

The publication package in this directory is what cargo-proofs records:

* ``release/`` is the crates.io glob 0.3.4 tree. Its file inventory and hashes
  must equal ``../source.lock.json``.
* ``Cargo.toml`` equals ``../Cargo.toml`` except that ``readme``, ``[lib].path`` and
  the integration-test path point into ``release/``. ``Cargo.lock`` equals
  ``../Cargo.lock`` byte for byte.
* ``proofs/`` is a standalone Lake package. ``Glob.lean``, ``GlobSpec.lean``,
  ``Proofs.lean`` and ``lean-toolchain`` are byte-identical to the managed default
  profile (the generated model comes from ``Generated/aarch64-apple-darwin/Glob.lean``).
  ``lake-manifest.json`` differs only in the package name. ``lakefile.toml``
  requires the official Aeneas Git revision instead of the managed local path.
* ``proofs.toml`` maps only audited default-profile theorems, with the same
  modules and preconditions as the managed profile, and the same Aeneas revision.

This script checks file identity and metadata only. It does not build Lean, audit
axioms or establish that a theorem states an adequate API contract.
"""
from pathlib import Path
import hashlib
import json
import re
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROFILE = ROOT / 'aeneas/profiles/default'
COPIED = {
    'Glob.lean': 'proofs/Generated/aarch64-apple-darwin/Glob.lean',
    'GlobSpec.lean': 'proofs/GlobSpec.lean',
    'Proofs.lean': 'proofs/Proofs.lean',
    'lean-toolchain': 'proofs/lean-toolchain',
}
PACKAGE_FILES = set(COPIED) | {'lakefile.toml', 'lake-manifest.json', '.gitignore'}
errors = []
LOCAL_PREFIX = b'/' + b'Users/'


def check(condition, message):
    if not condition:
        errors.append(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def release_inventory():
    lock = json.loads((ROOT / 'source.lock.json').read_text())
    release = HERE / 'release'
    actual = {}
    for path in sorted(release.rglob('*')):
        check(not path.is_symlink(), f'symlink in release/: {path}')
        if path.is_file():
            actual[path.relative_to(release).as_posix()] = {
                'sha256': digest(path), 'executable': bool(path.stat().st_mode & 0o111)}
    check(actual == lock['files'], 'release/ differs from ../source.lock.json')


def cargo_files():
    check((HERE / 'Cargo.lock').read_bytes() == (ROOT / 'Cargo.lock').read_bytes(),
          'Cargo.lock differs from ../Cargo.lock')
    expected = (ROOT / 'Cargo.toml').read_text()
    expected = expected.replace('readme = ".work/source/README.md"', 'readme = "release/README.md"', 1)
    expected = expected.replace('path = ".work/source/src/lib.rs"', 'path = "release/src/lib.rs"', 1)
    expected = expected.replace('path = ".work/source/tests/glob-std.rs"', 'path = "release/tests/glob-std.rs"', 1)
    check((HERE / 'Cargo.toml').read_text() == expected,
          'Cargo.toml differs from ../Cargo.toml beyond the release/ readme, library and test paths')
    manifest = tomllib.loads((HERE / 'Cargo.toml').read_text())
    check(manifest['lib']['path'] == 'release/src/lib.rs', 'library does not compile release/src/lib.rs')
    check('workspace' in manifest, 'publication manifest must be its own workspace root')


def lean_package(version):
    proofs = HERE / 'proofs'
    present = {p.name for p in proofs.iterdir() if p.name != '.lake'}
    check(present == PACKAGE_FILES, f'unexpected Lean package files: {sorted(present ^ PACKAGE_FILES)}')
    for name, managed in COPIED.items():
        check((proofs / name).read_bytes() == (PROFILE / managed).read_bytes(),
              f'proofs/{name} differs from the managed {managed}')
    published = json.loads((proofs / 'lake-manifest.json').read_text())
    managed = json.loads((PROFILE / 'proofs/lake-manifest.json').read_text())
    check(published.pop('name') == 'glob_publication', 'unexpected Lake package name')
    managed.pop('name')
    check(published == managed, 'lake-manifest.json differs from the managed manifest beyond its name')
    aeneas = [p for p in published['packages'] if p['name'] == 'aeneas']
    check(len(aeneas) == 1 and aeneas[0]['type'] == 'git' and aeneas[0]['rev'] == version
          and aeneas[0]['subDir'] == 'backends/lean', 'Aeneas Lake dependency is not the pinned revision')
    lake = tomllib.loads((proofs / 'lakefile.toml').read_text())
    check(lake['name'] == 'glob_publication', 'lakefile name differs from the manifest')
    require = lake['require']
    check(len(require) == 1 and require[0]['name'] == 'aeneas' and require[0]['rev'] == version
          and require[0]['git'] == {'url': 'https://github.com/AeneasVerif/aeneas', 'subDir': 'backends/lean'},
          'lakefile does not require the official pinned Aeneas revision')
    check(all('srcDir' not in lib for lib in lake['lean_lib']), 'publication package must use root module paths')
    for path in proofs.rglob('*'):
        check('.lake' in path.parts or path.suffix not in ('.olean', '.ilean'), f'compiled Lean artifact: {path}')


# Canonical spellings discovered by the publication recorder.
PUBLIC_API_NAMES = {
    "MatchOptions: Default::default": "<glob::MatchOptions as Default>::default",
    "MatchOptions: Clone::clone": "<glob::MatchOptions as Clone>::clone",
    "MatchOptions: PartialEq::eq": "<glob::MatchOptions as PartialEq>::eq"
}


def mappings():
    config = tomllib.loads((HERE / 'proofs.toml').read_text())
    tool = config['tool']
    managed = tomllib.loads((PROFILE / 'proofs.toml').read_text())['tool']
    for entry in managed['proofs']:
        entry['api'] = PUBLIC_API_NAMES.get(entry['api'], entry['api'])
    check(tool['name'] == 'aeneas' and tool['version'] == managed['version'], 'Aeneas version differs from the managed profile')
    check(tool.get('lean_dir') == 'proofs', 'lean_dir must be proofs')
    project = lambda ps: [{k: p.get(k) for k in ('api', 'module', 'theorem', 'precondition')} for p in ps]
    check(project(tool['proofs']) == project(managed['proofs']),
          'proofs.toml mappings differ from the managed default profile (api/module/theorem/precondition)')
    inventory = json.loads((PROFILE / 'theorems.json').read_text())
    names = {item['name'] for item in inventory['checked']}
    for proof in tool['proofs']:
        check(proof['theorem'] in names, f"{proof['theorem']} is not an audited default-profile theorem")
    report = config.get('report', {})
    for key in ('title', 'explanation', 'trusted_assumptions', 'limitations', 'environment'):
        check(isinstance(report.get(key), str) and report[key].strip(), f'missing report.{key}')
    for finding in report.get('findings', []):
        check(finding.get('title', '').strip() and finding.get('body', '').strip(), 'finding without title/body')
    return tool['version']


def no_local_paths():
    for path in HERE.rglob('*'):
        if path.is_file() and '.lake' not in path.parts and 'release' not in path.relative_to(HERE).parts:
            check(LOCAL_PREFIX not in path.read_bytes(), f'absolute local path in {path.relative_to(HERE)}')


def main():
    release_inventory()
    cargo_files()
    version = mappings()
    lean_package(version)
    no_local_paths()
    if errors:
        for error in errors:
            print('error:', error, file=sys.stderr)
        return 1
    print('publication package derivation and mapping metadata: ok')
    return 0


if __name__ == '__main__':
    sys.exit(main())
