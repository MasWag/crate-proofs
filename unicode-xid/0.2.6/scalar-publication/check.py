#!/usr/bin/env python3
"""Check standalone package identity and scalar classifier mappings.

The scalar profile audits the character theorems without registering direct
mappings from unnormalized LLBC. This package adds conditional mappings only.
The adapted profile supplies specification and supporting Lean dependencies.
This check does not rerun extraction, the Lean build or the axiom audit.
"""
from pathlib import Path
import hashlib
import json
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
ADAPTED = ROOT / 'aeneas/profiles/adapted'
SCALAR = ROOT / 'aeneas/profiles/scalar'
COPIED = {
    'UnicodeXidAdapted.lean': ADAPTED / 'proofs/Generated/aarch64-apple-darwin/UnicodeXidAdapted.lean',
    **{f'Scalar/{name}.lean': SCALAR / f'proofs/Generated/aarch64-apple-darwin/Scalar/{name}.lean'
       for name in ('Types', 'Funs', 'FunsExternal')},
    'Spec/UnicodeXidSpec.lean': ADAPTED / 'proofs/Spec/UnicodeXidSpec.lean',
    'Spec/Contracts.lean': ADAPTED / 'proofs/Spec/Contracts.lean',
    'Proofs/BinarySearch.lean': ADAPTED / 'proofs/Proofs/BinarySearch.lean',
    'Proofs/Tables.lean': ADAPTED / 'proofs/Proofs/Tables.lean',
    'Proofs/Classify.lean': ADAPTED / 'proofs/Proofs/Classify.lean',
    'ReleaseProof.lean': SCALAR / 'proofs/ReleaseProof.lean',
    'lean-toolchain': SCALAR / 'proofs/lean-toolchain',
}
PACKAGE_FILES = set(COPIED) | {'lakefile.toml', 'lake-manifest.json', '.gitignore'}
AENEAS_URL = 'https://github.com/AeneasVerif/aeneas'
LOCAL_PREFIX = b'/' + b'Users/'
errors = []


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
    strip = lambda text: '\n'.join(l for l in text.splitlines() if not l.startswith('#'))
    expected = strip((ROOT / 'Cargo.toml').read_text()).replace('.work/source/', 'release/')
    check(strip((HERE / 'Cargo.toml').read_text()) == expected,
          'Cargo.toml differs from ../Cargo.toml beyond comments and release/ paths')
    manifest = tomllib.loads((HERE / 'Cargo.toml').read_text())
    check(manifest['lib']['path'] == 'release/src/lib.rs', 'library does not compile release/src/lib.rs')
    check('workspace' in manifest, 'publication manifest must be its own workspace root')


def lean_package(version):
    proofs = HERE / 'proofs'
    present = {p.relative_to(proofs).as_posix() for p in proofs.rglob('*')
               if p.is_file() and '.lake' not in p.relative_to(proofs).parts}
    check(present == PACKAGE_FILES, f'unexpected Lean package files: {sorted(present ^ PACKAGE_FILES)}')
    for name, managed in COPIED.items():
        check((proofs / name).read_bytes() == managed.read_bytes(), f'proofs/{name} differs from {managed}')
    published = json.loads((proofs / 'lake-manifest.json').read_text())
    managed = json.loads((ADAPTED / 'proofs/lake-manifest.json').read_text())
    check(published.pop('name') == 'unicode_xid_publication', 'unexpected Lake package name')
    managed.pop('name')
    check(published == managed, 'lake-manifest.json differs from the managed manifest beyond its name')
    aeneas = [p for p in published['packages'] if p['name'] == 'aeneas']
    check(len(aeneas) == 1 and aeneas[0]['type'] == 'git' and aeneas[0]['rev'] == version
          and aeneas[0]['subDir'] == 'backends/lean', 'Aeneas Lake dependency is not the pinned revision')
    lake = tomllib.loads((proofs / 'lakefile.toml').read_text())
    check(lake['name'] == 'unicode_xid_publication', 'lakefile name differs from the manifest')
    require = lake['require']
    check(len(require) == 1 and require[0]['name'] == 'aeneas' and require[0]['rev'] == version
          and require[0]['git'] == {'url': AENEAS_URL, 'subDir': 'backends/lean'},
          'lakefile does not require the official pinned Aeneas revision')
    for path in proofs.rglob('*'):
        check('.lake' in path.parts or path.suffix not in ('.olean', '.ilean'), f'compiled Lean artifact: {path}')


def mappings():
    config = tomllib.loads((HERE / 'proofs.toml').read_text())
    tool = config['tool']
    managed = tomllib.loads((SCALAR / 'proofs.toml').read_text())['tool']
    check(tool['name'] == 'aeneas' and tool['version'] == managed['version'], 'Aeneas version differs from the managed profile')
    check(tool.get('lean_dir') == 'proofs', 'lean_dir must be proofs')
    inventory = json.loads((SCALAR / 'theorems.json').read_text())
    classifiers = [('is_xid_start', 'startChar'), ('is_xid_continue', 'continueChar')]
    condition = ('Any Rust char. The model uses its Unicode scalar value and assumes '
                 'the success contract of binary_search_by.')
    expected = [dict(api=f'<char as unicode_xid::UnicodeXID>::{method}', module='ReleaseProof',
                     theorem=f'UnicodeRelease.{theorem}', precondition=condition)
                for method, theorem in classifiers]
    check(tool['proofs'] == expected, 'unexpected scalar API mapping or assumption')
    roots = [(item['module'], item['name']) for item in inventory['checked']
             if item['scope'] == 'scalar-model']
    check(roots == [(item['module'], item['theorem']) for item in expected],
          'mapped theorems differ from audited scalar-model roots')
    report = config.get('report', {})
    for field in ('title', 'explanation', 'trusted_assumptions', 'limitations', 'environment'):
        text = report.get(field, '')
        check(isinstance(text, str) and text.strip(), f'missing report.{field}')
        check('RUN_ID_' not in text, f'unfilled run identifier placeholder in report.{field}')
    for finding in report.get('findings', []):
        check(finding.get('title', '').strip() and finding.get('body', '').strip(), 'incomplete finding')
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
