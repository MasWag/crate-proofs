#!/usr/bin/env python3
"""Check that the proofs.rs publication package is derived from the managed profiles.

* ``release/`` is the crates.io ident_case 1.0.1 tree. Its file inventory, hashes and
  executable bits must equal ``../source.lock.json``.
* ``Cargo.toml`` equals ``../Cargo.toml`` except that ``readme`` and ``[lib].path`` point
  into ``release/``. ``Cargo.lock`` equals ``../Cargo.lock`` byte for byte.
* ``proofs/`` is a standalone Lake package whose Lean sources are byte-identical to the
  managed default profile (``IdentCase.lean`` from the generated model, ``ReleaseProofs.lean``)
  and adapted profile (``IdentCaseAdapted.lean`` from the generated model,
  ``IdentCaseSpec.lean``, ``Proofs.lean``, ``Proofs/*.lean``). ``lean-toolchain`` matches;
  ``lake-manifest.json`` differs from the managed one only in the package name. The
  lakefile requires the official Aeneas Git revision instead of a managed local path.
* ``proofs.toml`` maps exactly the default-profile (release-body) theorems, with the
  managed Aeneas revision, unique APIs and theorems, and non-empty premise prose. No
  adapted-profile, refutation or model theorem is mapped.

This checks file identity and metadata only. It does not build Lean, audit axioms or
establish that a theorem states an adequate API contract.
"""
from pathlib import Path
import hashlib
import json
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DEFAULT = ROOT / 'aeneas/profiles/default'
ADAPTED = ROOT / 'aeneas/profiles/adapted'
TARGET = 'aarch64-apple-darwin'
COPIED = {
    'IdentCase.lean': DEFAULT / f'proofs/Generated/{TARGET}/IdentCase.lean',
    'ReleaseProofs.lean': DEFAULT / 'proofs/ReleaseProofs.lean',
    'lean-toolchain': DEFAULT / 'proofs/lean-toolchain',
    'IdentCaseAdapted.lean': ADAPTED / f'proofs/Generated/{TARGET}/IdentCaseAdapted.lean',
    'IdentCaseSpec.lean': ADAPTED / 'proofs/IdentCaseSpec.lean',
    'Proofs.lean': ADAPTED / 'proofs/Proofs.lean',
}
COPIED.update({f'Proofs/{p.name}': p for p in sorted((ADAPTED / 'proofs/Proofs').glob('*.lean'))})
PACKAGE_FILES = set(COPIED) | {'lakefile.toml', 'lake-manifest.json', '.gitignore'}
LOCAL_PREFIX = b'/' + b'Users/'
EXPECTED = [
    ('<ident_case::RenameRule as Default>::default', 'IdentCaseProofs.default_is_none'),
    ('<ident_case::RenameRule as core::cmp::PartialEq>::eq', 'IdentCaseProofs.eq_iff'),
    ('<ident_case::RenameRule as core::clone::Clone>::clone', 'IdentCaseProofs.clone_id'),
]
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
    expected = (ROOT / 'Cargo.toml').read_text()
    expected = expected.replace('readme = ".work/source/README.md"', 'readme = "release/README.md"', 1)
    expected = expected.replace('path = ".work/source/src/lib.rs"', 'path = "release/src/lib.rs"', 1)
    check((HERE / 'Cargo.toml').read_text() == expected,
          'Cargo.toml differs from ../Cargo.toml beyond the release/ readme and library paths')
    manifest = tomllib.loads((HERE / 'Cargo.toml').read_text())
    check(manifest['lib']['path'] == 'release/src/lib.rs', 'library does not compile release/src/lib.rs')
    check('workspace' in manifest, 'publication manifest must be its own workspace root')


def lean_package(version):
    proofs = HERE / 'proofs'
    present = {p.relative_to(proofs).as_posix() for p in proofs.rglob('*')
               if p.is_file() and '.lake' not in p.relative_to(proofs).parts}
    check(present == PACKAGE_FILES, f'unexpected Lean package files: {sorted(present ^ PACKAGE_FILES)}')
    for name, managed in COPIED.items():
        check((proofs / name).exists() and (proofs / name).read_bytes() == managed.read_bytes(),
              f'proofs/{name} differs from the managed {managed.relative_to(ROOT)}')
    published = json.loads((proofs / 'lake-manifest.json').read_text())
    for profile in (DEFAULT, ADAPTED):
        managed = json.loads((profile / 'proofs/lake-manifest.json').read_text())
        managed.pop('name')
        check({k: v for k, v in published.items() if k != 'name'} == managed,
              f'lake-manifest.json differs from {profile.name} beyond its name')
    check(published['name'] == 'ident_case_publication', 'unexpected Lake package name')
    aeneas = [p for p in published['packages'] if p['name'] == 'aeneas']
    check(len(aeneas) == 1 and aeneas[0]['type'] == 'git' and aeneas[0]['rev'] == version
          and aeneas[0]['subDir'] == 'backends/lean', 'Aeneas Lake dependency is not the pinned revision')
    lake = tomllib.loads((proofs / 'lakefile.toml').read_text())
    check(lake['name'] == 'ident_case_publication', 'lakefile name differs from the manifest')
    require = lake['require']
    check(len(require) == 1 and require[0]['name'] == 'aeneas' and require[0]['rev'] == version
          and require[0]['git'] == {'url': 'https://github.com/AeneasVerif/aeneas', 'subDir': 'backends/lean'},
          'lakefile does not require the official pinned Aeneas revision')
    check(all('srcDir' not in lib for lib in lake['lean_lib']), 'publication package must use root module paths')
    for path in proofs.rglob('*'):
        check('.lake' in path.parts or path.suffix not in ('.olean', '.ilean'), f'compiled Lean artifact: {path}')


def mappings():
    config = tomllib.loads((HERE / 'proofs.toml').read_text())
    report = config['report']
    for field in ('title', 'explanation', 'trusted_assumptions', 'limitations', 'environment'):
        check(str(report.get(field, '')).strip() != '', f'missing report.{field}')
    check('PLACEHOLDER' not in json.dumps(report), 'report prose still contains a placeholder')
    for finding in report.get('findings', []):
        check(finding.get('title', '').strip() and finding.get('body', '').strip(), 'incomplete finding')
    tool = config['tool']
    managed = tomllib.loads((DEFAULT / 'proofs.toml').read_text())['tool']
    check(tool['name'] == 'aeneas' and tool['version'] == managed['version'], 'Aeneas version differs from the managed profile')
    check(tool.get('lean_dir') == 'proofs', 'lean_dir must be proofs')
    inventory = json.loads((DEFAULT / 'theorems.json').read_text())
    by_name = {item['name']: item for item in inventory['checked']}
    adapted = {item['name'] for item in json.loads((ADAPTED / 'theorems.json').read_text())['checked']}
    theorem_names, apis = set(), set()
    for proof in tool['proofs']:
        name, module, api = proof['theorem'], proof['module'], proof['api']
        check(name not in theorem_names, f'theorem mapped twice: {name}')
        check(api not in apis, f'API mapped twice: {api}')
        theorem_names.add(name)
        apis.add(api)
        check(proof.get('precondition', '').strip() != '', f'missing precondition prose: {name}')
        check(name in by_name and by_name[name]['scope'] == 'public-model',
              f'{name} is not a public default-profile theorem')
        check(name not in adapted, f'adapted-profile theorem mapped: {name}')
        check(name in by_name and module == by_name[name]['module'], f'{name} module differs from the inventory')
    check(theorem_names == {m['theorem'] for m in inventory['recorder_mappings']},
          'publication mappings differ from the default-profile mappings')
    check([(p['api'], p['theorem']) for p in tool['proofs']] == EXPECTED,
          'API-theorem pairing differs from the expected release-body mapping')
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
