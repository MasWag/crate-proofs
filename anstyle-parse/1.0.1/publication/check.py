#!/usr/bin/env python3
"""Check that the proofs.rs publication package is derived from the managed default profile.

The publication package in this directory is what cargo-proofs records:

* ``release/`` is the crates.io anstyle-parse 1.0.1 tree. Its file inventory and
  hashes must equal ``../source.lock.json``.
* ``Cargo.toml`` equals ``../Cargo.toml`` except that ``readme``, ``[lib].path`` and
  the example path point into ``release/``. ``Cargo.lock`` equals ``../Cargo.lock``.
* ``proofs/`` is a standalone Lake package. ``AnstyleParse.lean`` (the generated
  model), ``Specs.lean``, ``Proofs.lean``, ``Proofs/*.lean`` and ``lean-toolchain``
  are byte-identical to the managed default profile. ``lake-manifest.json`` differs
  only in the package name. ``lakefile.toml`` requires the official Aeneas Git
  revision instead of the managed local path.
* ``proofs.toml`` maps exactly the managed default profile's audited public
  mappings (same API, module, theorem and precondition, same order) and uses the
  managed Aeneas revision. Refutations and records are never mapped.

This script checks file identity and metadata only. It does not build Lean, audit
axioms or establish that a theorem states an adequate API contract.
"""
from pathlib import Path
import hashlib
import json
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROFILE = ROOT / 'aeneas/profiles/default'
MANAGED = PROFILE / 'proofs'
errors = []
LOCAL_PREFIX = b'/' + b'Users/'


def check(condition, message):
    if not condition:
        errors.append(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def copied_files():
    files = {'AnstyleParse.lean': 'Generated/aarch64-apple-darwin/AnstyleParse.lean',
             'Specs.lean': 'Specs.lean', 'Proofs.lean': 'Proofs.lean',
             'lean-toolchain': 'lean-toolchain'}
    for path in sorted((MANAGED / 'Proofs').glob('*.lean')):
        files['Proofs/' + path.name] = 'Proofs/' + path.name
    return files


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
    expected = expected.replace('path = ".work/source/examples/parselog.rs"',
                                'path = "release/examples/parselog.rs"', 1)
    check((HERE / 'Cargo.toml').read_text() == expected,
          'Cargo.toml differs from ../Cargo.toml beyond the release/ paths')
    manifest = tomllib.loads((HERE / 'Cargo.toml').read_text())
    check(manifest['lib']['path'] == 'release/src/lib.rs', 'library does not compile release/src/lib.rs')
    check('workspace' in manifest, 'publication manifest must be its own workspace root')


def lean_package(version):
    proofs = HERE / 'proofs'
    copied = copied_files()
    expected = set(copied) | {'lakefile.toml', 'lake-manifest.json', '.gitignore'}
    present = {p.relative_to(proofs).as_posix() for p in proofs.rglob('*')
               if p.is_file() and '.lake' not in p.relative_to(proofs).parts}
    check(present == expected, f'unexpected Lean package files: {sorted(present ^ expected)}')
    for name, managed in copied.items():
        check((proofs / name).exists() and (proofs / name).read_bytes() == (MANAGED / managed).read_bytes(),
              f'proofs/{name} differs from the managed {managed}')
    published = json.loads((proofs / 'lake-manifest.json').read_text())
    managed = json.loads((MANAGED / 'lake-manifest.json').read_text())
    check(published.pop('name') == 'anstyle_parse_publication', 'unexpected Lake package name')
    managed.pop('name')
    check(published == managed, 'lake-manifest.json differs from the managed manifest beyond its name')
    aeneas = [p for p in published['packages'] if p['name'] == 'aeneas']
    check(len(aeneas) == 1 and aeneas[0]['type'] == 'git' and aeneas[0]['rev'] == version
          and aeneas[0]['subDir'] == 'backends/lean', 'Aeneas Lake dependency is not the pinned revision')
    lake = tomllib.loads((proofs / 'lakefile.toml').read_text())
    check(lake['name'] == 'anstyle_parse_publication', 'lakefile name differs from the manifest')
    require = lake['require']
    check(len(require) == 1 and require[0]['name'] == 'aeneas' and require[0]['rev'] == version
          and require[0]['git'] == {'url': 'https://github.com/AeneasVerif/aeneas', 'subDir': 'backends/lean'},
          'lakefile does not require the official pinned Aeneas revision')
    check(all('srcDir' not in lib for lib in lake['lean_lib']), 'publication package must use root module paths')
    for path in proofs.rglob('*'):
        check('.lake' in path.parts or path.suffix not in ('.olean', '.ilean'), f'compiled Lean artifact: {path}')


def mappings():
    config = tomllib.loads((HERE / 'proofs.toml').read_text())
    tool = config['tool']
    managed = tomllib.loads((PROFILE / 'proofs.toml').read_text())['tool']
    check(tool['name'] == 'aeneas' and tool['version'] == managed['version'],
          'Aeneas version differs from the managed profile')
    check(tool.get('lean_dir') == 'proofs', 'lean_dir must be proofs')
    project = lambda entries: [{k: e[k] for k in ('api', 'module', 'theorem', 'precondition')} for e in entries]
    check(project(tool['proofs']) == project(managed['proofs']),
          'publication mappings differ from the managed default profile mappings')
    inventory = json.loads((PROFILE / 'theorems.json').read_text())
    scopes = {item['name']: item['scope'] for item in inventory['checked']}
    for proof in tool['proofs']:
        check(scopes.get(proof['theorem']) == 'public-model',
              f"{proof['theorem']} is not an audited public default-profile theorem")
        check(proof.get('precondition', '').strip() != '', f"missing precondition prose: {proof['theorem']}")
    report = config.get('report', {})
    for key in ('title', 'explanation', 'trusted_assumptions', 'limitations', 'environment'):
        check(isinstance(report.get(key), str) and report[key].strip(), f'missing report.{key}')
    for finding in report.get('findings', []):
        check(set(finding) <= {'title', 'body', 'api_paths'}, f"unsupported finding keys: {sorted(finding)}")
        check(0 < len(finding.get('title', '').strip()) <= 1000, 'finding title empty or too long')
        check(0 < len(finding.get('body', '').strip()) <= 10000, 'finding body empty or too long')
    check(len(report.get('findings', [])) <= 20, 'too many findings')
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
