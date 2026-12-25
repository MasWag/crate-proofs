"""Check a supplemental Aeneas recording package and optionally audit a local build."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tomllib


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def inventory(root):
    return {p.relative_to(root).as_posix(): digest(p) for p in root.rglob('*')
            if '.lake' not in p.relative_to(root).parts and p.is_file()}


def check_package(folder, replay):
    package = folder.parents[1]
    data = json.loads((folder / 'evidence.json').read_text())
    config = tomllib.loads((folder / 'proofs.toml').read_text())
    cargo = tomllib.loads((package / 'Cargo.toml').read_text())
    pkg = cargo['package']
    require(folder.is_relative_to(package / 'recordings'), 'Expected a recordings directory')
    require(data['features'] == ('--no-default-features' if pkg['name'] == 'bit-set' else 'default'),
            'Unexpected feature selection')
    require(all(config['report'][key].strip() for key in (
        'title', 'explanation', 'trusted_assumptions', 'environment', 'limitations')),
        'Missing report text')
    baseline = tomllib.loads((package / 'proofs.toml').read_text())['tool']
    tool = config['tool']
    expected = {k: baseline[k] for k in ('name', 'version', 'expand_api')}
    expected.update(lean_dir=f'recordings/{folder.name}/proofs', proofs=data['mappings'])
    require(tool == expected, 'Unexpected tool settings, mapping order or preconditions')
    proof = folder / 'proofs'
    sources = data['files'] | data['additional']
    require(inventory(proof) == sources, f'Package file or digest mismatch in {proof}')
    manifest = json.loads((proof / 'lake-manifest.json').read_text())
    dep = [p for p in manifest['packages'] if p['name'] == 'aeneas']
    require(len(dep) == 1 and dep[0]['rev'] == tool['version'], 'Aeneas revision mismatch')
    require((proof / 'lean-toolchain').read_bytes() ==
            (package / 'proofs/lean-toolchain').read_bytes(), 'Lean version mismatch')
    if replay:
        for path, sha in data['files'].items():
            require(digest(replay / path) == sha, f'Replay source drift in {path}')
    seen = set()
    for m in tool['proofs']:
        require(m['api'] not in seen and m['precondition'].strip(), 'Missing or duplicate mapping')
        seen.add(m['api'])
        require(all(re.fullmatch(r'[A-Za-z_]\w*(\.[A-Za-z_]\w*)*', m[k])
                    for k in ('module', 'theorem')), 'Invalid Lean name')
        require(m['module'].replace('.', '/') + '.lean' in sources, 'Missing mapped module')
    require(seen and len({m['theorem'] for m in tool['proofs']}) == len(seen),
            'Empty selection or repeated theorem')
    return tool['proofs'], sources


def audit(build, mappings, sources):
    require(inventory(build) == sources, 'Built project differs from recording inputs')
    imports = sorted({m['module'] for m in mappings})
    code = 'import Lean\n' + ''.join(f'import {mod}\n' for mod in imports)
    code += 'open Lean Elab Command\n'
    for m in mappings:
        name = m['theorem']
        code += f"""
run_cmd do
  let n := `{name}
  match (← getEnv).find? n with
  | some (.thmInfo _) => pure ()
  | _ => throwError "Expected theorem {name}"
  for ax in (← Lean.collectAxioms n) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom in {name}: {{ax}}"
  liftIO <| IO.println "checked {name}"
"""
    result = subprocess.run(['lake', 'env', 'lean', '--stdin'], cwd=build,
                            input=code, text=True, stdout=subprocess.PIPE)
    require(result.returncode == 0, result.stdout)
    require(result.stdout.splitlines() == ['checked ' + p['theorem'] for p in mappings],
            f'Unexpected theorem audit output: {result.stdout}')
    require(inventory(build) == sources, 'Build inputs changed during audit')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path, help='recordings/PROFILE in the publication crate')
    parser.add_argument('--replay', type=Path, help='source directory of a completed supplemental replay')
    parser.add_argument('--build', type=Path, help='already built standalone Lake project to audit')
    args = parser.parse_args()
    mappings, files = check_package(args.folder.resolve(), args.replay)
    if args.build:
        audit(args.build.resolve(), mappings, files)
    print(f'{args.folder}: {len(mappings)} mappings checked' +
          (' and audited' if args.build else ''))
