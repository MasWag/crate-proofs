"""Replay the unchanged release in a fresh, neutral Cargo workspace."""
import argparse, datetime, hashlib, json, os, pathlib, shutil, subprocess, tempfile, tarfile

base = pathlib.Path(__file__).resolve().parents[1]
stamp = datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%SZ')
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--check-source', action='store_true')
args = parser.parse_args()
evidence = base / '.work/evidence' / stamp
root = pathlib.Path(tempfile.mkdtemp(prefix='clock-dbm-0.1.0-', dir=None if args.check_source else '/private/tmp'))
source = base / 'upstream/clock-dbm-0.1.0'
shutil.copytree(source, root, dirs_exist_ok=True)
archive = base / 'upstream/clock-dbm-0.1.0.crate'
expected = '495398a8c1006f5c27c917ead62121ddd44392594ddbbb960e50b3af8d15664a'
if hashlib.sha256(archive.read_bytes()).hexdigest() != expected:
    raise RuntimeError('Archive checksum mismatch')
omitted = {pathlib.Path(name) for name in (
    '.github/workflows/ci.yml', '.github/workflows/creusot.yml',
    'verification/results/crate-darwin-arm64.log',
    'verification/results/crate-linux-x86_64.log',
)}
with tarfile.open(archive) as tar:
    for member in tar.getmembers():
        if member.isfile():
            relative = pathlib.Path(member.name).relative_to('clock-dbm-0.1.0')
            contents = tar.extractfile(member).read()
            if relative in omitted and not (root / relative).exists():
                (root / relative).parent.mkdir(parents=True, exist_ok=True)
                (root / relative).write_bytes(contents)
            if (root / relative).read_bytes() != contents:
                raise RuntimeError('Extracted release mismatch: ' + str(relative))
if args.check_source:
    shutil.rmtree(root)
    print('Release archive and distributed files match')
    raise SystemExit(0)
evidence.mkdir(parents=True)
env = os.environ.copy()
for key in ['RUSTC', 'RUSTC_WRAPPER', 'RUSTC_WORKSPACE_WRAPPER', 'RUSTFLAGS', 'CARGO_ENCODED_RUSTFLAGS', 'CARGO_BUILD_TARGET', 'CARGO_TARGET_DIR', 'CARGO_BUILD_RUSTC', 'CARGO_BUILD_RUSTFLAGS', 'CARGO_HOME', 'RUSTUP_HOME', 'CREUSOT_PREFIX']:
    if env.get(key):
        raise RuntimeError('Unset override before verification: ' + key)
for parent in [root, *root.parents, pathlib.Path.home()]:
    for name in ['config', 'config.toml']:
        config = parent / '.cargo' / name
        if config.exists():
            raise RuntimeError('Review inherited Cargo configuration before running: ' + str(config))
subprocess.run(['bash', '-c', 'set -e; source verification/scripts/env.sh; use_pinned_rust; cargo metadata --locked --format-version 1 > metadata.json'], cwd=root, env=env, check=True)
def fingerprint(name):
    with (evidence / name).open('w') as out:
        subprocess.run(['python3', str(base / 'scripts/fingerprint.py'), str(root)], stdout=out, check=True)
fingerprint('before.json')
env['PROVE_LOG'] = str(evidence / 'full-gate.log')
with (evidence / 'console.log').open('w') as out:
    run = subprocess.run(['bash', 'verification/scripts/prove-crate.sh'], cwd=root, env=env, stdout=out, stderr=subprocess.STDOUT)
fingerprint('after.json')
unchanged = (evidence / 'before.json').read_bytes() == (evidence / 'after.json').read_bytes()
with (evidence / 'audit.json').open('w') as out:
    audit = subprocess.run(['python3', str(base / 'scripts/audit-sessions.py'), str(root / 'verif')], stdout=out)
if (root / 'verif').exists():
    shutil.copytree(root / 'verif', evidence / 'verif', dirs_exist_ok=True)
shutil.copy2(root / 'metadata.json', evidence)
correspondence = all((root / p.relative_to(source)).read_bytes() == p.read_bytes() for p in source.rglob('*') if p.is_file() and 'results' not in p.parts)
result = {'workspace': str(root), 'gate_exit': run.returncode, 'audit_exit': audit.returncode, 'inputs_unchanged': unchanged, 'release_correspondence': correspondence}
(evidence / 'result.json').write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
raise SystemExit(0 if run.returncode == audit.returncode == 0 and unchanged and correspondence else 1)
