import hashlib, json, pathlib, sys

root = pathlib.Path(sys.argv[1]).resolve()
prefix = pathlib.Path.home() / '.local/share/creusot-v0.14.0'
files = {}
def collect(path):
    paths = path.rglob('*') if path.is_dir() else [path]
    for p in sorted(paths):
        if p.is_file():
            files[str(p)] = hashlib.sha256(p.read_bytes()).hexdigest()
for name in ['src', 'tests', 'docs', 'Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml', 'why3find.json', 'verification/scripts', 'verification/PROOF_STATUS.md']:
    collect(root / name)
for name in ['data', 'cargo/bin', 'opam/_opam/lib/why3', 'opam/_opam/share/why3', 'opam/_opam/lib/why3find']:
    collect(prefix / name)
collect(prefix / 'opam/_opam/bin/why3server')
metadata = json.loads((root / 'metadata.json').read_text())
for pkg in metadata['packages']:
    if pkg['name'] != 'clock-dbm':
        collect(pathlib.Path(pkg['manifest_path']).parent)
toolchain = pathlib.Path.home() / '.rustup/toolchains/nightly-2026-08-03-aarch64-apple-darwin'
for name in ['bin/rustc', 'bin/cargo', 'lib']:
    collect(toolchain / name)
print(json.dumps(files, indent=2, sort_keys=True))
