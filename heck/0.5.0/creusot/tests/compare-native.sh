#!/usr/bin/env bash
set -euo pipefail

# Invoke from a neutral directory: Cargo also reads the invocation directory's
# ancestors even when --manifest-path points at an independent workspace.
creusot_root="$(cd "$(dirname "$0")/.." && pwd)"
version_root="$(cd "$creusot_root/.." && pwd)"
stage="$(cd "${1:?usage: compare-native.sh PREPARED_WORKSPACE}" && pwd)"
native_toolchain=nightly-2026-08-03
native_output="$(mktemp -d /private/tmp/heck-creusot-native.XXXXXXXX)"
test -f "$stage/Cargo.lock"
test -f "$stage/src/lib.rs"
export RUSTUP_TOOLCHAIN="$native_toolchain"
export CARGO_TARGET_DIR="$native_output/target"
unset RUSTC RUSTC_WRAPPER RUSTC_WORKSPACE_WRAPPER RUSTFLAGS CARGO_ENCODED_RUSTFLAGS CARGO_BUILD_TARGET

fingerprint() {
    python3.11 - "$stage" "$version_root" "$creusot_root" <<'PY'
import hashlib, json, pathlib, sys
stage, version, creusot = map(pathlib.Path, sys.argv[1:])
paths = list((stage / 'src').rglob('*.rs'))
paths += [stage / 'Cargo.toml', stage / 'Cargo.lock',
          version / 'verification/native/compare.rs',
          creusot / 'tests/compare-native.sh']
paths += list((version / '.work/source/src').rglob('*.rs'))
print(json.dumps({str(p): hashlib.sha256(p.read_bytes()).hexdigest()
                  for p in sorted(paths)}, indent=2, sort_keys=True))
PY
}

fingerprint > "$native_output/inputs-before.json"
cd "$native_output"
rustc -Vv
cargo build --release --locked --offline --manifest-path "$stage/Cargo.toml" \
    --message-format=json > "$native_output/cargo-artifacts.jsonl"
# The pinned Cargo places dependency artifacts in per-crate build directories.
# Read its actual artifact paths instead of assuming target/release/deps.
dependency_args=()
while IFS= read -r -d '' artifact_dir; do
    dependency_args+=(-L "dependency=$artifact_dir")
done < <(python3.11 - "$native_output/cargo-artifacts.jsonl" <<'PY'
import json, pathlib, sys
directories = set()
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    event = json.loads(line)
    if event.get('reason') == 'compiler-artifact':
        directories.update(str(pathlib.Path(p).parent) for p in event['filenames'])
for directory in sorted(directories):
    sys.stdout.buffer.write(directory.encode() + b'\0')
PY
)
rustc --edition=2021 --crate-type rlib --crate-name release_heck \
    -C opt-level=2 "$version_root/.work/source/src/lib.rs" --out-dir "$native_output"
rustc --edition=2021 -C opt-level=2 \
    --extern "release_heck=$native_output/librelease_heck.rlib" \
    --extern "derived_heck=$CARGO_TARGET_DIR/release/libheck.rlib" \
    "${dependency_args[@]}" \
    "$version_root/verification/native/compare.rs" -o "$native_output/compare"
"$native_output/compare"
fingerprint > "$native_output/inputs-after.json"
cmp "$native_output/inputs-before.json" "$native_output/inputs-after.json"
echo "Native inputs unchanged; artifacts: $native_output"
