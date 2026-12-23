#!/usr/bin/env bash
set -euo pipefail

workspace=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
version=$(dirname "$workspace")
repo=$(cd "$version/../.." && pwd)
toolchain=${CESU8_NATIVE_TOOLCHAIN:-1.91.0}
stage=$(mktemp -d ${TMPDIR:-/tmp}/cesu8-creusot-native.XXXXXXXX)
trap 'rm -rf -- "$stage"' EXIT

# The lock resolves the Creusot checkout via this config. Pass it explicitly
# from a neutral directory so the build does not inherit a workspace ancestor.
config=${CESU8_NATIVE_CARGO_CONFIG:-"$repo/.cargo/config.toml"}
config=$(cd "$(dirname "$config")" && pwd)/$(basename "$config")
if [[ -n ${RUSTFLAGS-}${CARGO_ENCODED_RUSTFLAGS-}${CARGO_BUILD_TARGET-}${RUSTC-}${RUSTC_WRAPPER-}${RUSTC_WORKSPACE_WRAPPER-} ]]; then
    echo "Unset compiler, wrapper, target, and Rust flag overrides before running." >&2
    exit 1
fi

mkdir "$stage/creusot" "$stage/test-inputs"
cp -R "$workspace/src" "$stage/creusot/"
cp "$workspace/Cargo.toml" "$workspace/Cargo.lock" "$stage/creusot/"
cp -R "$version/.work/source" "$stage/release"
cp "$config" "$stage/cargo-config.toml"
cp "$version/tests/"*.rs "$workspace/tests/standalone/release_differential.rs" "$stage/test-inputs/"
checker="$workspace/scripts/check-correspondence.py"

cd "$stage"
cargo_args=(+${toolchain} --config "$stage/cargo-config.toml")
manifest_args=(--manifest-path "$stage/creusot/Cargo.toml" --offline --locked)
rustc "+$toolchain" --version --verbose
cargo "+$toolchain" --version --verbose
cargo "${cargo_args[@]}" metadata "${manifest_args[@]}" --format-version 1 > metadata.json

fingerprint() {
    python3.11 "$checker" --workspace "$1"
    shasum -a 256 "$config" "$stage/cargo-config.toml" "$stage/test-inputs/"*.rs
    python3.11 - <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess

for package in sorted(json.loads(Path("metadata.json").read_text())["packages"], key=lambda item: item["name"]):
    if package["name"] not in ("creusot-std", "creusot-std-proc", "pearlite-syn"):
        continue
    manifest = Path(package["manifest_path"])
    package_path = manifest.parent
    checksum = hashlib.sha256()
    for path in sorted([manifest, *package_path.glob("build.rs"), *package_path.glob("src/**/*")]):
        if path.is_file():
            checksum.update(str(path.relative_to(package_path)).encode() + b"\0")
            checksum.update(hashlib.sha256(path.read_bytes()).digest())
    revision = subprocess.run(
        ["git", "-C", str(package_path), "rev-parse", "HEAD"],
        capture_output=True, text=True,
    )
    print(f"{package['name']} {package['version']} {package_path}")
    print(f"revision={revision.stdout.strip() or 'unavailable'} sha256={checksum.hexdigest()}")
PY
}

check_inputs() {
    diff -r "$version/.work/source" "$stage/release"
    for file in "$version/tests/"*.rs "$workspace/tests/standalone/release_differential.rs"; do
        cmp "$file" "$stage/test-inputs/$(basename "$file")"
    done
    cmp "$config" "$stage/cargo-config.toml"
    fingerprint "$workspace" > maintained.txt
    fingerprint "$stage/creusot" > "$1"
    diff -u maintained.txt "$1"
}

check_inputs before.txt
cat before.txt
cargo "${cargo_args[@]}" build "${manifest_args[@]}" --target-dir "$stage/target" --lib
rustc "+$toolchain" --edition=2015 --crate-name cesu8_release --crate-type rlib \
    release/src/lib.rs -o libcesu8_release.rlib
for test in test-inputs/*.rs; do
    name=$(basename "$test" .rs)
    rustc "+$toolchain" --edition=2021 --test "$test" \
        --extern "cesu8=$stage/target/debug/libcesu8.rlib" \
        --extern "cesu8_release=$stage/libcesu8_release.rlib" \
        -L "dependency=$stage/target/debug/deps" -o "$name"
    "./$name"
done
check_inputs after.txt
diff -u before.txt after.txt
echo "Native inputs matched before and after the run."
