#!/bin/bash
# Native differential comparison of the annotated copy against the unchanged
# release, in debug (overflow checks on) and optimized builds.
set -euo pipefail
base="$(cd "$(dirname "$0")/.." && pwd)"
digest=bbfa15b3dddfee50a0fff136974b3e1bde555604ba463834a7eb7deb6417705d
archive="${1:-$base/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
job=$(mktemp -d /private/tmp/sha1-smol-comparison.XXXXXXXX)
echo "$job"
tar -xf "$archive" -C "$job"
mkdir "$job/adapted"
cp -R "$base/src" "$base/Cargo.toml" "$base/Cargo.lock" "$job/adapted/"
cp "$base/native/comparison.rs" "$job"
cd "$job"
rustc +1.94.1 -vV
for profile in debug release; do
    flags=(--edition=2018 -C opt-level=0 -C debug-assertions=yes -C overflow-checks=yes)
    cargo_flags=(--locked --offline --manifest-path adapted/Cargo.toml)
    if [[ "$profile" == release ]]; then
        flags=(--edition=2018 -C opt-level=3 -C debug-assertions=no -C overflow-checks=no)
        cargo_flags+=(--release)
    fi
    cargo +1.94.1 build "${cargo_flags[@]}"
    out="adapted/target/$profile"
    rustc +1.94.1 "${flags[@]}" --crate-type=rlib --crate-name=release --cfg 'feature="std"' --cfg 'feature="alloc"' \
        sha1_smol-1.0.1/src/lib.rs -o "$out/librelease.rlib"
    rustc +1.94.1 "${flags[@]}" comparison.rs --extern "release=$out/librelease.rlib" \
        --extern "adapted=$out/libsha1_smol.rlib" -L "dependency=$out/deps" -o "$out/comparison"
    "$out/comparison"
done
