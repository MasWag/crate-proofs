#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")/.."
derived_root="${1:-.work/adapted-input}"
rust_toolchain=1.94.1
mkdir -p .work
output="$(mktemp -d "$PWD/.work/native-comparison.XXXXXX")"

rustc "+$rust_toolchain" -Vv
rustc "+$rust_toolchain" --edition=2021 --crate-type rlib --crate-name release_heck \
    -C opt-level=2 .work/source/src/lib.rs --out-dir "$output"
rustc "+$rust_toolchain" --edition=2021 --crate-type rlib --crate-name derived_heck \
    -C opt-level=2 "$derived_root/src/lib.rs" --out-dir "$output"
rustc "+$rust_toolchain" --edition=2021 -C opt-level=2 \
    --extern "release_heck=$output/librelease_heck.rlib" \
    --extern "derived_heck=$output/libderived_heck.rlib" \
    verification/native/compare.rs -o "$output/compare"
"$output/compare"
