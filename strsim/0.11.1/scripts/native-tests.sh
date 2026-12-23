#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
isolated="$(mktemp -d "${TMPDIR:-/tmp}/strsim-native.XXXXXXXX")"
trap 'rm -rf "$isolated"' EXIT
export CARGO_HOME="$isolated/cargo-home"
cd "$isolated"

printf 'Testing the pinned registry release\n'
cargo +1.94.1 test --locked --offline --manifest-path "$root/Cargo.toml" \
    --target-dir "$root/.work/build/native/release"

rustc +1.94.1 --edition=2015 --crate-type=rlib --crate-name strsim \
    "$root/.work/source/src/lib.rs" -o "$isolated/libstrsim.rlib"
printf 'Comparing the Levenshtein adaptation with the pinned release\n'
rustc +1.94.1 --edition=2021 --test "$root/verification/adaptations/levenshtein-native.rs" \
    --extern "strsim=$isolated/libstrsim.rlib" -o "$isolated/levenshtein-native"
"$isolated/levenshtein-native"

printf 'Comparing the optimal string alignment adaptation with the pinned release\n'
rustc +1.94.1 --edition=2021 --test "$root/verification/adaptations/osa-native.rs" \
    --extern "strsim=$isolated/libstrsim.rlib" -o "$isolated/osa-native"
"$isolated/osa-native"
