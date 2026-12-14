#!/usr/bin/env bash
set -euo pipefail
adapter="$(cd "$(dirname "$0")/.." && pwd)"
digest=56254986775e3233ffa9c4d7d3faaf6d36a2c09d30b20687e9f88bc8bafc16c8
archive="${1:-$adapter/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
run="$(mktemp -d "${TMPDIR:-/tmp}/diff-native.XXXXXXXX")"
printf 'Native comparison directory %s\n' "$run"
tar -xf "$archive" -C "$run"
mkdir "$run/adapter"
cp -R "$adapter/src" "$adapter/Cargo.toml" "$adapter/Cargo.lock" "$run/adapter/"
cp "$adapter/native/comparison.rs" "$run/"
cd "$run"
rustc +1.94.1 -vV | tee rustc.txt
for profile in debug release; do
    options=()
    rust_options=(-C opt-level=0 -C debug-assertions=yes -C overflow-checks=yes)
    if [[ "$profile" == release ]]; then
        options=(--release)
        rust_options=(-C opt-level=3 -C debug-assertions=no -C overflow-checks=no)
    fi
    cargo +1.94.1 build --offline --locked --manifest-path adapter/Cargo.toml ${options[@]+"${options[@]}"}
    output="adapter/target/$profile"
    rustc +1.94.1 --edition=2015 --crate-type=rlib --crate-name=diff "${rust_options[@]}" \
        diff-0.1.13/src/lib.rs -o "$output/libdiff.rlib"
    rustc +1.94.1 --edition=2021 "${rust_options[@]}" comparison.rs \
        --extern "diff=$output/libdiff.rlib" \
        --extern "adapted=$output/libdiff_creusot.rlib" \
        -L "dependency=$output/deps" -o "$output/comparison"
    "$output/comparison" | tee "$profile.log"
done
