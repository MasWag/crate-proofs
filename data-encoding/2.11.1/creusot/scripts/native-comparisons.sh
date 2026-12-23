#!/usr/bin/env bash
set -euo pipefail
adapter="$(cd "$(dirname "$0")/.." && pwd)"
digest=4583a4551df46e2792f82ceeac45e850d2e2d5debba0b91f102385cda5b11f06
archive="${1:-$adapter/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
run="$(mktemp -d "${TMPDIR:-/tmp}/data-encoding-native.XXXXXXXX")"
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
    mkdir -p "$output/release-crate"
    rustc +1.94.1 --edition=2018 --crate-type=rlib --crate-name=data_encoding "${rust_options[@]}" \
        --cfg 'feature="std"' --cfg 'feature="alloc"' \
        data-encoding-2.11.1/src/lib.rs -o "$output/release-crate/libdata_encoding.rlib"
    rustc +1.94.1 --edition=2021 --test "${rust_options[@]}" comparison.rs \
        --extern "data_encoding=$output/release-crate/libdata_encoding.rlib" \
        --extern "data_encoding_creusot=$output/libdata_encoding.rlib" \
        -L "dependency=$output/deps" -o "$output/comparison"
    "$output/comparison" | tee "$profile.log"
done
