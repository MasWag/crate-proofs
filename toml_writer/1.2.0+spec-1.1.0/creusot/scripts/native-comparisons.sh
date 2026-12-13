#!/usr/bin/env bash
set -euo pipefail
adapter="$(cd "$(dirname "$0")/.." && pwd)"
digest=009dbb7700f11c55ef83aebbe4c0e9cf1f1ac0844bd8d6f00dc38f302026e13a
archive="${1:-$adapter/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
run="$(mktemp -d "${TMPDIR:-/tmp}/toml-writer-native.XXXXXXXX")"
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
    rustc +1.94.1 --edition=2024 --cfg 'feature="std"' --cfg 'feature="alloc"' --crate-type=rlib --crate-name=toml_writer "${rust_options[@]}" \
        toml_writer-1.2.0+spec-1.1.0/src/lib.rs -o "$output/libtoml_writer.rlib"
    rustc +1.94.1 --edition=2024 --test "${rust_options[@]}" comparison.rs \
        --extern "toml_writer=$output/libtoml_writer.rlib" \
        --extern "toml_writer_creusot=$output/libtoml_writer_creusot.rlib" \
        -L "dependency=$output/deps" -o "$output/comparison"
    "$output/comparison" | tee "$profile.log"
done
