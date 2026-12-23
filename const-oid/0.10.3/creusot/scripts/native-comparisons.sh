#!/usr/bin/env bash
set -euo pipefail
adapter="$(cd "$(dirname "$0")/.." && pwd)"
digest=be95d4a884358a21a199689323c29e9256b4a1b315e22f183d155422041d3a9a
archive="${1:-$adapter/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
run="$(mktemp -d "${TMPDIR:-/tmp}/const-oid-native.XXXXXXXX")"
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
    rustc +1.94.1 --edition=2024 --crate-type=rlib --crate-name=const_oid "${rust_options[@]}" \
        const-oid-0.10.3/src/lib.rs -o "$output/libconst_oid.rlib"
    rustc +1.94.1 --edition=2024 --test "${rust_options[@]}" comparison.rs \
        --extern "const_oid=$output/libconst_oid.rlib" \
        --extern "const_oid_creusot=$output/libconst_oid_creusot.rlib" \
        -L "dependency=$output/deps" -o "$output/comparison"
    "$output/comparison" | tee "$profile.log"
done
