#!/usr/bin/env bash
set -euo pipefail
adapter="$(cd "$(dirname "$0")/.." && pwd)"
digest=daf8dba3b7eb870caf1ddeed7bc9d2a049f3cfdfae7cb521b087cc33ae4c49da
archive="${1:-$adapter/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
run="$(mktemp -d "${TMPDIR:-/tmp}/urlencoding-native.XXXXXXXX")"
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
    rustc +1.94.1 --edition=2021 --crate-type=rlib --crate-name=urlencoding "${rust_options[@]}" \
        urlencoding-2.1.3/src/lib.rs -o "$output/liburlencoding.rlib"
    rustc +1.94.1 --edition=2021 --test "${rust_options[@]}" comparison.rs \
        --extern "urlencoding=$output/liburlencoding.rlib" \
        --extern "urlencoding_creusot=$output/liburlencoding_creusot.rlib" \
        -L "dependency=$output/deps" -o "$output/comparison"
    "$output/comparison" | tee "$profile.log"
done
