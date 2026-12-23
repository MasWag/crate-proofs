#!/usr/bin/env bash
set -euo pipefail
adapter="$(cd "$(dirname "$0")/.." && pwd)"
digest=da7c62ceae207dd37ea5b845da6a0696c799f85e97da1ab5b7910be3c1c80223
archive="${1:-$adapter/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
run="$(mktemp -d "${TMPDIR:-/tmp}/fastrand-native.XXXXXXXX")"
printf 'Native comparison directory %s\n' "$run"
tar -xf "$archive" -C "$run"
mkdir "$run/adapter"
cp -R "$adapter/src" "$adapter/Cargo.toml" "$adapter/Cargo.lock" "$run/adapter/"
cp "$adapter"/native/*.rs "$run/"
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
    rustc +1.94.1 --edition=2018 --cfg 'feature="std"' --cfg 'feature="alloc"' --crate-type=rlib --crate-name=upstream "${rust_options[@]}" \
        fastrand-2.5.0/src/lib.rs -o "$output/libupstream.rlib"
    deps=(-L "dependency=$output/deps")
    for dir in "$output"/build/*/*/out; do
        if [[ -d "$dir" ]]; then deps+=(-L "dependency=$dir"); fi
    done
    model=$(find "$output" -type f -name 'libcreusot_std-*.rlib')
    test -f "$model"
    rustc +1.94.1 --edition=2021 --extern "creusot_std=$model" "${rust_options[@]}" comparison.rs \
        --extern "upstream=$output/libupstream.rlib" \
        --extern "adapted=$output/libfastrand_creusot.rlib" \
        "${deps[@]}" -o "$output/comparison"
    "$output/comparison" | tee "$profile.log"
done
