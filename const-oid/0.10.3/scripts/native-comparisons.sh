#!/usr/bin/env bash
set -euo pipefail

archive=${1:?Pass the pinned const-oid-0.10.3.crate archive}
archive="$(cd "$(dirname "$archive")" && pwd)/$(basename "$archive")"
cd "$(dirname "$0")/.."
expected=be95d4a884358a21a199689323c29e9256b4a1b315e22f183d155422041d3a9a
actual="$(shasum -a 256 "$archive" | cut -d ' ' -f 1)"
if [[ "$actual" != "$expected" ]]; then
    printf 'The crate archive checksum differs from the pinned release.\n' >&2
    exit 1
fi

mkdir -p .work
output="$(mktemp -d "$PWD/.work/native-comparisons.XXXXXX")"
tar -xf "$archive" -C "$output"
rustc +1.94.1 -vV | tee "$output/rustc.txt"
sources=("$output/const-oid-0.10.3/src/lib.rs")
names=(release)
if [[ "${2:-}" == --compare-adapted ]]; then
    sources+=("$PWD/.work/extract/src/lib.rs")
    names+=(adapted)
fi
for index in "${!sources[@]}"; do
    source="${sources[$index]}"
    name="${names[$index]}"
    for profile in debug release; do
        flags=(-C opt-level=0 -C debug-assertions=yes -C overflow-checks=yes)
        if [[ "$profile" == release ]]; then
            flags=(-C opt-level=3 -C debug-assertions=no -C overflow-checks=no)
        fi
        folder="$output/$name-$profile"
        mkdir "$folder"
        library="$folder/libconst_oid.rlib"
        tests="$folder/comparisons"
        rustc +1.94.1 --edition=2024 --crate-name=const_oid --crate-type=rlib "${flags[@]}" "$source" -o "$library"
        rustc +1.94.1 --edition=2024 --test "${flags[@]}" verification/native/comparisons.rs \
            --extern "const_oid=$library" -o "$tests"
        "$tests" --nocapture | tee "$folder/comparisons.log"
    done
done

printf 'Native comparison evidence in %s\n' "$output"
