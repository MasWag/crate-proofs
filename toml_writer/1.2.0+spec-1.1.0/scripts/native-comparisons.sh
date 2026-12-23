#!/usr/bin/env bash
set -euo pipefail

archive=${1:?Pass the pinned toml_writer-1.2.0+spec-1.1.0.crate archive}
archive="$(cd "$(dirname "$archive")" && pwd)/$(basename "$archive")"
cd "$(dirname "$0")/.."
expected=009dbb7700f11c55ef83aebbe4c0e9cf1f1ac0844bd8d6f00dc38f302026e13a
actual="$(shasum -a 256 "$archive" | cut -d ' ' -f 1)"
if [[ "$actual" != "$expected" ]]; then
    printf 'The crate archive checksum differs from the pinned release.\n' >&2
    exit 1
fi

mkdir -p .work
output="$(mktemp -d "$PWD/.work/native-comparisons.XXXXXX")"
tar -xf "$archive" -C "$output"
rustc +1.94.1 -vV | tee "$output/rustc.txt"
sources=("$output/toml_writer-1.2.0+spec-1.1.0/src/lib.rs")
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
        library="$folder/libtoml_writer.rlib"
        tests="$folder/comparisons"
        rustc +1.94.1 --edition=2024 --crate-name=toml_writer --crate-type=rlib --cfg 'feature="std"' --cfg 'feature="alloc"'  "${flags[@]}" "$source" -o "$library"
        rustc +1.94.1 --edition=2024 "${flags[@]}" verification/native/comparisons.rs \
            --extern "toml_writer=$library" -o "$tests"
        "$tests" > "$folder/corpus"
        if [[ "$name-$profile" == release-debug ]]; then
            python3.11 verification/native/readback.py "$folder/corpus"
        else
            cmp "$output/release-debug/corpus" "$folder/corpus"
        fi
        shasum -a 256 "$folder/corpus"
    done
done

printf 'Native comparison evidence in %s\n' "$output"
