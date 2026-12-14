#!/usr/bin/env bash
set -euo pipefail
version="$(cd "$(dirname "${BASH_SOURCE[0]}")/../../../.." && pwd)"
profile="$version/aeneas/profiles/bytes"
python3 "$profile/scripts/prepare-source.py" --check
work="$(mktemp -d "${TMPDIR:-/tmp}/clap-lex-correspondence.XXXXXXXX")"
trap 'rm -rf "$work"' EXIT
for configuration in debug optimized; do
    flags=(-C opt-level=0)
    if [[ "$configuration" == optimized ]]; then
        flags=(-C opt-level=3)
    fi
    rustc +1.94.1 --edition=2024 --crate-type=lib --crate-name release \
        "$version/.work/source/src/lib.rs" -o "$work/librelease.rlib" "${flags[@]}"
    rustc +1.94.1 --edition=2024 --crate-type=lib --crate-name adapted \
        "$version/.work/bytes/src/lib.rs" -o "$work/libadapted.rlib" "${flags[@]}"
    rustc +1.94.1 --edition=2024 "$version/verification/bytes/correspondence.rs" \
        --extern "release=$work/librelease.rlib" --extern "adapted=$work/libadapted.rlib" \
        -o "$work/compare" "${flags[@]}"
    "$work/compare"
done
