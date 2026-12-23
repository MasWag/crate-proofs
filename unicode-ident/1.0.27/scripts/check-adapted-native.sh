#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source="$root/.work/adapted-input"
ucd="$root/.work/unicode-reference/DerivedCoreProperties.txt"
output="$(mktemp -d "$root/.work/adapted-native.XXXXXXXX")"

rustc --edition=2021 --crate-name unicode_ident --crate-type rlib \
    -C opt-level=3 -C overflow-checks=yes -C debug-assertions=yes \
    "$source/src/lib.rs" -o "$output/libunicode_ident.rlib"
UNICODE_IDENT_RELEASE_SOURCE="$root/.work/source" rustc --edition=2021 \
    -C opt-level=3 -C overflow-checks=yes \
    --extern "unicode_ident=$output/libunicode_ident.rlib" \
    "$root/verification/native_xid.rs" -o "$output/check"
"$output/check" "$ucd"
