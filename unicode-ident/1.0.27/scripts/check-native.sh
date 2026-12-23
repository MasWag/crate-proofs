#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
SOURCE="$ROOT/.work/source"
UCD="${1:-$ROOT/.work/unicode-reference/DerivedCoreProperties.txt}"
OUTPUT="$ROOT/.work/native-xid"

check_digest() {
    local expected="$1" file="$2" actual
    actual="$(shasum -a 256 "$file")"
    if [[ "${actual%% *}" != "$expected" ]]; then
        echo "Unexpected SHA-256 for $file" >&2
        exit 1
    fi
}

check_digest 791145588ec0a58595868a0de11df90b31ecdbcd5142e1aaa8cdaad12aaf3783 "$SOURCE/src/lib.rs"
check_digest 88cc4f427e7335cda9549cf07e3068a78c53f54804ae3057f184295872eb40a4 "$SOURCE/src/tables.rs"
check_digest 09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9 "$UCD"

mkdir -p "$OUTPUT"
rustc +1.94.1 --version --verbose
rustc +1.94.1 --edition=2021 --crate-name unicode_ident --crate-type rlib \
    -C opt-level=3 -C overflow-checks=yes -C debug-assertions=yes \
    "$SOURCE/src/lib.rs" -o "$OUTPUT/libunicode_ident.rlib"
UNICODE_IDENT_RELEASE_SOURCE="$SOURCE" rustc +1.94.1 --edition=2021 \
    -C opt-level=3 -C overflow-checks=yes \
    --extern "unicode_ident=$OUTPUT/libunicode_ident.rlib" \
    "$ROOT/verification/native_xid.rs" -o "$OUTPUT/check"
"$OUTPUT/check" "$UCD"
