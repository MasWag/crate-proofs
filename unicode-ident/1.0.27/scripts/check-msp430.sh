#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RELEASE="$ROOT/.work/source"
OUTPUT="$ROOT/.work/msp430-xid"
TOOLCHAIN=nightly-2026-09-17
TARGET=msp430-none-elf
RUST=(rustc "+$TOOLCHAIN" --target "$TARGET")
LLVM_BIN="${LLVM_BIN:-/opt/homebrew/opt/llvm/bin}"
RUST_LIBRARY="$(rustc "+$TOOLCHAIN" --print sysroot)/lib/rustlib/src/rust/library"
SYSROOT="$OUTPUT/sysroot"
SYSROOT_LIB="$SYSROOT/lib/rustlib/$TARGET/lib"

(
    cd "$RELEASE"
    shasum -a 256 -c <<'EOF_HASHES'
791145588ec0a58595868a0de11df90b31ecdbcd5142e1aaa8cdaad12aaf3783  src/lib.rs
88cc4f427e7335cda9549cf07e3068a78c53f54804ae3057f184295872eb40a4  src/tables.rs
EOF_HASHES
)

"${RUST[@]}" --version --verbose
"${RUST[@]}" --print cfg | grep '^target_pointer_width="16"$'
"$LLVM_BIN/opt" --version

mkdir -p "$SYSROOT_LIB"
"${RUST[@]}" --edition=2024 --crate-name core --crate-type rlib -O -C panic=abort \
    -Z force-unstable-if-unmarked "$RUST_LIBRARY/core/src/lib.rs" -o "$SYSROOT_LIB/libcore.rlib"
"${RUST[@]}" --edition=2024 --crate-name compiler_builtins --crate-type rlib -O -C panic=abort \
    -Z force-unstable-if-unmarked --sysroot "$SYSROOT" \
    --cfg 'feature="compiler-builtins"' --cfg 'feature="unmangled-names"' \
    "$RUST_LIBRARY/compiler-builtins/compiler-builtins/src/lib.rs" \
    -o "$SYSROOT_LIB/libcompiler_builtins.rlib"
"${RUST[@]}" --edition=2021 --crate-name unicode_ident --crate-type rlib -O -C embed-bitcode=yes \
    --sysroot "$SYSROOT" --emit="link=$OUTPUT/libunicode_ident.rlib,llvm-ir=$OUTPUT/release.ll" \
    "$RELEASE/src/lib.rs"
"${RUST[@]}" --edition=2021 --crate-name unicode_ident_probe --crate-type rlib -O -C lto=fat \
    --sysroot "$SYSROOT" --extern "unicode_ident=$OUTPUT/libunicode_ident.rlib" \
    --emit=llvm-ir "$ROOT/verification/msp430_xid.rs" -o "$OUTPUT/probe.ll"
"$LLVM_BIN/llvm-link" "$OUTPUT/probe.ll" "$OUTPUT/release.ll" -o "$OUTPUT/linked.bc"
"$LLVM_BIN/opt" -O3 "$OUTPUT/linked.bc" -S -o "$OUTPUT/evaluated.ll"
"$LLVM_BIN/llc" "$OUTPUT/evaluated.ll" -o "$OUTPUT/evaluated.s"

supplementary="$(sed -n '/^define .*@supplementary_membership(/,/^}/p' "$OUTPUT/evaluated.ll")"
bmp="$(sed -n '/^define .*@bmp_membership(/,/^}/p' "$OUTPUT/evaluated.ll")"
printf '%s\n\n%s\n' "$supplementary" "$bmp"
grep -q '^  ret i8 0$' <<< "$supplementary"
grep -q '^  ret i8 3$' <<< "$bmp"
