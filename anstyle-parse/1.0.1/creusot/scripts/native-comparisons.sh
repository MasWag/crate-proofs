#!/bin/bash
# Native comparison of the annotated Creusot copy against the release crate.
# Usage: native-comparisons.sh [ANSTYLE_CRATE] [UTF8PARSE_CRATE]
# Builds (Rust 1.94.1, debug and optimized):
#   * the release anstyle-parse 1.0.1 (default features) linked to the registry utf8parse 0.2.2,
#     both compiled with rustc from their checksum-pinned crate archives;
#   * the annotated copy (cfg(creusot) off) with its locked Cargo workspace;
# and runs native/comparison.rs, which compares both on every 1- and 2-byte input, every
# 3-byte input with a lead first byte (Utf8Parser::add) and additional longer inputs.
set -euo pipefail
base="$(cd "$(dirname "$0")/.." && pwd)"
anstyle_digest=a0571a23d2188b4aae7adc1df454cc81d6232cf37674fa717ac119f6c74d0dc1
utf8parse_digest=06abde3611657adf66d383f00b093d7faecc7fa57071cce2578660c9f1010821
anstyle="${1:-$base/../.work/cache/$anstyle_digest.crate}"
utf8parse="${2:-$HOME/.cargo/registry/cache/index.crates.io-1949cf8c6b5b557f/utf8parse-0.2.2.crate}"
test "$(shasum -a 256 "$anstyle" | cut -d' ' -f1)" = "$anstyle_digest"
test "$(shasum -a 256 "$utf8parse" | cut -d' ' -f1)" = "$utf8parse_digest"
job=$(mktemp -d /private/tmp/anstyle-comparison.XXXXXXXX)
echo "$job"
tar -xf "$anstyle" -C "$job"
tar -xf "$utf8parse" -C "$job"
mkdir "$job/annotated"
cp -R "$base/src" "$base/Cargo.toml" "$base/Cargo.lock" "$job/annotated/"
cp "$base/native/comparison.rs" "$job"
cd "$job"
rustc +1.94.1 -vV
for profile in debug release; do
    flags=(-C opt-level=0 -C debug-assertions=yes -C overflow-checks=yes)
    cargo_flags=(--locked --offline --manifest-path annotated/Cargo.toml)
    if [[ "$profile" == release ]]; then
        flags=(-C opt-level=3 -C debug-assertions=no -C overflow-checks=no)
        cargo_flags+=(--release)
    fi
    cargo +1.94.1 build "${cargo_flags[@]}"
    out="annotated/target/$profile"
    rustc +1.94.1 "${flags[@]}" --edition=2018 --crate-type=rlib --crate-name=utf8parse \
        utf8parse-0.2.2/src/lib.rs -o "$out/libutf8parse_release.rlib"
    rustc +1.94.1 "${flags[@]}" --edition=2021 --crate-type=rlib --crate-name=release \
        --cfg 'feature="utf8"' --cfg 'feature="default"' \
        --extern "utf8parse=$out/libutf8parse_release.rlib" \
        anstyle-parse-1.0.1/src/lib.rs -o "$out/librelease.rlib"
    rustc +1.94.1 "${flags[@]}" --edition=2021 comparison.rs \
        --extern "release=$out/librelease.rlib" --extern "annotated=$out/libanstyle_parse.rlib" \
        -L "dependency=$out/deps" -L "dependency=$out" -o "$out/comparison"
    "$out/comparison"
done
