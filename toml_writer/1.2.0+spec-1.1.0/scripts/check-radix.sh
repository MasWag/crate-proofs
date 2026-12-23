#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3.11 ../../scripts/aeneas-manage.py check-source "$PWD"
out="$(mktemp -d "$PWD/.work/radix.XXXXXXXX")"
echo "$out"
rustc +1.94.1 --edition 2024 --crate-name toml_writer --crate-type rlib \
    --cfg 'feature="std"' --cfg 'feature="alloc"' .work/source/src/lib.rs -o "$out/libtoml_writer.rlib"
for t in i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize; do
    { echo "type Number = $t;"; cat verification/native/radix.rs; } > "$out/$t.rs"
    build=(rustc +1.94.1 --edition 2024 -A unused-imports "$out/$t.rs" --extern "toml_writer=$out/libtoml_writer.rlib" -o "$out/check")
    "${build[@]}" --cfg control
    "$out/check"
    if "${build[@]}" 2>"$out/$t.log"; then
        test "$t" = i32
        "$out/check"
        echo "$t decimal and hex passed"
    else
        test "$t" != i32
        grep -q 'E0277' "$out/$t.log"
        grep -q 'PartialOrd<i32>' "$out/$t.log"
        echo "$t decimal passed, format rejected with E0277"
    fi
done
