#!/bin/bash
set -euo pipefail
base="$(cd "$(dirname "$0")/.." && pwd)"
digest=e0921b3876b3a1df8a1c9f912e7f94342458022c2e84288015893d83c4d62a79
archive="${1:-$base/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
job=$(mktemp -d /private/tmp/clap-comparison.XXXXXXXX)
echo "$job"
tar -xf "$archive" -C "$job"
mkdir "$job/adapted"
cp -R "$base/src" "$base/Cargo.toml" "$base/Cargo.lock" "$job/adapted/"
cp "$job/clap_lex-1.1.2/README.md" "$job/adapted/"
cp "$base/native/comparison.rs" "$job"
cd "$job"
rustc +1.94.1 -vV
for profile in debug release; do
    flags=(--edition=2024 -C opt-level=0 -C debug-assertions=yes -C overflow-checks=yes)
    cargo_flags=(--locked --offline --manifest-path adapted/Cargo.toml)
    if [[ "$profile" == release ]]; then
        flags=(--edition=2024 -C opt-level=3 -C debug-assertions=no -C overflow-checks=no)
        cargo_flags+=(--release)
    fi
    cargo +1.94.1 build "${cargo_flags[@]}"
    out="adapted/target/$profile"
    rustc +1.94.1 "${flags[@]}" --crate-type=rlib --crate-name=release clap_lex-1.1.2/src/lib.rs -o "$out/librelease.rlib"
    rustc +1.94.1 "${flags[@]}" comparison.rs --extern "release=$out/librelease.rlib" --extern "adapted=$out/libclap_lex.rlib" -L "dependency=$out/deps" -o "$out/comparison"
    "$out/comparison"
done
