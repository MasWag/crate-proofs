#!/bin/bash
# Build the locked release and the Creusot verification copy natively (debug and
# release) and compare their observable behaviour on the inputs in comparison.rs.
set -euo pipefail
base="$(cd "$(dirname "$0")/.." && pwd)"
digest=d5848f5a9e8117cf94f2f90faac24a87ff81600ff8628c1e3deaab572e76bfa1
archive="${1:-$base/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
job=$(mktemp -d /private/tmp/mime-comparison.XXXXXXXX)
echo "$job"
tar -xf "$archive" -C "$job"
mkdir "$job/adapted"
cp -R "$base/src" "$base/Cargo.toml" "$base/Cargo.lock" "$job/adapted/"
cp "$base/native/comparison.rs" "$job"
cd "$job"
rustc +1.94.1 -vV
cargo +1.94.1 test --locked --offline --manifest-path adapted/Cargo.toml --lib 2>&1 | grep "test result"
for profile in debug release; do
    flags=(--edition=2015 -C opt-level=0 -C debug-assertions=yes -C overflow-checks=yes)
    cflags=(--edition=2021 -C opt-level=0 -C debug-assertions=yes -C overflow-checks=yes)
    cargo_flags=(--locked --offline --manifest-path adapted/Cargo.toml)
    if [[ "$profile" == release ]]; then
        flags=(--edition=2015 -C opt-level=3 -C debug-assertions=no -C overflow-checks=no)
        cflags=(--edition=2021 -C opt-level=3 -C debug-assertions=no -C overflow-checks=no)
        cargo_flags+=(--release)
    fi
    cargo +1.94.1 build "${cargo_flags[@]}"
    out="adapted/target/$profile"
    rustc +1.94.1 "${flags[@]}" --crate-type=rlib --crate-name=release mime-0.3.18/src/lib.rs -o "$out/librelease.rlib"
    rustc +1.94.1 "${cflags[@]}" comparison.rs --extern "release=$out/librelease.rlib" --extern "adapted=$out/libmime.rlib" -L "dependency=$out/deps" -o "$out/comparison"
    "$out/comparison"
done
