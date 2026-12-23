#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
tmp=$(mktemp -d "${TMPDIR:-/tmp}/fastrand-test.XXXXXXXX")
echo "$tmp"
cp -R .work/source "$tmp/upstream"
cd "$tmp/upstream"
cmp Cargo.lock "$root/Cargo.lock"
rustc +1.94.1 -vV
cargo +1.94.1 test --locked --offline
cargo +1.94.1 check --locked --offline --no-default-features
for level in 0 3; do
    rustc +1.94.1 --edition=2018 --crate-type rlib --crate-name fastrand --cfg 'feature="std"' --cfg 'feature="alloc"' -C opt-level="$level" src/lib.rs -o "$tmp/libfastrand.rlib"
    for test in fork stream boundaries; do
        rustc +1.94.1 --edition=2021 --extern fastrand="$tmp/libfastrand.rlib" -C opt-level="$level" "$root/verification/native/$test.rs" -o "$tmp/$test"
        "$tmp/$test"
    done
done
