#!/usr/bin/env bash
set -euo pipefail
adapter="$(cd "$(dirname "$0")/.." && pwd)"
digest=91f31660ea130ce1816a0025f078cc9805aa40e6d4bf9e6f464effaea7c4c6fc
archive="${1:-$adapter/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
run="$(mktemp -d /private/tmp/bytesize-native.XXXXXXXX)"
tar -xf "$archive" -C "$run"
cp -R "$adapter/src" "$adapter/Cargo.toml" "$adapter/Cargo.lock" "$run/"
cd "$run"
cargo +1.94.1 build --locked --offline
rustc +1.94.1 --edition=2024 --crate-type rlib --crate-name release_bytesize --cfg 'feature="std"' bytesize-2.9.0/src/lib.rs
rustc +1.94.1 --edition=2024 --extern release_bytesize=librelease_bytesize.rlib \
    --extern bytesize=target/debug/libbytesize.rlib -L dependency=target/debug/deps \
    "$adapter/native/comparison.rs" -o comparison
./comparison
