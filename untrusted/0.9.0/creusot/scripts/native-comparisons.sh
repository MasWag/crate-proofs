#!/usr/bin/env bash
set -euo pipefail
adapter="$(cd "$(dirname "$0")/.." && pwd)"
digest=8ecb6da28b8a351d773b68d5825ac39017e680750f980f3a1a85cd8dd28a47c1
archive="${1:-$adapter/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
run="$(mktemp -d /private/tmp/untrusted-native.XXXXXXXX)"
tar -xf "$archive" -C "$run"
mkdir "$run/overlay"
cp -R "$adapter/src" "$adapter/Cargo.toml" "$adapter/Cargo.lock" "$run/overlay/"
cd "$run"
cp -R untrusted-0.9.0/tests overlay/
cargo +1.94.1 generate-lockfile --offline --manifest-path untrusted-0.9.0/Cargo.toml
for package in untrusted-0.9.0 overlay; do
    cp "$adapter/native/boundaries.rs" "$package/tests/"
    cargo +1.94.1 test --locked --offline --manifest-path "$package/Cargo.toml"
done
