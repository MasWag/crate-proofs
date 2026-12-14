#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
d=$(mktemp -d /private/tmp/urlencoding-native.XXXXXXXX)
echo "$d"
cd "$d"
export CARGO_NET_OFFLINE=true
rustc +1.94.1 -vV
for manifest in "$root/Cargo.toml" "$root/verification/adaptation/Cargo.toml"; do
    cargo +1.94.1 test --locked --offline --manifest-path "$manifest" --target-dir "$d/$(dirname "$manifest" |xargs basename)-tests"
done
for level in 0 3; do
    flags=(--edition 2021 -C opt-level=$level)
    if [[ "$level" == 0 ]]; then flags+=(-C debug-assertions=yes -C overflow-checks=yes);fi
    rustc +1.94.1 "${flags[@]}" --crate-type rlib --crate-name release "$root/.work/source/src/lib.rs" -o librelease.rlib
    rustc +1.94.1 "${flags[@]}" --crate-type rlib --crate-name adapted "$root/verification/adaptation/src/lib.rs" -o libadapted.rlib
    for test in alloc comparisons; do
        rustc +1.94.1 "${flags[@]}" --extern release=librelease.rlib --extern adapted=libadapted.rlib "$root/verification/native/$test.rs" -o "$test"
        "./$test"
    done
done
