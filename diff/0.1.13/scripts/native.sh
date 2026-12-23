#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root="$PWD"
d=$(mktemp -d /private/tmp/diff-native.XXXXXXXX)
echo "$d"
cp -R .work/source "$d/upstream"
cd "$d/upstream"
cmp Cargo.lock "$root/Cargo.lock"
rustc +1.94.1 -vV
cargo +1.94.1 test --locked
cd "$d"
for level in 0 3; do
    flags=(-C opt-level=$level)
    rustc +1.94.1 "${flags[@]}" --crate-type rlib --crate-name diff upstream/src/lib.rs -o libdiff.rlib
    rustc +1.94.1 "${flags[@]}" --edition=2021 --crate-type rlib --crate-name adapted "$root/verification/adaptation/src/lib.rs" -o libadapted.rlib
    rustc +1.94.1 "${flags[@]}" --edition=2021 --extern diff=libdiff.rlib --extern adapted=libadapted.rlib "$root/verification/native/comparison.rs" -o comparison
    ./comparison
    rustc +1.94.1 "${flags[@]}" --edition=2021 --extern diff=libdiff.rlib "$root/verification/native/size.rs" -o size
    if ./size >"size-$level.log" 2>&1; then echo 'Expected size failure missing'; exit 1; fi
    if [[ "$level" == 0 ]]; then
        grep 'attempt to multiply with overflow' "size-$level.log"
    else
        grep 'index out of bounds: the len is 0 but the index is 1' "size-$level.log"
    fi
done
