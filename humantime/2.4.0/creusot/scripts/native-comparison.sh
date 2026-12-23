#!/bin/bash
# Native differential check of the adapted-derive impls against the unmodified release.
set -euo pipefail
base="$(cd "$(dirname "$0")/.." && pwd)"
digest=15cdd26707701c53297e2fa6afb323d55fbc1d0810c3aec078ae3ef0424c3c15
archive="${1:-$base/../.work/cache/$digest.crate}"
test "$(shasum -a 256 "$archive" | cut -d' ' -f1)" = "$digest"
job=$(mktemp -d /private/tmp/humantime-comparison.XXXXXXXX)
echo "$job"
tar -xf "$archive" -C "$job"
python3.11 -I "$base/scripts/adapt_derives.py" "$base/src" "$job/adapted"
cp "$base/native/comparison.rs" "$job"
cd "$job"
rustc +1.94.1 -vV
for profile in debug release; do
    flags=(--edition=2021 -C opt-level=0 -C debug-assertions=yes -C overflow-checks=yes)
    if [[ "$profile" == release ]]; then
        flags=(--edition=2021 -C opt-level=3 -C debug-assertions=no -C overflow-checks=no)
    fi
    out="$job/out-$profile"
    mkdir "$out"
    rustc +1.94.1 "${flags[@]}" --crate-type=rlib --crate-name=release humantime-2.4.0/src/lib.rs -o "$out/librelease.rlib"
    rustc +1.94.1 "${flags[@]}" --crate-type=rlib --crate-name=adapted adapted/lib.rs -o "$out/libadapted.rlib"
    rustc +1.94.1 "${flags[@]}" comparison.rs --extern "release=$out/librelease.rlib" --extern "adapted=$out/libadapted.rlib" -o "$out/comparison"
    echo "profile $profile"
    "$out/comparison"
done
