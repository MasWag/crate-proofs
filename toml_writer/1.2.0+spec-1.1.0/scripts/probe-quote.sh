#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/environment.sh
root="$PWD"
export PATH="$root/.work/selected-tools/aeneas/bin:$root/.work/selected-tools/aeneas/charon/bin:$PATH"
dir="$(mktemp -d /private/tmp/toml-quote.XXXXXXXX)"
echo "$dir"
cp verification/probes/quote.rs "$dir/lib.rs"
cd "$dir"
for name in tab quote; do
    mkdir "$name"
    charon rustc --preset=aeneas --start-from "crate::$name" --dest-file "$dir/$name/Probe.llbc" \
        -- --crate-name probe --crate-type lib --edition=2024 lib.rs >"$name/charon.log" 2>&1
    aeneas -backend lean -dest "$name" "$dir/$name/Probe.llbc" >"$name/aeneas.log" 2>&1
    grep 'toStr' "$name/Probe.lean"
    (cd "$root/.work/selected-proofs" && lake env lean "$dir/$name/Probe.lean")
done
