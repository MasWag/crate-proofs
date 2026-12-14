#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/environment.sh"
cd "$FASTRAND_ROOT"
export PATH="$FASTRAND_ROOT/.work/selected-tools/aeneas/bin:$FASTRAND_ROOT/.work/selected-tools/aeneas/charon/bin:$PATH" CARGO_NET_OFFLINE=true
run=$(mktemp -d "$PWD/.work/traits.XXXXXXXX")
echo "$run"
export CARGO_TARGET_DIR="$run/target"
for api in '{impl core::cmp::PartialEq for crate::Rng}::eq' '{impl core::fmt::Debug for crate::Rng}::fmt' '{impl core::default::Default for crate::Rng}::default'; do
    dir="$run/${api##*::}"
    mkdir "$dir"
    if ! charon cargo --preset=aeneas --remove-unused-clauses --start-from "$api" --dest-file "$dir/Probe.llbc" -- --lib --locked >"$dir/charon.log" 2>&1; then
        echo "$api charon"
    elif ! aeneas -backend lean -dest "$dir" "$dir/Probe.llbc" >"$dir/aeneas.log" 2>&1; then
        echo "$api aeneas"
    else
        grep -E 'axiom|sorry|def Rng' "$dir/Probe.lean" || echo 'inspect output'
    fi
done
