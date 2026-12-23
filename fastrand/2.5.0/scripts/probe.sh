#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/environment.sh"
cd "$FASTRAND_ROOT"
export PATH="$FASTRAND_ROOT/.work/selected-tools/aeneas/bin:$FASTRAND_ROOT/.work/selected-tools/aeneas/charon/bin:$PATH" CARGO_NET_OFFLINE=true
run=$(mktemp -d "$PWD/.work/probe-extra.XXXXXXXX")
echo "$run"
export CARGO_TARGET_DIR="$run/target"
for api in f32_inclusive f64_inclusive f32 f64 bool u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize char digit uppercase lowercase alphabetic alphanumeric choice shuffle fill choose_multiple new global_rng::seed global_rng::get_seed global_rng::bool; do
    path="crate::Rng::$api"
    if [[ "$api" == global_rng::* ]]; then path="crate::$api"; fi
    dir="$run/${api//::/_}"
    mkdir "$dir"
    if ! charon cargo --preset=aeneas --remove-unused-clauses --include 'core::num::_::wrapping_neg' --start-from "$path" --dest-file "$dir/Probe.llbc" -- --lib --locked >"$dir/charon.log" 2>&1; then
        echo "$api charon"
    elif ! aeneas -backend lean -dest "$dir" "$dir/Probe.llbc" >"$dir/aeneas.log" 2>&1; then
        echo "$api aeneas"
    elif [[ ! -s "$dir/Probe.lean" ]] || ! grep -q 'rust_fun' "$dir/Probe.lean"; then
        echo "$api missing"
    elif grep -Eq 'axiom|sorry|admit' "$dir/Probe.lean"; then
        echo "$api incomplete"
    else
        echo "$api inspect"
    fi
done | tee "$run/outcomes"
