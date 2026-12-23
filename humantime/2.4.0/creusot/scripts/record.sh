#!/usr/bin/env bash
# Run from an authorized clean, pushed checkout with cargo-proofs 0.5.0 on PATH.
set -euo pipefail
cd "$(dirname "$0")/.."
export CREUSOT_DATA_HOME="${CREUSOT_DATA_HOME:-$HOME/.local/share/creusot-v0.14.0/data}"
export RUSTUP_TOOLCHAIN=nightly-2026-08-03 CARGO_NET_OFFLINE=true
export PATH="$CREUSOT_DATA_HOME/bin:$CREUSOT_DATA_HOME/../cargo/bin:$PATH"
export WHY3CONFIG="$CREUSOT_DATA_HOME/creusot_why3.conf"
export DUNE_DIR_LOCATIONS="why3find:lib:$CREUSOT_DATA_HOME/share/why3find"
[[ $(cargo proofs --version) == "cargo proofs 0.5.0" ]]
targets=()
names="$(python3.11 -c 'import json; print("\n".join("verif/humantime_rlib/" + k + ".coma" for k,v in json.load(open("targets.json"))["release"].items() if v["expect"] == "proved"))')"
while IFS= read -r name; do
    [[ -n "$name" ]] || exit 1
    targets+=("$name")
done <<< "$names"
exec cargo proofs run --manifest-path Cargo.toml -- cargo creusot --no-cache --why3session -j 3 "${targets[@]}"
