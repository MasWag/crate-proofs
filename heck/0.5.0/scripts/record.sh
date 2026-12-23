#!/usr/bin/env bash
# Record the three mapped release forwarding claims using the pinned CLI.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
repo="$(cd "$root/../.." && pwd)"
profile="$root/aeneas/profiles/default"
bash "$root/scripts/setup.sh"
export AENEAS_TOOL_CACHE="${AENEAS_TOOL_CACHE:-$repo/.work/tools}"
export AENEAS_ARCHIVE_CACHE="${AENEAS_ARCHIVE_CACHE:-$root/.work/cache}"
export AENEAS_LAKE_CACHE="${AENEAS_LAKE_CACHE:-$root/.work/selected-proofs/.lake/packages}"
export RUSTUP_TOOLCHAIN ELAN_TOOLCHAIN
RUSTUP_TOOLCHAIN="$(python3.11 -c 'import json, sys; print(json.load(open(sys.argv[1]))["native_rust"])' "$profile/toolchain.lock.json")"
ELAN_TOOLCHAIN="$(cat "$profile/proofs/lean-toolchain")"
export PATH="$root/.work/selected-tools/cargo-proofs/bin:$PATH"
cd "$root/.work/selected-proofs"
exec cargo proofs run --manifest-path "$root/Cargo.toml" \
    --proofs-config aeneas/profiles/default/proofs.toml -- lake build
