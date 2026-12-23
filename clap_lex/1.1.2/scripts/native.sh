#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
cd "$CLAP_LEX_NEUTRAL_CWD"
rustc +1.94.1 -vV
cargo +1.94.1 test --manifest-path "$root/Cargo.toml" --locked
