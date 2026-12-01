#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")/.."
cargo build --lib --locked
rustc --edition=2018 verification/findings/controls.rs \
    --extern "adler32=${CARGO_TARGET_DIR}/debug/libadler32.rlib" \
    -o "${AENEAS_RUN_DIR}/native-controls"
"${AENEAS_RUN_DIR}/native-controls"
