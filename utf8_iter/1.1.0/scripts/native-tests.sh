#!/usr/bin/env bash
set -euo pipefail
cd "$UTF8_ITER_NEUTRAL_CWD"
export CARGO_HOME="$UTF8_ITER_ROOT/.work/cargo-home"
exec "$UTF8_ITER_REAL_CARGO" "+$AENEAS_NATIVE_TOOLCHAIN" test --locked \
    --manifest-path "$UTF8_ITER_ROOT/Cargo.toml"
