#!/usr/bin/env bash
# Sourced by setup and verification wrappers.
UTF8_ITER_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export UTF8_ITER_ROOT
export UTF8_ITER_REAL_CARGO="$(command -v cargo)"
export UTF8_ITER_REAL_RUSTUP="$(command -v rustup)"
export UTF8_ITER_NEUTRAL_CWD="$(mktemp -d /private/tmp/utf8_iter-cargo.XXXXXXXX)"
trap 'rmdir "$UTF8_ITER_NEUTRAL_CWD"' EXIT
export PATH="$UTF8_ITER_ROOT/scripts/isolated-cargo:$PATH"
if utf8_iter_sysroot="$(rustc +nightly-2026-09-17 --print sysroot 2>/dev/null)"; then
    export CHARON_MIRI_SYSROOTS="$utf8_iter_sysroot"
fi

fetch_utf8_iter() {
    (
        cd "$UTF8_ITER_NEUTRAL_CWD"
        export CARGO_HOME="$UTF8_ITER_ROOT/.work/cargo-home"
        "$UTF8_ITER_REAL_CARGO" +1.94.1 fetch --locked "$@" \
            --manifest-path "$UTF8_ITER_ROOT/Cargo.toml"
    )
}
