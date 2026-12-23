#!/usr/bin/env bash
# Source only from the version-local verification entry point.
URLENCODING_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export URLENCODING_ROOT
export URLENCODING_REAL_RUSTUP="$(command -v rustup)"
export URLENCODING_NEUTRAL_CWD="$(mktemp -d "${TMPDIR:-/tmp}/urlencoding-cargo.XXXXXXXX")"
trap 'rmdir "$URLENCODING_NEUTRAL_CWD"' EXIT
export PATH="$URLENCODING_ROOT/scripts/isolated-cargo:$PATH"
export CHARON_MIRI_SYSROOTS="$(rustc +nightly-2026-09-17 --print sysroot)"
