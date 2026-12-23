#!/usr/bin/env bash
# Source only from the version-local verification entry point.
DIFF_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export DIFF_ROOT
export DIFF_REAL_RUSTUP="$(command -v rustup)"
export DIFF_NEUTRAL_CWD="$(mktemp -d "${TMPDIR:-/tmp}/diff-cargo.XXXXXXXX")"
trap 'rmdir "$DIFF_NEUTRAL_CWD"' EXIT
export PATH="$DIFF_ROOT/scripts/isolated-cargo:$PATH"
export CHARON_MIRI_SYSROOTS="$(rustc +nightly-2026-09-17 --print sysroot)"
