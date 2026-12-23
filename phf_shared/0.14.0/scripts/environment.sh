#!/usr/bin/env bash
# Source only from the version-local verification entry point.
VERIFY_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export VERIFY_ROOT
export VERIFY_REAL_RUSTUP="$(command -v rustup)"
export VERIFY_NEUTRAL_CWD="$(mktemp -d "${TMPDIR:-/tmp}/phf_shared-cargo.XXXXXXXX")"
trap 'rmdir "$VERIFY_NEUTRAL_CWD"' EXIT
export PATH="$VERIFY_ROOT/scripts/isolated-cargo:$PATH"
export CHARON_MIRI_SYSROOTS="$(rustc +nightly-2026-09-17 --print sysroot)"
