#!/usr/bin/env bash
# Source only from the version-local verification entry point.
FASTRAND_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export FASTRAND_ROOT
export FASTRAND_REAL_RUSTUP="$(command -v rustup)"
export FASTRAND_NEUTRAL_CWD="$(mktemp -d "${TMPDIR:-/tmp}/fastrand-cargo.XXXXXXXX")"
trap 'rmdir "$FASTRAND_NEUTRAL_CWD"' EXIT
export PATH="$FASTRAND_ROOT/scripts/isolated-cargo:$PATH"
export CHARON_MIRI_SYSROOTS="$(rustc +nightly-2026-09-17 --print sysroot)"
