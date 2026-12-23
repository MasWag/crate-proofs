#!/usr/bin/env bash
# Source only from the version-local verification entry point.
CONST_OID_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export CONST_OID_ROOT
export CONST_OID_REAL_RUSTUP="$(command -v rustup)"
export CONST_OID_NEUTRAL_CWD="$(mktemp -d "${TMPDIR:-/tmp}/const-oid-cargo.XXXXXXXX")"
trap 'rmdir "$CONST_OID_NEUTRAL_CWD"' EXIT
export PATH="$CONST_OID_ROOT/scripts/isolated-cargo:$PATH"
export CHARON_MIRI_SYSROOTS="$(rustc +nightly-2026-09-17 --print sysroot)"
