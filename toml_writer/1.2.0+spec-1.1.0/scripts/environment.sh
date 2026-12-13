#!/usr/bin/env bash
# Source only from the version-local verification entry point.
TOML_WRITER_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export TOML_WRITER_ROOT
export TOML_WRITER_REAL_RUSTUP="$(command -v rustup)"
export TOML_WRITER_NEUTRAL_CWD="$(mktemp -d "${TMPDIR:-/tmp}/toml_writer-cargo.XXXXXXXX")"
trap 'rmdir "$TOML_WRITER_NEUTRAL_CWD"' EXIT
export PATH="$TOML_WRITER_ROOT/scripts/isolated-cargo:$PATH"
export CHARON_MIRI_SYSROOTS="$(rustc +nightly-2026-09-17 --print sysroot)"
