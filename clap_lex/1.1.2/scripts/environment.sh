#!/usr/bin/env bash
# Source only from the version-local verification entry point.
CLAP_LEX_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export CLAP_LEX_ROOT
export CLAP_LEX_REAL_RUSTUP="$(command -v rustup)"
export CLAP_LEX_NEUTRAL_CWD="$(mktemp -d "${TMPDIR:-/tmp}/clap-lex-cargo.XXXXXXXX")"
trap 'rmdir "$CLAP_LEX_NEUTRAL_CWD"' EXIT
export PATH="$CLAP_LEX_ROOT/scripts/isolated-cargo:$PATH"
export CHARON_MIRI_SYSROOTS="$(rustc +nightly-2026-09-17 --print sysroot)"
