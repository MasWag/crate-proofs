#!/usr/bin/env bash
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export CARGO_HOME="${CARGO_HOME:-$root/.work/cargo-home}"
export CHARON_MIRI_SYSROOTS
CHARON_MIRI_SYSROOTS="$(rustc +nightly-2026-09-17 --print sysroot)"
exec python3.11 "$root/../../scripts/aeneas-manage.py" verify "$root" "$@"
