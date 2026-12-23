#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export STRSIM_REAL_CARGO="$(command -v cargo)"
export STRSIM_EXTRACTION_RUST="nightly-2026-09-17"
export STRSIM_TOOL_BUILD_CWD="$(mktemp -d "${TMPDIR:-/tmp}/strsim-registered-tools.XXXXXXXX")"
trap 'rmdir "$STRSIM_TOOL_BUILD_CWD"' EXIT
export PATH="$root/scripts/isolated-tool-build:$PATH"
python3.11 "$root/../../../scripts/aeneas-manage.py" setup "$root" "$@"
