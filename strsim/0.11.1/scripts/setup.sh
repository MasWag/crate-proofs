#!/usr/bin/env bash
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

export STRSIM_REAL_CARGO="$(command -v cargo)"
export STRSIM_EXTRACTION_RUST="$(python3.11 -c \
    'import json, sys; print(json.load(open(sys.argv[1]))["extraction_rust"])' \
    "$root/aeneas/profiles/default/toolchain.lock.json")"
export STRSIM_TOOL_BUILD_CWD="$(mktemp -d "${TMPDIR:-/tmp}/strsim-tools.XXXXXXXX")"
trap 'rmdir "$STRSIM_TOOL_BUILD_CWD"' EXIT
export PATH="$root/scripts/isolated-tool-build:$PATH"

python3.11 "$root/../../scripts/aeneas-manage.py" setup "$root" "$@"
