#!/usr/bin/env bash
set -euo pipefail
CRATE_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
EXTRACTION_RUST="$(python3.11 -c 'import json, sys; print(json.load(open(sys.argv[1]))["extraction_rust"])' "$CRATE_ROOT/aeneas/profiles/default/toolchain.lock.json")"
# Use the pinned rustc sysroot explicitly for the selected extraction call graphs.
export CHARON_MIRI_SYSROOTS="$(rustc "+$EXTRACTION_RUST" --print sysroot)"
exec python3.11 "$CRATE_ROOT/../../scripts/aeneas-manage.py" verify "$CRATE_ROOT" "$@"
