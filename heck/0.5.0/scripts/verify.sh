#!/usr/bin/env bash
set -euo pipefail
CRATE_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# Use the installed rustc sysroot used for the pinned extraction trials.
lock="$CRATE_ROOT/aeneas/profiles/default/toolchain.lock.json"
extraction_rust="$(python3.11 -c 'import json, sys; print(json.load(open(sys.argv[1]))["extraction_rust"])' "$lock")"
export CHARON_MIRI_SYSROOTS
CHARON_MIRI_SYSROOTS="$(rustc "+$extraction_rust" --print sysroot)"
exec python3.11 "$CRATE_ROOT/../../scripts/aeneas-manage.py" verify "$CRATE_ROOT" "$@"
