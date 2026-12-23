#!/bin/bash
# Record a clean, pushed commit locally. Never uploads the report.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
export PATH="/opt/homebrew/opt/rustup/bin:${PROOFS_BIN_DIR:-$HOME/.cargo/bin}:$PATH" RUSTUP_AUTO_INSTALL=0
python3.11 publication/check.py --release
modules=$(python3.11 - <<'PY'
import json
from pathlib import Path
for name in json.loads(Path("targets.json").read_text())["claimed"]:
    print(f"verif/mime_rlib/{name}.coma")
PY
)
paths=()
while IFS= read -r path; do
    paths+=("$path")
done <<< "$modules"
cd publication/crate
command=(cargo proofs run -- cargo creusot --no-cache --why3session --span-mode absolute -j 4 "${paths[@]}")
case "${1:-}" in
    --print) printf '%q ' "${command[@]}"; printf '\n' ;;
    '')
        if [[ "$(cargo proofs --version)" != "cargo proofs 0.5.0" ]]; then
            echo 'Set PROOFS_BIN_DIR to the directory containing cargo-proofs 0.5.0.' >&2
            exit 1
        fi
        exec "${command[@]}" ;;
    *) echo 'Usage: bash publication/record.sh [--print]' >&2; exit 2 ;;
esac
