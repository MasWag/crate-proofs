#!/bin/bash
# Local recording only, using a clean, pushed commit.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
if [[ -n "${PROOFS_BIN_DIR:-}" ]]; then
    export PATH="$PROOFS_BIN_DIR:$PATH"
fi
command=(cargo proofs run -- cargo creusot --no-cache --why3session --span-mode absolute -j 4)
case "${1:-}" in
    --print) printf '%q ' "${command[@]}"; printf '\n' ;;
    '')
        if [[ "$(cargo proofs --version)" != "cargo proofs 0.5.0" ]]; then
            echo 'Set PROOFS_BIN_DIR to the directory containing cargo-proofs 0.5.0.' >&2
            exit 1
        fi
        exec "${command[@]}" ;;
    *) echo 'Usage: bash scripts/record.sh [--print]' >&2; exit 2 ;;
esac
