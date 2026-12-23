#!/bin/bash
# Record against a clean, pushed commit. This command never publishes the report.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="/opt/homebrew/opt/rustup/bin:$PATH" RUSTUP_AUTO_INSTALL=0
source scripts/env.sh
python3.11 publication/check.py --release
export PATH="$PWD/../.work/selected-tools/cargo-proofs/bin:$PATH"
python3.11 - <<'PY'
import hashlib
from pathlib import Path
import shutil

binary = Path(shutil.which("cargo-proofs") or "")
expected = "5a47af842d9b24314b2c98c696670c7ceb179a55c522c4eb55612b03a49c2001"
if not binary.is_file() or hashlib.sha256(binary.read_bytes()).hexdigest() != expected:
    raise SystemExit("Expected the version-local cargo-proofs executable. Check the version's setup.")
PY
cd publication/crate
command=(cargo proofs run -- cargo creusot --no-cache --why3session --span-mode absolute -j 4)
case "${1:-}" in
    --print) printf '%q ' "${command[@]}"; printf '\n' ;;
    '') exec "${command[@]}" ;;
    *) echo 'Usage: bash publication/record.sh [--print]' >&2; exit 2 ;;
esac
