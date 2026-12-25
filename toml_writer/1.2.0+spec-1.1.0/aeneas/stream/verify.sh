#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/environment.sh
export CARGO_NET_OFFLINE=true
export PATH="$PWD/.work/selected-tools/aeneas/bin:$PWD/.work/selected-tools/aeneas/charon/bin:$PATH"
python3.11 -B scripts/derive.py --check
python3.11 -B aeneas/stream/verify.py
