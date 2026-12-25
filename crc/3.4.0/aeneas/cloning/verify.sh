#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/env.sh
export CARGO_NET_OFFLINE=true
export LEAN_NUM_THREADS=4
exec python3.12 -B aeneas/cloning/replay.py
