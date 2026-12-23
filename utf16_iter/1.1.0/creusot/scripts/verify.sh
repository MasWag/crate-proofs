#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
python3.11 -B scripts/verify.py views
python3.11 -B scripts/verify.py reporting
