#!/usr/bin/env bash
# Run local publication checks from a full checkout with Python 3.11 or later.
set -euo pipefail
cd "$(dirname "$0")/.."
python="${PYTHON:-python3}"
"$python" scripts/check-publications.py "$@"
"$python" clock-dbm/0.1.0/scripts/verify.py --check-source
# Test fixtures create temporary commits without needing a signing agent.
GIT_CONFIG_COUNT=1 GIT_CONFIG_KEY_0=commit.gpgsign GIT_CONFIG_VALUE_0=false \
    "$python" -B -m unittest discover -s scripts/tests
