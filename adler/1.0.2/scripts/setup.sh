#!/usr/bin/env bash
set -euo pipefail
CRATE_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
python3.11 "$CRATE_ROOT/../../scripts/aeneas-manage.py" setup "$CRATE_ROOT" "$@"

python3.11 "$CRATE_ROOT/scripts/check-adaptation.py" --prepare

python3.11 "$CRATE_ROOT/scripts/check-extensions.py" --prepare
