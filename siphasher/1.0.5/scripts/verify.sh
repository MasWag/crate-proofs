#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/environment.sh"
python3.11 "$VERIFY_ROOT/../../scripts/aeneas-manage.py" verify "$VERIFY_ROOT" "$@"
