#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/environment.sh"
python3.11 "$FASTRAND_ROOT/../../scripts/aeneas-manage.py" setup "$FASTRAND_ROOT" "$@"
