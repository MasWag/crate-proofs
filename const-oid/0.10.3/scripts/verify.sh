#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/environment.sh"
offline_args=()
for option in "$@"; do
    if [[ "$option" == --offline ]]; then
        offline_args+=(--offline)
    fi
done
python3.11 "$CONST_OID_ROOT/../../scripts/aeneas-manage.py" setup "$CONST_OID_ROOT" --sources-only "${offline_args[@]}"
python3.11 "$CONST_OID_ROOT/scripts/derive.py"
python3.11 "$CONST_OID_ROOT/../../scripts/aeneas-manage.py" verify "$CONST_OID_ROOT" "$@"
