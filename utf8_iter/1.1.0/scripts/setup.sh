#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/environment.sh"
python3.11 "$UTF8_ITER_ROOT/../../scripts/aeneas-manage.py" setup "$UTF8_ITER_ROOT" "$@"
offline_args=()
for option in "$@"; do
    if [[ "$option" == --sources-only ]]; then
        exit 0
    fi
    if [[ "$option" == --offline ]]; then
        offline_args+=(--offline)
    fi
done
fetch_utf8_iter "${offline_args[@]}"
python3.11 "$UTF8_ITER_ROOT/scripts/derive.py"
