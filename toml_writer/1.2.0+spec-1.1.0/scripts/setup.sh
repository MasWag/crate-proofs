#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/environment.sh"
python3.11 "$TOML_WRITER_ROOT/../../scripts/aeneas-manage.py" setup "$TOML_WRITER_ROOT" "$@"
for option in "$@"; do
    if [[ "$option" == --sources-only ]]; then
        exit 0
    fi
done
python3.11 "$TOML_WRITER_ROOT/scripts/derive.py"
