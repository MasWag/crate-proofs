#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/environment.sh"
python3.11 "$CLAP_LEX_ROOT/../../scripts/aeneas-manage.py" verify "$CLAP_LEX_ROOT" "$@"
