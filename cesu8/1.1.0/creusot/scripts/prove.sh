#!/usr/bin/env bash
# Run Why3find directly so that the audited target list controls proof selection.
set -euo pipefail
creusot_data="${CESU8_CREUSOT_DATA:-$HOME/Library/Application Support/creusot.creusot}"
export PATH="$creusot_data/bin:$PATH"
export DUNE_DIR_LOCATIONS="why3find:lib:$creusot_data/share/why3find"
export WHY3CONFIG="$creusot_data/creusot_why3.conf"
exec "$creusot_data/bin/why3find" prove --no-autodetect-provers \
    --no-cache -s -j 3 --summary "$@"
