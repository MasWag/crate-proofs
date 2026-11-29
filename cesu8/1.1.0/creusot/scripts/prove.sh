#!/usr/bin/env bash
# Local direct invocation for the installed launcher/Why3find option mismatch.
set -euo pipefail
creusot_data="${CESU8_CREUSOT_DATA:-$HOME/Library/Application Support/creusot.creusot}"
export PATH="$creusot_data/bin:$PATH"
export DUNE_DIR_LOCATIONS="why3find:lib:$creusot_data/share/why3find"
export WHY3CONFIG="$creusot_data/creusot_why3.conf"
exec "$creusot_data/bin/why3find" prove --no-autodetect --no-autoload \
    --no-cache -s -j 3 --summary "$@"
