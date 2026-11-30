#!/usr/bin/env bash
set -euo pipefail

profile="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
workspace="$1"
ucd="$2"
cd "$workspace"
UNICODE_IDENT_RELEASE_SOURCE="$profile/../.work/source" \
    cargo +1.94.1 run --locked --offline --release --example native_xid -- "$ucd"
