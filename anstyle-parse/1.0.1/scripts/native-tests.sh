#!/usr/bin/env bash
# Native observations for anstyle-parse 1.0.1 (not formal proof).
# 1. The release's own unit tests, run in the upstream path layout so that the
#    `state::codegen::table` snapshot test sees `crates/anstyle-parse/...` in
#    `file!()` (its generated header line) and finds `src/state/table.rs`.
# 2. The finding reproducers in verification/native (default features and
#    --no-default-features).
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LAYOUT="$ROOT/.work/upstream-layout"
rm -rf "$LAYOUT"
mkdir -p "$LAYOUT/crates"
cp -R "$ROOT/.work/source" "$LAYOUT/crates/anstyle-parse"
printf '[workspace]\nresolver = "2"\nmembers = ["crates/anstyle-parse"]\n' > "$LAYOUT/Cargo.toml"
cp "$ROOT/Cargo.lock" "$LAYOUT/Cargo.lock"
python3 - "$ROOT" "$LAYOUT/crates/anstyle-parse" <<'PY'
import json, sys
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]).parents[1] / 'scripts'))
from aeneas_management import source
source.check(Path(sys.argv[2]), json.loads((Path(sys.argv[1]) / 'source.lock.json').read_text()))
PY
export CARGO_RUSTC_CURRENT_DIR="$LAYOUT"
for features in "" "--all-features" "--no-default-features"; do
  (cd "$LAYOUT" && cargo test --locked $features)
done
unset CARGO_RUSTC_CURRENT_DIR
for features in "" "--no-default-features"; do
  cargo test --locked $features --manifest-path "$ROOT/verification/native/Cargo.toml"
done
