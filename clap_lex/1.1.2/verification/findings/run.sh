#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/../.."
python3.11 - <<'PYTHON'
import json, sys
from pathlib import Path
sys.path.insert(0, '../../scripts')
from aeneas_management import source
lock = json.loads(Path('source.lock.json').read_text())
source.validate_lock(lock)
source.check(Path('.work/source'), lock)
PYTHON
dir=$(mktemp -d .work/findings.XXXXXXXX)
for opt in 0 3; do
    checks=on
    if [[ $opt == 3 ]]; then checks=off; fi
    flags=(--edition=2024 -C opt-level=$opt -C overflow-checks=$checks -C debug-assertions=$checks -C panic=unwind)
    rustc +1.94.1 "${flags[@]}" --crate-name clap_lex --crate-type rlib .work/source/src/lib.rs -o "$dir/libclap_lex.rlib"
    rustc +1.94.1 "${flags[@]}" verification/findings/reproduce.rs --extern clap_lex="$dir/libclap_lex.rlib" -o "$dir/reproduce"
    "$dir/reproduce"
done
