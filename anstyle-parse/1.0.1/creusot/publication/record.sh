#!/bin/bash
# Record the selected Creusot modules on a clean, pushed commit. Never publishes.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
python3.11 scripts/derive-publication.py --check
export PATH="$PWD/../.work/selected-tools/cargo-proofs/bin:$PATH"
python3.11 - <<'PY'
import hashlib
import json
from pathlib import Path
import shutil
binary = Path(shutil.which('cargo-proofs') or '')
if not binary.is_file() or hashlib.sha256(binary.read_bytes()).hexdigest() != '5a47af842d9b24314b2c98c696670c7ceb179a55c522c4eb55612b03a49c2001':
    raise SystemExit('Missing or unexpected cargo-proofs executable. Check the version-local tool setup.')
PY
modules=$(python3.11 - <<'PY'
import json
from pathlib import Path
target = json.loads(Path('targets.json').read_text())
if set(target['targets']) & set(target['excluded']) or not target['targets']:
    raise SystemExit('Invalid selected Creusot modules')
for name in target['targets']:
    print(f'verif/anstyle_parse_rlib/{name}.coma')
PY
)
paths=()
while IFS= read -r path; do
    paths+=("$path")
done <<< "$modules"
cd publication/crate
command=(cargo proofs run -- cargo creusot --no-cache --why3session --span-mode absolute -j 4 "${paths[@]}")
case "${1:-}" in
    --print) printf '%q ' "${command[@]}"; printf '\n' ;;
    '') exec "${command[@]}" ;;
    *) echo 'Usage: bash publication/record.sh [--print]' >&2; exit 2 ;;
esac
