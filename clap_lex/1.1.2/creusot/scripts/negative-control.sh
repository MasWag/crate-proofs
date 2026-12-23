#!/bin/bash
# Run separately after a successful proof of the unmodified postcondition.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
work=$(mktemp -d /private/tmp/clap-negative.XXXXXXXX)
echo "$work"
cp -R src Cargo.toml Cargo.lock why3find.json "$work"
cp ../.work/source/README.md "$work"
cd "$work"
python3.11 - <<'PY'
from pathlib import Path
p=Path('src/lib.rs')
s=p.read_text()
needle='cursor.cursor = cursor.cursor.saturating_add(1);'
assert s.count(needle)==1
p.write_text(s.replace(needle, needle.replace('add(1)', 'add(2)')))
PY
cargo creusot --only coma -- --lib --locked --offline > compile.log 2>&1
f=verif/clap_lex_rlib/impl_RawArgs/next_os
grep -q 'next_os ensures' "$f.coma"
if why3find prove --no-autodetect-provers --no-cache -s -j 2 --summary "$f.coma" >negative.log 2>&1; then
    echo "Mutation unexpectedly proved"
    exit 1
fi
tail -12 negative.log
python3.11 - "$f" <<'PY'
from pathlib import Path
import sys,xml.etree.ElementTree as ET
goals=ET.parse(Path(sys.argv[1])/'why3session.xml').findall("./file/theory[@name='Coma']/goal")
unproved=[g.get('name') for g in goals if g.get('proved')!='true']
assert unproved, 'expected a nonempty session with an open obligation'
print('Open roots for the mutation', unproved)
PY
