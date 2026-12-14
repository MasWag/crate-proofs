#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$PWD
source scripts/env.sh
job=$(mktemp -d /private/tmp/clap-lex-original.XXXXXXXX)
echo "$job"
cp -R ../.work/source/src ../.work/source/README.md Cargo.toml Cargo.lock "$job"
cd "$job"
printf '\nextern crate creusot_std;\n' >>src/lib.rs
{ cat "$root/../.work/source/src/lib.rs"; printf '\nextern crate creusot_std;\n'; } | cmp - src/lib.rs
cmp "$root/../.work/source/src/ext.rs" src/ext.rs
cargo metadata --offline --locked --format-version 1 > metadata.json
python3.11 -c 'import json; p,=[p for p in json.load(open("metadata.json"))["packages"] if p["name"]=="creusot-std"];print(p["version"],p["source"]);assert p["version"]=="0.14.0" and p["source"].startswith("registry+")'
if cargo creusot --only coma -- --lib --locked --offline >release.log 2>&1; then
    echo 'Translation succeeded. No proof was attempted by this probe.'
else
    grep -E '^error|panicked at|^ *-->' release.log | head -28 || true
    exit 1
fi
