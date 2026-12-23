#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
source scripts/env.sh
d=$(mktemp -d /private/tmp/toml-writer-boundaries.XXXXXXXX)
echo "$d"
cp Cargo.* why3find.json "$d/"
mkdir "$d/src"
cp native/boundaries.rs "$d/src/lib.rs"
cd "$d"
cargo creusot --only coma -- --lib --locked >compile.log 2>&1
why3find prove --no-autodetect-provers --no-cache -s -j 2 --summary verif >proof.log 2>&1
