#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
source scripts/env.sh
d=$(mktemp -d /private/tmp/toml-writer-original.XXXXXXXX)
echo "$d"
cp -R ../.work/source/{src,README.md} Cargo.* why3find.json "$d/"
cd "$d"
echo "extern crate creusot_std;" >>src/lib.rs
printf '\n[features]\ndefault = ["std","alloc"]\nstd = ["alloc"]\nalloc = []\n' >> Cargo.toml
cargo creusot --only coma -- --lib --locked >compile.log 2>&1
cargo creusot --only prove --no-cache --why3session --why3find-arg=--time --why3find-arg=1 -- --lib --locked >proof.log 2>&1
