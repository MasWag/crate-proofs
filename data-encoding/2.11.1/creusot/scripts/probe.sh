#!/usr/bin/env bash
# Front-end probe of the unchanged release with creusot_std loaded. Expected to fail;
# see compile.log in the printed directory. Usage: probe.sh [--no-default-features]
set -eu
cd "$(dirname "$0")/.."
source scripts/env.sh
d=$(mktemp -d /private/tmp/data-encoding-creusot-probe.XXXXXXXX)
echo "$d"
mkdir "$d/src"
cp ../.work/source/src/lib.rs "$d/src/lib.rs"
cp Cargo.toml Cargo.lock why3find.json "$d/"
cd "$d"
printf '\nextern crate creusot_std;\n' >>src/lib.rs
cargo creusot --only coma -- --lib --locked "$@" >compile.log 2>&1 && echo compiled || echo failed
