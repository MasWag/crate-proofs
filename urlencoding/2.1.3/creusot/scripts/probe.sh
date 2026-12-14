#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
source scripts/env.sh
d=$(mktemp -d /private/tmp/urlencoding-original.XXXXXXXX)
echo "$d"
cp -R ../.work/source/{src,README.md} Cargo.* why3find.json "$d/"
cd "$d"
echo "extern crate creusot_std;" >>src/lib.rs
if [[ "${1:-}" == --no-comparisons ]]; then
    sed -i '' -e "s/Copy, Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd/Copy, Clone, Debug/" src/enc.rs
fi
cargo creusot --only coma -- --lib --locked >compile.log 2>&1
