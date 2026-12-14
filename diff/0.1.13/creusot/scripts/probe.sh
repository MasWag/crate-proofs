#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
source scripts/env.sh
d=$(mktemp -d /private/tmp/diff-original.XXXXXXXX)
echo "$d"
cp -R ../.work/source/{src,README.md} Cargo.* why3find.json "$d/"
cd "$d"
echo "extern crate creusot_std;" >>src/lib.rs
if [[ -n "${1:-}" ]]; then
    sed -i '' -e "s/Clone, Debug, PartialEq/Clone, Debug/" src/lib.rs
fi
case "${1:-}" in
    --without-lines) sed -i '' '17,41d' src/lib.rs ;;
    --slice-only) sed -i '' '17,50d' src/lib.rs ;;
esac
cargo creusot --only coma -- --lib --locked >compile.log 2>&1
