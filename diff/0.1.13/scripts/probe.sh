#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/environment.sh
export PATH="$PWD/.work/selected-tools/aeneas/bin:$PWD/.work/selected-tools/aeneas/charon/bin:$PATH"
d=$(mktemp -d /private/tmp/diff-release.XXXXXXXX)
echo "$d"
cp -R .work/source/. "$d/"
cd "$d"
export CARGO_NET_OFFLINE=true
for path in slice lines chars do_diff Vec2::new Vec2::get Vec2::set; do
  name=${path//::/_}
  mkdir "$name"
  echo "$name"
  charon cargo --preset=aeneas --start-from "crate::$path" --remove-unused-clauses --dest-file "$d/$name/Raw.llbc" -- --lib --locked >"$name/charon.log" 2>&1 || { tail -4 "$name/charon.log"; continue; }
  aeneas -backend lean -dest "$name" "$name/Raw.llbc" >"$name/extract.log" 2>&1 || echo 'incomplete'
  tr '\r' '\n' < "$name/extract.log" |grep -E 'Error|unsupported|not supported'|cut -c1-180|head -2 || true
  grep -E '^axiom' "$name/Raw.lean" |head -4 || true
done
