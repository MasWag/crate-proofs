#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/environment.sh
export PATH="$PWD/.work/selected-tools/aeneas/bin:$PWD/.work/selected-tools/aeneas/charon/bin:$PATH"
d=$(mktemp -d /private/tmp/urlencoding-release.XXXXXXXX)
echo "$d"
cp -R verification/adaptation/src verification/adaptation/{Cargo.toml,Cargo.lock} "$d/"
cd "$d"
for path in enc::Encoded::new enc::Encoded::str dec::decode_binary enc::encode_binary dec::decode enc::encode; do
  name=${path//::/_}
  mkdir "$name"
  echo "$name"
  charon cargo --preset=aeneas --start-from "crate::$path" --remove-unused-clauses --dest-file "$d/$name/Raw.llbc" -- --lib --locked >"$name/charon.log" 2>&1 || { tail -4 "$name/charon.log"; continue; }
  aeneas -backend lean -dest "$name" "$name/Raw.llbc" >"$name/extract.log" 2>&1 || echo 'incomplete'
  tr '\r' '\n' < "$name/extract.log" |grep -E 'Error|unsupported|not supported'|cut -c1-180|head -2 || true
  grep -E '^axiom' "$name/Raw.lean" |head -4 || true
done
