#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/environment.sh
export PATH="$PWD/.work/selected-tools/aeneas/bin:$PWD/.work/selected-tools/aeneas/charon/bin:$PATH"
d=$(mktemp -d /private/tmp/urlencoding-release.XXXXXXXX)
echo "$d"
cp -R .work/source/src verification/adaptation/{Cargo.toml,Cargo.lock} "$d/"
cd "$d"
for path in enc::encode_binary dec::decode_binary enc::encode dec::decode enc::Encoded::write enc::Encoded::append_to enc::Encoded::to_str enc::Encoded::to_string; do
  name=${path//::/_}
  mkdir "$name"
  echo "$name"
  charon cargo --preset=aeneas --start-from "crate::$path" --remove-unused-clauses --dest-file "$d/$name/Raw.llbc" -- --lib --locked >"$name/charon.log" 2>&1 || { tail -4 "$name/charon.log"; continue; }
  aeneas -backend lean -dest "$name" "$name/Raw.llbc" >"$name/extract.log" 2>&1 || echo 'incomplete'
  tr '\r' '\n' < "$name/extract.log" |grep -E 'Error|unsupported|not supported'|cut -c1-180|head -2 || true
  grep -E '^axiom' "$name/Raw.lean" |head -4 || true
done
