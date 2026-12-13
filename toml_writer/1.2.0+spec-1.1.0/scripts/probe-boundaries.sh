#!/usr/bin/env bash
cd "$(dirname "$0")/.."
set -eu
source scripts/environment.sh
export PATH="$PWD/.work/selected-tools/aeneas/bin:$PWD/.work/selected-tools/aeneas/charon/bin:$PATH"
d=$(mktemp -d /private/tmp/tw-release-probe.XXXXXXXX)
echo "$d" >.work/probe-dir
echo "$d"
cp -R .work/source/{src,README.md} verification/adaptation/Cargo.* "$d"
cd "$d"
cat >>src/lib.rs <<'RS'
pub fn emit_f64<W: TomlWrite>(x: f64, w: &mut W) -> core::fmt::Result { x.write_toml_value(w) }
pub fn emit_slice<W: TomlWrite>(x: &[i32], w: &mut W) -> core::fmt::Result { x.write_toml_value(w) }
RS
for path in 'crate::value::write_toml_inline_table' 'crate::emit_f64' 'crate::emit_slice' 'crate::string::write_toml_value' 'crate::string::TomlKeyBuilder::new' 'crate::integer::write_toml_value' 'crate::write::TomlWrite::key'; do
 name=$(echo "$path"|sed 's/::/_/g')
 echo "$path"
 mkdir "$name"
 charon cargo --preset=aeneas --start-from "$path" --remove-unused-clauses --dest-file "$d/$name/Raw.llbc" -- --lib --locked >"$name/charon.log" 2>&1 || { tail -4 "$name/charon.log"; continue; }
 aeneas -backend lean -dest "$name" "$name/Raw.llbc" >"$name/extract.log" 2>&1 || echo 'Aeneas failed'
 grep -Ei 'error|recursive trait|unsupported' "$name/extract.log"|head -4
 grep '^axiom' "$name/Raw.lean" |head -3
done
