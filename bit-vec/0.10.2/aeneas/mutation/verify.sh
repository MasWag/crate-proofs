#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
R=$PWD
D=$R/aeneas/mutation
C=$R/aeneas/counts
P=$R/aeneas/profiles/default/proofs
B=$R/.work/build/default/aarch64-apple-darwin/proofs
A=$R/.work/selected-tools/aeneas
export PATH="$A/bin:$A/charon/bin:/opt/homebrew/opt/rustup/bin:$PATH"
export RUSTUP_TOOLCHAIN=1.91.1 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0
rustc -vV | grep -Fx 'host: aarch64-apple-darwin'
shasum -a 256 -c "$C/inputs.sha256"
library="$(rustup run nightly-2026-09-17 rustc --print sysroot)/lib/rustlib/src/rust/library"
(cd "$library" && shasum -a 256 -c "$R/aeneas/insert/library.sha256")
mkdir -p .work/runs
T=$(mktemp -d "$R/.work/runs/mutation.XXXXXXXX")
echo "$T"
snapshot() {
  (cd "$D" && shasum -a 256 *.lean ../shorten/Shorten.lean ../insert/Insert.lean ../edits/{Table,Bytes}.lean ../wordops/{Logic,Loops,Bodies,Words}.lean verify.sh extract.py generated.sha256)
  (cd "$C" && shasum -a 256 inputs.sha256 ../insert/library.sha256)
  (cd "$P" && shasum -a 256 Specs.lean Proofs/*.lean)
}
snapshot > "$T/before.sha256"
export CARGO_TARGET_DIR="$T/target"
mkdir "$T/Fresh" "$T/Proofs"
python3 "$D/extract.py" "$T" > "$T/extract.log" 2>&1 || { tail -40 "$T/extract.log"; exit 1; }
cp "$D"/{TypesExternal,FunsExternal}.lean "$T/Fresh/"
cp "$P/Specs.lean" "$D"/{Check,Grow,Split,Partition,Join,Audit}.lean "$T/"
cp aeneas/shorten/Shorten.lean aeneas/insert/Insert.lean aeneas/edits/{Table,Bytes}.lean aeneas/wordops/{Logic,Loops,Bodies,Words}.lean "$T/"
cp "$P"/Proofs/*.lean "$T/Proofs/"
echo 'import Fresh.Funs' > "$T/BitVecRs.lean"
deps=$(cd "$B" && lake env printenv LEAN_PATH)
export LEAN_PATH="$T:${deps//$B\/.lake\/build\/lib\/lean:/}"
cd "$T"
shasum -a 256 -c "$D/generated.sha256"
# Specialize only the binder of the authored lemma matching this library call.
python3 - <<'PY'
from pathlib import Path
p = Path("Proofs/Basic.lean")
old = "bind_new_debug {T : Type _} {β : Type _} (D : core.fmt.Debug T) (x : T)"
new = "bind_new_debug {β : Type _} (D : Unit) (x : Usize)"
s = p.read_text()
if s.count(old) != 1:
    raise SystemExit("unexpected bind_new_debug")
p.write_text(s.replace(old, new))
PY
for mod in Fresh/TypesExternal Fresh/Types Fresh/FunsExternal Fresh/Funs BitVecRs Check Specs Proofs/{Basic,Model,Get,Set,Fix,Simple,Push} Shorten Grow Split Partition Logic Loops Bodies Words Table Bytes Insert Join Audit; do
  echo "Checking $mod"
  case "$mod" in
    Proofs/*) opts=(-DwarningAsError=false) ;;
    *) opts=(-DwarningAsError=true) ;;
  esac
  lean "${opts[@]}" -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
done
cat Check.log Audit.log
for name in BitVec.{pop,truncate,grow,split_off,fill,set_all,negate,clear,to_bytes,insert,append} \
    Proofs.{truncate_spec,pop_spec,api_grow_release,Partition.api_split_off_release,clear_spec,fill_spec,set_all_spec,negate_spec,to_bytes_eq,insert_spec,Join.api_append_release}; do
  grep -Fxq "'bit_vec.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Check.log Audit.log
done
snapshot > after.sha256
cmp before.sha256 after.sha256
