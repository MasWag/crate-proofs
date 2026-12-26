#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
R=$PWD
D=$R/aeneas/edits
C=$R/aeneas/counts
P=$R/aeneas/profiles/default/proofs
B=$R/.work/build/default/aarch64-apple-darwin/proofs
A=$R/.work/selected-tools/aeneas
export PATH="$A/bin:$A/charon/bin:/opt/homebrew/opt/rustup/bin:$PATH"
export RUSTUP_TOOLCHAIN=1.91.1 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0
rustc -vV | grep -Fx 'host: aarch64-apple-darwin'
shasum -a 256 -c "$C/inputs.sha256"
mkdir -p .work/runs
T=$(mktemp -d "$R/.work/runs/edits.XXXXXXXX")
echo "$T"
snapshot() {
  (cd "$D" && shasum -a 256 *.lean *.inc verify.sh extract.py generated.sha256)
  (cd "$C" && shasum -a 256 inputs.sha256 ../access/UsizeDebug.lean.inc)
  (cd "$P" && shasum -a 256 Specs.lean Proofs/*.lean)
}
snapshot > "$T/before.sha256"
export CARGO_TARGET_DIR="$T/target"
mkdir "$T/Fresh" "$T/Proofs"
python3 "$D/extract.py" "$T" > "$T/extract.log" 2>&1 || { tail -40 "$T/extract.log"; exit 1; }
{ cat "$D/Reverse.lean.inc"; echo; cat "$R/aeneas/access/UsizeDebug.lean.inc"; } > "$T/Fresh/FunsExternal.lean"
cp "$P/Specs.lean" "$D"/*.lean "$T/"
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
for mod in Fresh/Types Fresh/FunsExternal Fresh/Funs BitVecRs Check Specs Proofs/{Basic,Model,Get,Set,Fix,Simple} Table Bytes Audit; do
  echo "Checking $mod"
  case "$mod" in
    Proofs/*) opts=(-DwarningAsError=false) ;;
    *) opts=(-DwarningAsError=true) ;;
  esac
  lean "${opts[@]}" -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
done
cat Check.log Audit.log
for name in BitVec.to_bytes Proofs.{table_spec,reverse_bits_eq,to_bytes_inner_spec,to_bytes_outer_spec,to_bytes_eq}; do
  grep -Fxq "'bit_vec.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Check.log Audit.log
done
snapshot > after.sha256
cmp before.sha256 after.sha256
