#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
R=$PWD
D=$R/aeneas/wordops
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
(cd "$library" && shasum -a 256 -c "$D/library.sha256")
mkdir -p .work/runs
T=$(mktemp -d "$R/.work/runs/wordops.XXXXXXXX")
echo "$T"
snapshot() {
  (cd "$D" && shasum -a 256 *.lean verify.sh extract.py *.sha256)
  (cd "$C" && shasum -a 256 inputs.sha256)
  (cd "$P" && shasum -a 256 Specs.lean Proofs/*.lean)
}
snapshot > "$T/before.sha256"
export CARGO_TARGET_DIR="$T/target"
mkdir "$T/Fresh" "$T/Proofs"
python3 "$D/extract.py" "$T" > "$T/extract.log" 2>&1 || { tail -40 "$T/extract.log"; exit 1; }
cp "$D/FunsExternal.lean" "$T/Fresh/"
cp "$P/Specs.lean" "$D"/*.lean "$T/"
cp "$P"/Proofs/*.lean "$T/Proofs/"
echo 'import Fresh.Funs' > "$T/BitVecRs.lean"
deps=$(cd "$B" && lake env printenv LEAN_PATH)
export LEAN_PATH="$T:${deps//$B\/.lake\/build\/lib\/lean:/}"
cd "$T"
shasum -a 256 -c "$D/generated.sha256"
for mod in Fresh/Types Fresh/FunsExternal Fresh/Funs BitVecRs Specs Proofs/{Basic,Model,Get,Set,Fix,Simple} Logic Loops Bodies Words Audit; do
  echo "Checking $mod"
  case "$mod" in
    Proofs/*) opts=(-DwarningAsError=false) ;;
    *) opts=(-DwarningAsError=true) ;;
  esac
  lean "${opts[@]}" -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
done
cat Audit.log
for name in BitVec.{clear,fill,set_all,negate} Proofs.{clear_spec,fill_spec,set_all_spec,negate_spec,writeback}; do
  grep -Fxq "'bit_vec.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Audit.log
done
snapshot > after.sha256
cmp before.sha256 after.sha256
