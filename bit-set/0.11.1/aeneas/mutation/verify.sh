#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
D="$PWD/aeneas/mutation"
P="$PWD/aeneas/profiles/default/proofs"
B="$PWD/.work/build/default/aarch64-apple-darwin/proofs"
A="$PWD/.work/selected-tools/aeneas"
export PATH="$A/bin:$A/charon/bin:/opt/homebrew/opt/rustup/bin:/opt/homebrew/bin:$PATH"
export RUSTUP_TOOLCHAIN=1.94.1 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0
rustc -vV | grep -Fx 'host: aarch64-apple-darwin'
core="$(rustup run nightly-2026-09-17 rustc --print sysroot)/lib/rustlib/src/rust/library"
T=$(mktemp -d "$PWD/.work/runs/mutation-XXXXXXXX")
echo "$T"
export CARGO_TARGET_DIR="$T/target"
snapshot() {
  shasum -a 256 -c "$D/inputs.sha256"
  (cd "$core" && shasum -a 256 -c "$D/core.sha256")
  (cd "$D" && shasum -a 256 ../operations/{Grow,Trace,Pad,Loop,Operations}.lean ../shrink/{Scan,Trim}.lean *.lean *.sha256 extract_mutation.py verify.sh)
}
snapshot > "$T/before.txt"
mkdir "$T/Fresh"
python3 -B "$D/extract_mutation.py" "$T" > "$T/extract.log" 2>&1 || { tail -40 "$T/extract.log"; exit 1; }
cp "$D"/{TypesExternal,FunsExternal}.lean "$T/Fresh/"
cp "$P"/{Model,Satisfiable}.lean "$D"/Audit.lean "$D"/../operations/{Grow,Trace,Pad,Loop,Operations}.lean "$D"/../shrink/{Scan,Trim}.lean "$T/"
echo 'import Fresh.Funs' > "$T/BitSet.lean"
# Leave all managed build outputs alone and use only their dependencies.
deps=$(cd "$B" && lake env printenv LEAN_PATH)
export LEAN_PATH="$T:${deps//$B\/.lake\/build\/lib\/lean:/}"
(
  cd "$T"
  shasum -a 256 -c "$D/generated.sha256"
  for mod in Fresh/TypesExternal Fresh/Types Fresh/FunsExternal Fresh/Funs BitSet Model Satisfiable Scan Trim Grow Trace Pad Loop Operations; do
    echo "Checking $mod"
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  done
  lean -DwarningAsError=true Audit.lean | tee audit.log
  for name in Shrink.{scan,shrink_to_fit} bit_set.set.BitSet.shrink_to_fit BitSetProofs.Mut.{grow_false_eq,matched,other_loop_spec,other_op_eq} \
    BitSetProofs.{union_with,intersect_with,difference_with,symmetric_difference_with} \
    bit_set.set.BitSet.{union_with,intersect_with,difference_with,symmetric_difference_with} \
    BitSetSat.lawfulU32_satisfiable; do
    grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
  done
)
python3 -B aeneas/counts/extract.py --check
snapshot > "$T/after.txt"
cmp "$T/before.txt" "$T/after.txt"
