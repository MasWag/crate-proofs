#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
D="$PWD/aeneas/subset"
P="$PWD/aeneas/profiles/default/proofs"
B="$PWD/.work/build/default/aarch64-apple-darwin/proofs"
A="$PWD/.work/selected-tools/aeneas"
export PATH="$A/bin:$A/charon/bin:/opt/homebrew/opt/rustup/bin:/opt/homebrew/bin:$PATH"
export RUSTUP_TOOLCHAIN=1.94.1 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0
rustc -vV | grep -Fx 'host: aarch64-apple-darwin'
core="$(rustup run nightly-2026-09-17 rustc --print sysroot)/lib/rustlib/src/rust/library/core/src"
T=$(mktemp -d "$PWD/.work/runs/subset-XXXXXXXX")
echo "$T"
export CARGO_TARGET_DIR="$T/target"
snapshot() {
  shasum -a 256 -c "$D/inputs.sha256"
  (cd "$core" && shasum -a 256 -c "$D/core.sha256")
  (cd "$D" && shasum -a 256 *.lean *.sha256 extract_subset.py verify.sh)
}
snapshot > "$T/before.txt"
mkdir "$T/Fresh"
python3 -B "$D/extract_subset.py" "$T" > "$T/extract.log" 2>&1 || { tail -40 "$T/extract.log"; exit 1; }
cp "$D/FunsExternal.lean" "$T/Fresh/"
cp aeneas/counts/FunsExternal.lean "$T/Fresh/Base.lean"
cp "$P"/{Model,Satisfiable}.lean "$D"/{Contracts,Arithmetic,Trace,Subset,Audit}.lean "$T/"
echo 'import Fresh.Funs' > "$T/BitSet.lean"
# Leave all managed build outputs alone and use only their dependencies.
deps=$(cd "$B" && lake env printenv LEAN_PATH)
export LEAN_PATH="$T:${deps//$B\/.lake\/build\/lib\/lean:/}"
(
  cd "$T"
  shasum -a 256 -c "$D/generated.sha256"
  for mod in Fresh/Types Fresh/Base Fresh/FunsExternal Fresh/Funs BitSet Model Satisfiable Contracts Arithmetic Trace Subset; do
    echo "Checking $mod"
    lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  done
  lean -DwarningAsError=true Audit.lean | tee audit.log
  for name in SubsetProofs.{is_subset,is_superset,u8_contracts,u16_contracts,u32_contracts,u64_contracts,usize_contracts} BitSetSat.lawfulU32_satisfiable; do
    grep -Fxq "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
  done
)
python3 -B aeneas/counts/extract.py --check
snapshot > "$T/after.txt"
cmp "$T/before.txt" "$T/after.txt"
