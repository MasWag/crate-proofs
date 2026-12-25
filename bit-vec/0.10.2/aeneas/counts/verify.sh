#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
D="$PWD/aeneas/counts"
P="$PWD/aeneas/profiles/default/proofs"
B="$PWD/.work/build/default/aarch64-apple-darwin/proofs"
A="$PWD/.work/selected-tools/aeneas"
export PATH="$A/bin:$A/charon/bin:/opt/homebrew/opt/rustup/bin:$PATH"
export RUSTUP_TOOLCHAIN=1.91.1 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export CARGO_NET_OFFLINE=true
rustc -vV | grep -Fx 'host: aarch64-apple-darwin'
shasum -a 256 -c "$D/inputs.sha256"
core="$(rustup run nightly-2026-09-17 rustc --print sysroot)/lib/rustlib/src/rust/library/core/src"
(cd "$core" && shasum -a 256 -c "$D/core.sha256")
mkdir -p .work/runs
T=$(mktemp -d "$PWD/.work/runs/counts.XXXXXXXX")
echo "$T"
snapshot() {
  (cd "$D" && shasum -a 256 *.lean *.sha256 extract.py verify.sh)
  (cd "$P" && shasum -a 256 Specs.lean Proofs/{Basic,Model}.lean)
}
snapshot > "$T/before.sha256"
export CARGO_TARGET_DIR="$T/target"
mkdir "$T/Fresh" "$T/Proofs"
python3 "$D/extract.py" "$T" > "$T/extract.log" 2>&1 || { tail -40 "$T/extract.log"; exit 1; }
cp "$D/FunsExternal.lean" "$T/Fresh/"
cp "$P/Specs.lean" "$D"/{Math,Blocks,Fold,Counts,Audit}.lean "$T/"
cp "$P"/Proofs/{Basic,Model}.lean "$T/Proofs/"
echo 'import Fresh.Funs' > "$T/BitVecRs.lean"
# Only reuse dependencies. Compile every crate module in the fresh directory.
deps=$(cd "$B" && lake env printenv LEAN_PATH)
export LEAN_PATH="$T:${deps//$B\/.lake\/build\/lib\/lean:/}"
cd "$T"
shasum -a 256 -c "$D/generated.sha256"
for mod in Fresh/Types Fresh/FunsExternal Fresh/Funs BitVecRs Specs Proofs/Basic Proofs/Model Math Blocks Fold Counts; do
  echo "Checking $mod"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
lean -DwarningAsError=true Audit.lean | tee audit.log
for name in ones zeros hint blocks_next_eq; do
  grep -Fxq "'bit_vec.Proofs.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" audit.log
done
snapshot > "$T/after.sha256"
cmp before.sha256 after.sha256
