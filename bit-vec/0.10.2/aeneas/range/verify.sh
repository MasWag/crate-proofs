#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
R=$PWD
D=$R/aeneas/range
C=$R/aeneas/counts
P=$R/aeneas/profiles/iter/proofs
B=$R/.work/build/default/aarch64-apple-darwin/proofs
A=$R/.work/selected-tools/aeneas
export PATH="$A/bin:$A/charon/bin:/opt/homebrew/opt/rustup/bin:$PATH"
export RUSTUP_TOOLCHAIN=1.91.1 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export CARGO_NET_OFFLINE=true RUSTUP_AUTO_INSTALL=0
rustc -vV | grep -Fx 'host: aarch64-apple-darwin'
shasum -a 256 -c "$C/inputs.sha256"
mkdir -p .work/runs
T=$(mktemp -d "$R/.work/runs/range.XXXXXXXX")
echo "$T"
core="$(rustup run nightly-2026-09-17 rustc --print sysroot)/lib/rustlib/src/rust/library/core/src"
(cd "$core" && shasum -a 256 -c "$D/core.sha256")
snapshot() {
  (cd "$D" && shasum -a 256 *.lean *.sha256 extract.py verify.sh)
  (cd "$P" && shasum -a 256 ../extraction.json IterSpecs.lean IterProofs/{Basic,Model,Get}.lean)
  shasum -a 256 "$C/inputs.sha256"
}
snapshot > "$T/before.sha256"
export CARGO_TARGET_DIR="$T/target"
mkdir "$T/Fresh" "$T/IterProofs"
python3 "$D/extract.py" "$T" > "$T/extract.log" 2>&1 || { tail -40 "$T/extract.log"; exit 1; }
printf 'module\npublic import Aeneas\n' > "$T/Fresh/TypesExternal.lean"
cp "$D/FunsExternal.lean" "$T/Fresh/"
cp "$P/IterSpecs.lean" "$D"/{RangeProofs,Audit}.lean "$T/"
cp "$P"/IterProofs/{Basic,Model,Get}.lean "$T/IterProofs/"
echo 'import Fresh.Funs' > "$T/BitVecIter.lean"
deps=$(cd "$B" && lake env printenv LEAN_PATH)
export LEAN_PATH="$T:${deps//$B\/.lake\/build\/lib\/lean:/}"
cd "$T"
shasum -a 256 -c "$D/generated.sha256"
for mod in Fresh/{TypesExternal,Types,FunsExternal,Funs} BitVecIter IterSpecs IterProofs/{Basic,Model,Get} RangeProofs Audit; do
  echo "Checking $mod"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean" > "$mod.log" 2>&1 || { cat "$mod.log"; exit 1; }
done
cat Audit.log
for name in shared_iter clone_iter hint_iter nth_iter; do
  grep -Fxq "'bit_vec.Proofs.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Audit.log
done
snapshot > after.sha256
cmp before.sha256 after.sha256
