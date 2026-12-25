#!/usr/bin/env bash
# Supplemental split-file model check. This creates no managed verification receipt.
set -euo pipefail
cd "$(dirname "$0")/../.."
source scripts/env.sh
export AENEAS_SOURCE="$PWD/.work/selected-tools/aeneas"
export CARGO_NET_OFFLINE=true
python3 scripts/check-model-inputs.py
here="$PWD/aeneas/aggregate"
build="$PWD/.work/selected-proofs"
test -d "$build/.lake/build" || { echo 'Run scripts/verify.sh to prepare the default profile.' >&2; exit 1; }
lib="$(rustup run nightly-2026-09-17 rustc --print sysroot)/lib/rustlib/src/rust/library"
(cd "$lib" && shasum -a 256 -c "$here/std.sha256")
work="$(mktemp -d "$PWD/.work/runs/aggregate-XXXXXXXX")"
echo "Scratch directory $work"
# Fingerprint the supplement and all reused proof sources while replaying.
root=$PWD
snapshot() (
  cd "$root"
  shasum -a 256 aeneas/aggregate/*.{lean,py,sh,sha256} aeneas/aggregate/order \
    aeneas/profiles/default/{extraction,runtime-checks}.json tests/ShiftChecks.lean \
    source.lock.json Cargo.toml Cargo.lock upstream/src/*.rs
  while IFS= read -r name; do
    shasum -a 256 "aeneas/profiles/default/proofs/$name.lean"
  done <"$here/order"
)
snapshot >"$work/before.sha256"
export CARGO_TARGET_DIR="$work/target"
mkdir "$work/Four"
python3 "$here/extract.py" "$work" >"$work/extract.log" 2>&1 || { tail -10 "$work/extract.log"; exit 1; }
cp "$here/FunsExternal.lean" "$work/Four/"
cp "$here/"{Bounds,Merge,Trace,Union,Output,Minimum,Split,Optimal,Wide,Tagged,Combine}.lean "$work/"
mkdir "$work/Proofs"
while IFS= read -r name; do
  cp "aeneas/profiles/default/proofs/$name.lean" "$work/Proofs/"
done <"$here/order"
printf 'module\npublic import Four.Funs\n' >"$work/Ipnet.lean"
cp tests/ShiftChecks.lean "$work/"
lean="$(cd "$build" && lake env which lean)"
export LEAN_PATH="$work:$(cd "$build" && lake env printenv LEAN_PATH)"
cd "$work"
python3 "$here/families.py"
for name in ShiftChecks Four/Types Four/FunsExternal Four/Funs Ipnet \
    $(cat "$here/order") \
    Bounds Merge Trace Union Output Minimum Split Optimal Wide Bounds6 Merge6 Trace6 Union6 Output6 Minimum6 Split6 Optimal6 Tagged Combine; do
  "$lean" -DwarningAsError=true -o "$name.olean" "$name.lean"
done
{
  printf 'import Wide\nimport Output6\nimport Combine\n'
  for net in Ipv4Net Ipv6Net IpNet; do
    echo "#print axioms ipnet.ipnet.$net.aggregate"
  done
  awk '/^theorem / {print "#print axioms Aggregate." $2}' {Bounds,Merge,Trace,Union,Output,Minimum,Split,Optimal,Wide}.lean
  awk '/^theorem / {print "#print axioms Aggregate6." $2}' {Bounds,Merge,Trace,Union,Output,Minimum,Split,Optimal}6.lean
  awk '/^theorem / {print "#print axioms Tagged." $2}' Tagged.lean Combine.lean
} >Audit.lean
"$lean" Audit.lean | tee audit.log
python3 - <<'PY'
import re
from pathlib import Path
roots = re.findall(r'#print axioms (\S+)', Path('Audit.lean').read_text())
checked = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path('audit.log').read_text())
required = {f'{family}.aggregate_optimal' for family in ('Aggregate', 'Aggregate6', 'Tagged')}
if not required.issubset(roots) or len(set(roots)) != len(roots):
    raise SystemExit('Missing optimality theorem or duplicate audit root')
if [name for name, _ in checked] != roots or any(
        set(deps.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'} for _,deps in checked):
    raise SystemExit("Unexpected axiom audit output")
print(f"Checked extracted IPv4, IPv6 and mixed aggregation bodies and {len(roots)-3} supplemental theorem roots")
PY
snapshot >"$work/after.sha256"
cmp "$work/before.sha256" "$work/after.sha256"
