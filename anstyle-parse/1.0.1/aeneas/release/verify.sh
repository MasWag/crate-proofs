#!/usr/bin/env bash
# Supplemental split-file replay on the managed Aeneas installation.
set -euo pipefail
cd "$(dirname "$0")/../.."
root=$PWD
here="$PWD/aeneas/release"
export P="$PWD/aeneas/profiles/adapted"
tools="$PWD/.work/selected-tools/aeneas"
build="$PWD/.work/build/adapted/aarch64-apple-darwin/proofs"
test -d "$build/.lake/build" || { echo 'Run the managed adapted profile first.' >&2; exit 1; }
export PATH="/opt/homebrew/opt/rustup/bin:$tools/bin:$tools/charon/bin:$PATH"
export RUSTUP_AUTO_INSTALL=0 ELAN_TOOLCHAIN=leanprover/lean4:v4.35.0
export RUSTUP_TOOLCHAIN=1.94.1 CARGO_NET_OFFLINE=true
rustc -vV | grep -Fx 'host: aarch64-apple-darwin'
lib="$(rustup run nightly-2026-09-17 rustc --print sysroot)/lib/rustlib/src/rust/library"
(cd "$lib" && shasum -a 256 -c "$here/std.sha256")
python3 - <<'PY'
import hashlib, json, shutil
from pathlib import Path
def check(path, expected):
    if hashlib.sha256(path.read_bytes()).hexdigest() != expected:
        raise SystemExit(f"Input mismatch: {path}")
files = json.loads(Path("source.lock.json").read_text())["files"]
src = Path(".work/source")
for name, item in files.items():
    check(src / name, item["sha256"])
if any(str(p.relative_to(src)) not in files for p in (src/"src").rglob("*.rs")):
    raise SystemExit("Unlisted Rust source")
tools = json.loads(Path(".work/selected-tools/receipt.json").read_text())["binaries"]
for exe in ("aeneas", "charon", "charon-driver"):
    check(Path(shutil.which(exe)), tools[exe])
PY
work="$(mktemp -d "$PWD/.work/runs/release-XXXXXXXX")"
echo "Scratch directory $work"
snapshot() (
  cd "$root"
  shasum -a 256 aeneas/release/*.{lean,py,sh,sha256} aeneas/profiles/adapted/proofs/Specs.lean \
    source.lock.json Cargo.toml Cargo.lock .work/source/src/*.rs .work/source/src/state/*.rs
)
snapshot >"$work/before.sha256"
export CARGO_TARGET_DIR="$work/target"
mkdir "$work/Release"
charon cargo --preset=aeneas --start-from crate::state::state_change \
  --start-from crate::Parser::process_utf8 \
  --start-from '{impl core::convert::TryFrom for crate::state::definitions::State}::try_from' \
  --start-from '{impl core::convert::TryFrom for crate::state::definitions::Action}::try_from' \
  --start-from crate::params::Params::iter \
  --start-from '{impl core::iter::traits::collect::IntoIterator for _}::into_iter' \
  --include 'core::result::_::copied' \
  --dest-file "$work/Release.llbc" -- --lib --locked --offline >"$work/charon.log" 2>&1
aeneas -backend lean -split-files -filter-trait-methods -dest "$work/Release" \
  "$work/Release.llbc" >"$work/aeneas.log" 2>&1
cp "$here/"{TypesExternal,FunsExternal}.lean "$work/Release/"
cp "$here/"{ReleaseTable,ReleaseUtf8,Small}.lean "$work/"
lean="$(cd "$build" && lake env which lean)"
export LEAN_PATH="$work:$(cd "$build" && lake env printenv LEAN_PATH)"
cd "$work"
python3 "$here/spec.py"
for name in Release/TypesExternal Release/Types Release/FunsExternal Release/Funs \
    Frozen ReleaseTable ReleaseUtf8 Small; do
  echo "Checking $name"
  "$lean" -DwarningAsError=true -o "$name.olean" "$name.lean"
done
{
  printf 'import ReleaseTable\nimport ReleaseUtf8\nimport Small\n'
  for name in state.state_change state.state_change_ state.definitions.unpack Parser.process_utf8 \
      state.definitions.{State,Action}.Insts.CoreConvertTryFromU8U8.try_from params.Params.iter \
      SharedAParams.Insts.CoreIterTraitsCollectIntoIteratorSharedASliceU16ParamsIter.into_iter; do
    echo "#print axioms anstyle_parse.$name"
  done
  awk '/^theorem / {print "#print axioms ReleaseProofs." $2}' {ReleaseTable,ReleaseUtf8,Small}.lean
} >Audit.lean
"$lean" Audit.lean | tee audit.log
python3 - <<'PY'
import re
from pathlib import Path
roots = re.findall(r'#print axioms (\S+)', Path('Audit.lean').read_text())
checked = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", Path('audit.log').read_text())
required = {"ReleaseProofs."+name for name in ("stateChange","lookup_eq","unpack_eq","nibble_tags",
    "utf8_step","paramsIter","paramsIntoIter","stateTryFrom","actionTryFrom")}
if not required.issubset(roots) or len(set(roots)) != len(roots):
    raise SystemExit("Missing or duplicated audit root")
if [name for name, _ in checked] != roots or any(
        set(deps.replace(",", " ").split()) - {"propext","Classical.choice","Quot.sound"}
        for _, deps in checked):
    raise SystemExit("Unexpected axiom audit output")
print(f"Checked eight extracted functions and {len(roots)-8} theorem roots")
PY
snapshot >"$work/after.sha256"
cmp "$work/before.sha256" "$work/after.sha256"
