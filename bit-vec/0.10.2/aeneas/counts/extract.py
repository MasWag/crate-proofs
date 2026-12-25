"""Extend the managed default selection without patching the release."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

out = Path(sys.argv[1])
source = Path(".work/source")
for path, info in json.loads(Path("source.lock.json").read_text())["files"].items():
    if hashlib.sha256((source / path).read_bytes()).hexdigest() != info["sha256"]:
        sys.exit(f"release file changed: {path}")

cfg = json.loads(Path("aeneas/profiles/default/extraction.json").read_text())
args = ["charon", "cargo", "--preset=aeneas"]
for name in cfg["entries"] + cfg["foreign_impl_entries"] + [
    "crate::BitVec::count_ones", "crate::BitVec::count_zeros"
]:
    args.extend(["--start-from", name])
for method in ("sum", "map"):
    args.extend(["--include", f"core::iter::traits::iterator::Iterator::{method}"])
llbc = out / "Fresh.llbc"
subprocess.run([*args, "--dest-file", llbc, "--", *cfg["cargo_args"]], check=True)
subprocess.run([
    "aeneas", "-backend", "lean", "-split-files", "-filter-trait-methods",
    "-dest", out / "Fresh", llbc,
], check=True)
