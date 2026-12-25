"""Extend the managed iter selection without patching the release."""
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

cfg = json.loads(Path("aeneas/profiles/iter/extraction.json").read_text())
args = ["charon", "cargo", "--preset=aeneas"]
for name in cfg["entries"] + cfg["foreign_impl_entries"] + [
    "{impl core::iter::traits::collect::IntoIterator for _}::into_iter",
    "{impl core::iter::traits::iterator::Iterator for crate::Iter}::nth",
    "{impl core::iter::traits::iterator::Iterator for crate::Iter}::size_hint",
    "{impl core::clone::Clone for crate::Iter}::clone"
]:
    args.extend(["--start-from", name])
llbc = out / "Fresh.llbc"
subprocess.run([*args, "--dest-file", llbc, "--", *cfg["cargo_args"]], check=True)
subprocess.run([
    "aeneas", "-backend", "lean", "-split-files", "-filter-trait-methods",
    "-dest", out / "Fresh", llbc,
], check=True)
