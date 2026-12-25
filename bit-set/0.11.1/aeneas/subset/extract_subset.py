"""Use the counts supplement's release checks for the two inclusion queries."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "counts"))
from extract import inputs

cfg = inputs()
out = Path(sys.argv[1])
args = ["charon", "cargo", "--preset=aeneas"]
for method in ("is_superset", "is_subset"):
    args.extend(["--start-from", f"crate::set::_::{method}"])
for name in (
    "core::iter::adapters::skip::Skip", "core::iter::adapters::skip::_::new",
    "bit_vec", "crate::set::BitSet", "crate::set::_", "crate::util",
    "core::iter::traits::iterator::Iterator::zip",
    "core::iter::traits::iterator::Iterator::skip",
):
    args.extend(["--include", name])
llbc = out / "Fresh.llbc"
subprocess.run([*args, "--dest-file", llbc, "--", *cfg["cargo_args"]], check=True)
subprocess.run([
    "aeneas", "-backend", "lean", "-split-files", "-filter-trait-methods",
    "-dest", out / "Fresh", llbc,
], check=True)
