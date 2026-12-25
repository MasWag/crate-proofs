"""Extract shrink_to_fit with the release inventory checked by the counts supplement."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "counts"))
from extract import inputs

cfg = inputs()
out = Path(sys.argv[1])
args = ["charon", "cargo", "--preset=aeneas", "--start-from", "crate::set::_::shrink_to_fit"]
for name in cfg["include"]:
    args.extend(["--include", name])
llbc = out / "Fresh.llbc"
subprocess.run([*args, "--dest-file", llbc, "--", *cfg["cargo_args"]], check=True)
subprocess.run([
    "aeneas", "-backend", "lean", "-split-files", "-filter-trait-methods",
    "-dest", out / "Fresh", llbc,
], check=True)
