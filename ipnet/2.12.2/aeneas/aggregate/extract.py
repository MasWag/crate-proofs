"""Run the pinned split backend. Its unused external template is never imported."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

work = Path(sys.argv[1])
profile = Path("aeneas/profiles/default")
for name, item in json.loads(Path("source.lock.json").read_text())["files"].items():
    if hashlib.sha256((Path("upstream") / name).read_bytes()).hexdigest() != item["sha256"]:
        raise ValueError(f"Release source mismatch: {name}")

# The shared single-file extractor cannot emit the separate external model module.
config = json.loads((profile / "extraction.json").read_text())
llbc = work / "Four.llbc"
args = ["charon", "cargo", "--preset=aeneas"]
for name in (config["entries"] + config["impl_entries"] + config["foreign_impl_entries"]
             + ["crate::ipnet::IpNet::aggregate"]):
    args.extend(["--start-from", name])
for name in config["charon_include"] + ["alloc::vec::_::is_empty"]:
    args.extend(["--include", name])
for name in config["charon_opaque"]:
    args.extend(["--opaque", name])
subprocess.run([*args, "--dest-file", llbc, "--", *config["cargo_args"]], check=True)
if json.loads(llbc.read_text())["translated"]["runtime_checks"] != json.loads(
        (profile / "runtime-checks.json").read_text()):
    raise ValueError("Runtime checks changed")

dest = work / "Four"
subprocess.run(["aeneas", "-backend", "lean", "-split-files", "-filter-trait-methods",
                "-dest", dest, llbc], check=True)
if {f.name for f in dest.glob("*.lean")} != {"Types.lean", "Funs.lean", "FunsExternal_Template.lean"}:
    raise ValueError("Unexpected split module inventory")
for name in ("Types.lean", "Funs.lean"):
    text = (dest / name).read_text()
    if re.search(r"(?m)^\s*(?:axiom|opaque|partial def)\b|\b(?:sorry|admit)\b", text):
        raise ValueError(f"Incomplete generated model in {name}")
for symbol in ("aggregate_loop.body", "aggregate"):
    if f"def ipnet.IpNet.{symbol}\n" not in text:
        raise ValueError(f"Missing generated definition: {symbol}")
