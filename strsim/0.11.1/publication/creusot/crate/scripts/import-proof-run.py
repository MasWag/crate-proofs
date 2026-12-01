#!/usr/bin/env python3.11
"""Restore and audit the original Creusot proof run without replaying SMT."""

from pathlib import Path
import tarfile
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[2] / "creusot/scripts"))

from audit import audit, check
from verify import digest, files, read_json

RUN = "run-64yugy4z"
SHA256 = "99ed41d4201c6b3adfb32398a88a3993cea7d1981e89304383de0bb878fd8dac"


def restore():
    archive = ROOT.parents[1] / "evidence" / f"{SHA256}.tar.gz"
    check(digest(archive) == SHA256, "Unexpected original archive digest")
    output = ROOT / ".work/imported-creusot" / RUN
    output.mkdir(parents=True)
    with tarfile.open(archive, "r:gz") as bundle:
        entries = bundle.getmembers()
        names = {entry.name for entry in entries}
        check(len(entries) == len(names) and "manifest.json" in names, "Invalid archive inventory")
        for entry in entries:
            path = Path(entry.name)
            check(entry.isfile() and not path.is_absolute() and ".." not in path.parts
                  and (entry.name == "manifest.json" or path.parts[0] == "payload"),
                  "Invalid archive member")
        bundle.extractall(output, members=entries)
    run = output / "payload"
    retained = read_json(output / "manifest.json")["files"]
    actual = {file.relative_to(run).as_posix(): file for file in files(run)}
    check(actual.keys() == retained.keys() and all(
        digest(file) == retained[name]["sha256"] and file.stat().st_size == retained[name]["bytes"]
        for name, file in actual.items()), "Extracted archive inventory or contents differ")
    return run


if __name__ == "__main__":
    run = restore()
    audit(run)
    inputs = run / "workspace-inputs"
    check(all(digest(path) == digest(ROOT / path.relative_to(inputs)) for path in files(inputs)),
          "Recording package differs from the originally compiled package")
    result = read_json(run / "result.json")
    check(len(result["targets"]) == 25 and result["root_count"] == result["closed_root_count"] == 86,
          "Original target or root counts differ")
    print(f"Reaudited original Creusot 0.14.0 {RUN}: 25 targets and 86 closed roots.")
