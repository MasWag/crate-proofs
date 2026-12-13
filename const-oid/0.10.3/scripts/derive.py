#!/usr/bin/env python3.11
"""Derive the extraction workspace from the checksum-pinned crates.io sources."""
import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[1] / "scripts"))
from aeneas_management import source


def extraction_inputs(directory):
    paths = [*directory.joinpath("src").rglob("*"), *(
        directory / name for name in ("Cargo.toml", "Cargo.lock", "README.md")
    )]
    return {path.relative_to(directory): source.digest(path) for path in paths if path.is_file()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    release = source.directory(ROOT)
    source.check(release, json.loads((ROOT / "source.lock.json").read_text()))
    adaptation = ROOT / "verification/adaptation"
    destination = ROOT / ".work/extract"
    with tempfile.TemporaryDirectory(prefix="derive-", dir=destination.parent) as temporary:
        derived = Path(temporary) / "extract"
        shutil.copytree(release / "src", derived / "src")
        shutil.copyfile(release / "README.md", derived / "README.md")
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copyfile(adaptation / name, derived / name)
        subprocess.run(
            ["patch", "-s", "-p1", "-i", str(adaptation / "extraction.patch")],
            check=True, cwd=derived,
        )
        if destination.exists() and extraction_inputs(derived) == extraction_inputs(destination):
            return
        if args.check:
            raise SystemExit("Derived extraction workspace differs from checked inputs")
        if destination.exists():
            raise SystemExit(f"Move stale extraction workspace aside before regenerating: {destination}")
        derived.rename(destination)


if __name__ == "__main__":
    main()
