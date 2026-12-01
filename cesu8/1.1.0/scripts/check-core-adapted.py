#!/usr/bin/env python3.11
"""Reproduce or check the indexed source without modifying the release."""
import argparse
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root.parents[1] / "scripts"))
from aeneas_management import source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    work = root / ".work"
    release = work / "source"
    dest = work / "core-adapted-input"
    profile = root / "aeneas/profiles/core_adapted"
    lock = json.loads((root / "source.lock.json").read_text())
    source.check(release, lock)
    if dest.is_symlink():
        raise ValueError(f"Symlink in derived input path: {dest}")

    with tempfile.TemporaryDirectory(dir=work) as temporary:
        stage = Path(temporary) / "input"
        shutil.copytree(release, stage)
        # Compile both variants of the subject with the same pinned manifest and tests.
        manifest = (root / "Cargo.toml").read_text()
        (stage / "Cargo.toml").write_text(manifest.replace(".work/source/", ""))
        shutil.copy2(root / "Cargo.lock", stage)
        shutil.copytree(root / "tests", stage / "tests")
        subprocess.run(
            ["patch", "-p1", "-f", "-F", "0", "-i", profile / "source.patch"],
            cwd=stage, check=True,
        )
        expected = source.inventory(stage)
        if args.check:
            if not dest.is_dir() or source.inventory(dest) != expected:
                raise ValueError("Indexed source differs from the checked release plus patch")
        else:
            if dest.exists():
                # Read the existing tree first to reject symlinks before replacement.
                source.inventory(dest)
                shutil.rmtree(dest)
            stage.rename(dest)
        print("Exact indexed input matches release, source patch, and native test inputs.")


if __name__ == "__main__":
    main()
