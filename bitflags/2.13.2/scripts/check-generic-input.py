#!/usr/bin/env python3
"""Reconstruct or validate the isolated source view for generic extraction."""

import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
actual = root / ".work/generic-input"
patch = root / "aeneas/profiles/default/generic-source.patch"


def contents(directory):
    """Return a relative path to exact file bytes mapping."""
    return {
        path.relative_to(directory): path.read_bytes()
        for path in directory.rglob("*")
        if path.is_file()
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=root / ".work") as directory:
        expected = Path(directory)
        expected_source = expected / ".work/source"
        shutil.copytree(root / ".work/source", expected_source)
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copyfile(root / name, expected / name)
        subprocess.run(
            ["patch", "--batch", "--forward", "-p1", "-i", str(patch)],
            cwd=expected_source,
            check=True,
        )
        if not args.check:
            actual.mkdir(exist_ok=True)
            source = actual / ".work/source"
            if source.exists():
                shutil.rmtree(source)
            shutil.copytree(expected_source, source)
            for name in ("Cargo.toml", "Cargo.lock"):
                shutil.copyfile(expected / name, actual / name)
        if contents(expected_source) != contents(actual / ".work/source"):
            raise ValueError("Generic extraction source differs from the replayed patch")
        for name in ("Cargo.toml", "Cargo.lock"):
            if (expected / name).read_bytes() != (actual / name).read_bytes():
                raise ValueError(f"Generic extraction {name} differs from the release workspace")
    print("Generic extraction view matches the pinned source and module-path patch.")


if __name__ == "__main__":
    main()
