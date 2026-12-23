#!/usr/bin/env python3.11
"""Prepare or check the extraction input against the locked release and patch."""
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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()

    work = ROOT / ".work"
    release = work / "source"
    destination = work / "adapted-input"
    lock = json.loads((ROOT / "source.lock.json").read_text())
    source.check(release, lock)
    if destination.is_symlink():
        raise ValueError("The derived input directory must not be a symlink")

    with tempfile.TemporaryDirectory(dir=work) as temporary:
        candidate = Path(temporary) / "input"
        shutil.copytree(release, candidate)
        manifest = (ROOT / "Cargo.toml").read_text()
        (candidate / "Cargo.toml").write_text(manifest.replace(".work/source/", ""))
        shutil.copyfile(ROOT / "Cargo.lock", candidate / "Cargo.lock")
        shutil.copytree(ROOT / "tests", candidate / "tests")
        patch = ROOT / "aeneas/profiles/default/source.patch"
        subprocess.run(["patch", "-p1", "-f", "-F", "0", "-i", patch],
                       cwd=candidate, check=True)
        original = source.inventory(release)
        derived = source.inventory(candidate)
        changed_release_paths = {path for path in original if original[path] != derived.get(path)}
        if changed_release_paths != {"Cargo.toml", "src/lib.rs"}:
            raise ValueError(f"Unexpected changes to release files: {changed_release_paths}")
        if args.check:
            if source.inventory(destination) != derived:
                raise ValueError("The extraction input differs from the locked release plus patch")
        else:
            if destination.exists():
                source.inventory(destination)
                shutil.rmtree(destination)
            candidate.rename(destination)
        print("Checked adapted source and all unchanged release files.")


if __name__ == "__main__":
    main()
