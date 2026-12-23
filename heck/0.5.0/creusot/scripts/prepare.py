#!/usr/bin/env python3.11
"""Apply the reviewed Creusot source patch to a fresh copy of the locked release."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[2]
sys.path.insert(0, str(REPO / "scripts"))
from aeneas_management import source as pinned


def release_source(lock):
    version = ROOT.parent
    work = version / ".work"
    release = work / "source"
    if not release.exists():
        archive = work / "cache" / (lock["sha256"] + ".crate")
        if not archive.exists():
            cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
            name = f"{lock['name']}-{lock['version']}.crate"
            matches = sorted((cargo_home / "registry/cache").glob(f"*/{name}"))
            registry_archive = next((path for path in matches if pinned.digest(path) == lock["sha256"]), None)
            if registry_archive is not None:
                archive.parent.mkdir(parents=True, exist_ok=True)
                with pinned.exclusive(archive.with_suffix(".lock")):
                    if not archive.exists():
                        seed = archive.with_suffix(".partial")
                        shutil.copyfile(registry_archive, seed)
                        if pinned.digest(seed) != lock["sha256"]:
                            seed.unlink()
                            raise ValueError("Cargo registry archive changed while seeding the release cache")
                        seed.replace(archive)
        release = pinned.restore(version, offline=True)
    pinned.check(release, lock)
    return release


def check_sources(staged):
    tracked = ROOT / "src"
    staged = staged / "src"
    inventory = {path.relative_to(tracked) for path in tracked.rglob("*.rs")}
    generated = {path.relative_to(staged) for path in staged.rglob("*.rs")}
    if inventory != generated:
        raise ValueError(f"Tracked source inventory differs from the staged source: {inventory ^ generated}")
    for name in sorted(inventory):
        if (tracked / name).read_bytes() != (staged / name).read_bytes():
            raise ValueError(f"Tracked source differs from the staged release adaptation: src/{name}")


def prepare(destination):
    lock = json.loads((ROOT.parent / "source.lock.json").read_text())
    release = release_source(lock)
    shutil.copytree(release, destination)
    for name in ("Cargo.toml", "Cargo.lock", "why3find.json"):
        shutil.copy2(ROOT / name, destination / name)
    for name in ("case_spec.rs", "scalar_pipeline.rs", "std_model.rs"):
        shutil.copy2(ROOT / "src" / name, destination / "src" / name)
    (destination / "tests").mkdir()
    shutil.copy2(ROOT.parent / "tests/native_behavior.rs", destination / "tests/native_behavior.rs")
    subprocess.run(["patch", "-p1", "-f", "-F", "0", "-i", ROOT / "source.patch"],
                   cwd=destination, check=True)
    check_sources(destination)
    pinned.check(release, lock)
    print(f"Prepared adapted Creusot source: {destination}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="New workspace directory under a neutral Cargo context")
    prepare(parser.parse_args().destination.resolve())
