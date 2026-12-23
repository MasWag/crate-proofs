#!/usr/bin/env python3.11
"""Prepare the reviewed runtime adaptation from the checksum-pinned release."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[2]
sys.path.insert(0, str(REPO / "scripts"))
from aeneas_management import source as pinned


def prepare(destination):
    lock = json.loads((ROOT.parent / "source.lock.json").read_text())
    release = pinned.restore(ROOT.parent, offline=True)
    pinned.check(release, lock)
    destination.mkdir()
    shutil.copytree(release / "src", destination / "src")
    for name in ("Cargo.toml", "Cargo.lock", "why3find.json"):
        shutil.copyfile(ROOT / name, destination / name)
    subprocess.run(
        ["patch", "-p1", "-f", "-F", "0", "-i", ROOT / "source.patch"],
        cwd=destination,
        check=True,
    )
    original_tables = (release / "src/tables.rs").read_bytes()
    expected_tables = original_tables
    for name in (b"TRIE_START", b"TRIE_CONTINUE", b"LEAF"):
        old = b"pub(crate) static " + name + b":"
        new = b"pub(crate) const " + name + b":"
        if expected_tables.count(old) != 1:
            raise ValueError(f"Expected one exact static declaration for {name!r}")
        expected_tables = expected_tables.replace(old, new)
    if (destination / "src/tables.rs").read_bytes() != expected_tables:
        raise ValueError("The table source differs by more than its three storage keywords")
    for item in sorted((ROOT / "src").glob("*.rs")):
        target = destination / "src" / item.name
        if target.exists():
            raise ValueError(f"Cannot replace a released source file: {target}")
        shutil.copyfile(item, target)
    (destination / "examples").mkdir()
    shutil.copyfile(ROOT.parent / "verification/native_xid.rs",
                    destination / "examples/native_xid.rs")
    pinned.check(release, lock)
    print(f"Prepared Creusot source: {destination}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("destination", type=Path)
    prepare(cli.parse_args().destination.resolve())
