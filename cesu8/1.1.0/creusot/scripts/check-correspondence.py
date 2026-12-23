#!/usr/bin/env python3.11
"""Validate the pinned release and inspect exact Creusot source differences."""
import argparse
import difflib
import json
import sys
from pathlib import Path

WORKSPACE = Path(__file__).resolve().parents[1]
VERSION = WORKSPACE.parent
REPO = VERSION.parents[1]
sys.path.insert(0, str(REPO / "scripts"))
from aeneas_management import source


def check(workspace):
    lock_file = VERSION / "source.lock.json"
    lock = json.loads(lock_file.read_text())
    release = source.directory(VERSION)
    archive = VERSION / ".work/cache" / (lock["sha256"] + ".crate")
    if source.digest(archive) != lock["sha256"]:
        raise ValueError(f"Archive differs from source lock: {archive}")
    source.check(release, lock)
    inventory = source.inventory(workspace / "src")
    return release, inventory, lock_file


def source_diff(release, workspace, inventory):
    old_paths = source.inventory(release / "src")
    diff = []
    for name in sorted(old_paths.keys() | inventory.keys()):
        old = (release / "src" / name).read_bytes() if name in old_paths else b""
        new = (workspace / "src" / name).read_bytes() if name in inventory else b""
        diff.extend(difflib.diff_bytes(
            difflib.unified_diff,
            old.splitlines(keepends=True),
            new.splitlines(keepends=True),
            f"release/src/{name}".encode() if name in old_paths else b"/dev/null",
            f"creusot/src/{name}".encode() if name in inventory else b"/dev/null",
        ))
    return b"".join(diff)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workspace", type=Path, default=WORKSPACE)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--diff", action="store_true", help="emit the unified source diff")
    mode.add_argument("--expect-diff", type=Path, help="check against a recorded exact diff")
    args = parser.parse_args()
    release, inventory, lock_file = check(args.workspace)
    if args.diff or args.expect_diff:
        diff = source_diff(release, args.workspace, inventory)
        if args.diff:
            sys.stdout.buffer.write(diff)
        elif diff != args.expect_diff.read_bytes():
            raise ValueError("Creusot source differs from the recorded comparison")
    else:
        print(json.dumps({
            "release_source_lock_sha256": source.digest(lock_file),
            "creusot_src": inventory,
            "creusot_cargo_toml_sha256": source.digest(args.workspace / "Cargo.toml"),
            "creusot_cargo_lock_sha256": source.digest(args.workspace / "Cargo.lock"),
        }, indent=2, sort_keys=True))
    source.check(release, json.loads(lock_file.read_text()))


if __name__ == "__main__":
    main()
