#!/usr/bin/env python3.11
"""Record Cargo configuration file identities without exposing file contents."""
import argparse
import hashlib
import json
import os
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def snapshot():
    working_directories = [root, root / ".work/core-adapted-input"]
    default_home = Path.home() / ".cargo"
    cargo_home = Path(os.environ.get("CARGO_HOME", default_home))
    config_dirs = set()
    for working_dir in working_directories:
        config_dirs.add((working_dir / cargo_home).resolve())
        config_dirs.update(parent / ".cargo" for parent in (working_dir, *working_dir.parents))

    files = {}
    for directory in sorted(config_dirs):
        for name in ("config", "config.toml"):
            path = directory / name
            files[str(path)] = hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None
    return {"working_directories": [str(path) for path in working_directories], "files_sha256": files}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    path = Path(os.environ["AENEAS_RUN_DIR"]) / "cargo-config.json"
    observed = snapshot()
    if args.check:
        if json.loads(path.read_text()) != observed:
            raise ValueError("Inherited Cargo configuration changed during verification")
    else:
        with path.open("x") as handle:
            json.dump(observed, handle, indent=2)
            handle.write("\n")
    print("Inherited Cargo configuration identities checked.")


if __name__ == "__main__":
    main()
