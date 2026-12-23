#!/usr/bin/env python3
"""Check that inherited Cargo settings leave the locked graph unchanged."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def metadata(cwd):
    return json.loads(subprocess.check_output(
        ["cargo", "metadata", "--locked", "--format-version", "1",
         "--filter-platform", "aarch64-apple-darwin", "--manifest-path",
         str(ROOT / "Cargo.toml")],
        cwd=cwd,
    ))


def config_digests():
    locations = {parent / ".cargo" for parent in (ROOT, *ROOT.parents)}
    locations.add(Path(os.environ.get("CARGO_HOME", str(Path.home() / ".cargo"))))
    return {
        str(path): hashlib.sha256(path.read_bytes()).hexdigest()
        for folder in sorted(locations)
        for name in ("config", "config.toml")
        if (path := folder / name).is_file()
    }


def main(phase):
    run = Path(os.environ["AENEAS_RUN_DIR"])
    before = run / "cargo-context-before.json"
    with tempfile.TemporaryDirectory(prefix="adler32-cargo-context-", dir="/private/tmp") as work:
        local, isolated = metadata(ROOT), metadata(work)
    if local != isolated:
        raise ValueError("Inherited Cargo configuration changed the locked Cargo metadata")
    snapshot = {
        "inherited_cargo_configs_sha256": config_digests(),
        "locked_metadata_sha256": hashlib.sha256(
            json.dumps(isolated, sort_keys=True).encode()
        ).hexdigest(),
    }
    rendered = json.dumps(snapshot, indent=2, sort_keys=True) + "\n"
    if phase == "after" and before.read_text() != rendered:
        raise ValueError("Cargo context changed during verification")
    (run / f"cargo-context-{phase}.json").write_text(rendered)


if __name__ == "__main__":
    if sys.argv[1:] not in (["before"], ["after"]):
        raise SystemExit("Expected before or after")
    main(sys.argv[1])
