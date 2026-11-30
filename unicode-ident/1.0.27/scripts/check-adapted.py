#!/usr/bin/env python3.11
"""Replay the numeric-core patch and pack the pinned table bytes for extraction."""

import argparse
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[1] / "scripts"))
from aeneas_management import source

BLOCK_SIZE = 64
SIZES = {"TRIE_START": 511, "TRIE_CONTINUE": 1793, "LEAF": 8064}
TABLE = re.compile(
    r"pub\(crate\) static (\w+): (Align\d+)<\[u8; (\d+)\]> = \2\(\[(.*?)\]\);",
    re.S,
)
BYTE = re.compile(r"0x[0-9A-Fa-f]{2}")


def pack_tables(original):
    seen = set()

    def pack(match):
        name, align, size, body = match.groups()
        values = [v.strip() for v in body.split(",") if v.strip()]
        if name in seen or len(values) != int(size) or SIZES.get(name) != int(size):
            raise ValueError(f"unexpected table layout for {name}")
        if not all(BYTE.fullmatch(value) for value in values):
            raise ValueError(f"unexpected byte literal in {name}")
        seen.add(name)

        padded = values + ["0x00"] * (-len(values) % BLOCK_SIZE)
        rows = [padded[i : i + BLOCK_SIZE] for i in range(0, len(padded), BLOCK_SIZE)]
        for i, value in enumerate(values):
            if rows[i // BLOCK_SIZE][i % BLOCK_SIZE] != value:
                raise ValueError(f"table byte moved in {name} at {i}")

        names = [f"{name}_{i}" for i in range(len(rows))]
        definitions = [
            f"static {row_name}: [u8; {BLOCK_SIZE}] = [{', '.join(row)}];"
            for row_name, row in zip(names, rows, strict=True)
        ]
        definitions.append(
            f"pub(crate) static {name}: {align}<[[u8; {BLOCK_SIZE}]; {len(rows)}]> = "
            f"{align}([{', '.join(names)}]);"
        )
        return "\n".join(definitions)

    grouped = TABLE.sub(pack, original)
    if seen != set(SIZES):
        raise ValueError("missing one or more pinned tables")
    return grouped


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
        raise ValueError("the derived input directory must not be a symlink")

    with tempfile.TemporaryDirectory(dir=work) as temporary:
        candidate = Path(temporary) / "input"
        shutil.copytree(release, candidate)
        manifest = (ROOT / "Cargo.toml").read_text()
        (candidate / "Cargo.toml").write_text(manifest.replace(".work/source/", ""))
        shutil.copyfile(ROOT / "Cargo.lock", candidate / "Cargo.lock")

        patch = ROOT / "aeneas/profiles/default/source.patch"
        subprocess.run(
            ["patch", "-p1", "-f", "-F", "0", "-i", patch], cwd=candidate, check=True
        )
        tables = candidate / "src/tables.rs"
        tables.write_text(pack_tables(tables.read_text()))

        original = source.inventory(release)
        derived = source.inventory(candidate)
        changed = {path for path in original if original[path] != derived.get(path)}
        if set(original) != set(derived) or not changed <= {
            "Cargo.toml", "Cargo.lock", "src/lib.rs", "src/tables.rs"
        } or not {"src/lib.rs", "src/tables.rs"} <= changed:
            raise ValueError(f"unexpected changes to release files: {changed}")
        if args.check:
            if source.inventory(destination) != derived:
                raise ValueError("derived extraction input differs from the replay")
        else:
            if destination.exists():
                source.inventory(destination)
                shutil.rmtree(destination)
            candidate.rename(destination)

    print("Checked release inventory, numeric-core patch, and all original table bytes.")


if __name__ == "__main__":
    main()
