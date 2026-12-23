#!/usr/bin/env python3.11
"""Check the publication copy, selected release bodies and optional Creusot sessions."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import tomllib
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
CRATE = HERE / "crate"
ROOT = HERE.parent
VERSION = ROOT.parent
LOCK = json.loads((VERSION / "source.lock.json").read_text())
# First line of each checked signature in the pinned release and annotated source.
LINES = {
    "src/lib.rs": [(109, 114), (138, 146), (155, 169), (178, 201), (224, 249),
                   (239, 265), (346, 373), (381, 409), (409, 438)],
    "src/parse.rs": [(51, 73)],
}


def check_package(package):
    for name in ("Cargo.toml", "Cargo.lock"):
        data = (ROOT / name).read_bytes()
        old = b'name = "mime-creusot"'
        if data.count(old) != 1 or data.replace(old, b'name = "mime"') != (package / name).read_bytes():
            raise ValueError(f"Unexpected {name} change")
    for path in (ROOT / "src").rglob("*"):
        if path.is_file() and path.read_bytes() != (package / path.relative_to(ROOT)).read_bytes():
            raise ValueError(f"Source differs from verified profile: {path}")
    for directory in (ROOT, package):
        files = {p.relative_to(directory).as_posix() for p in (directory / "src").rglob("*") if p.is_file()}
        if files != {*LINES, "src/str_model.rs"} or (directory / "build.rs").exists():
            raise ValueError(f"Unexpected Rust inputs under {directory}")
    if (ROOT / "why3find.json").read_bytes() != (package / "why3find.json").read_bytes():
        raise ValueError("Why3 configuration changed")
    if hashlib.sha256((package / "README.md").read_bytes()).hexdigest() != LOCK["files"]["README.md"]["sha256"]:
        raise ValueError("Unexpected release README")
    raw = (package / "proofs.toml").read_bytes()
    if raw != (CRATE / "proofs.toml").read_bytes():
        raise ValueError("Staged report does not match the publication package")
    config = tomllib.loads(raw.decode())
    if config["tool"] != {"name": "creusot", "version": "0.14.0", "target": "annotated"}:
        raise ValueError("Expected annotated APIs with Creusot 0.14.0")
    for key in ("title", "explanation", "trusted_assumptions", "limitations", "environment"):
        if not config["report"].get(key, "").strip():
            raise ValueError(f"Missing report.{key}")


def checked_body(source, first):
    lines = source.splitlines(keepends=True)
    if b"fn " not in lines[first - 1] or not lines[first - 1].endswith(b"{\n"):
        raise ValueError(f"Expected method signature at line {first}")
    # These ten short bodies each end with a closing brace indented by four spaces.
    return b"".join(lines[first - 1:lines.index(b"    }\n", first) + 1])


def check_release():
    source = VERSION / "publication/release"
    if not source.is_dir():
        source = VERSION / ".work/source"
    for name, pairs in LINES.items():
        release = (source / name).read_bytes()
        if hashlib.sha256(release).hexdigest() != LOCK["files"][name]["sha256"]:
            raise ValueError(f"Release hash mismatch for {name}")
        annotated = (CRATE / name).read_bytes()
        for original, copy in pairs:
            if checked_body(release, original) != checked_body(annotated, copy):
                raise ValueError(f"Changed release body at {name}:{original}")
    print("All ten selected function signatures and bodies match the pinned release")


def check_sessions(package, targets):
    sys.path.insert(0, str(ROOT / "scripts"))
    from verify import trees_closed, xml_closed

    check_package(package)
    verif = package / "verif"
    base = verif / "mime_rlib"
    expected = targets["claimed"]
    compiled = {base / (k + ".coma") for k in set(expected) | set(targets["unclaimed"])}
    if set(verif.rglob("*.coma")) != compiled:
        raise ValueError("Unexpected translation inventory")
    for file in ("proof.json", "why3session.xml"):
        if set(verif.rglob(file)) != {base / k / file for k in expected}:
            raise ValueError(f"Unexpected {file} inventory")
    for name, names in expected.items():
        session = base / name
        trees = json.loads((session / "proof.json").read_text())["proofs"]["Coma"]
        goals = ET.parse(session / "why3session.xml").findall("./file/theory[@name='Coma']/goal")
        if (not names or sorted(trees) != names or sorted(g.get("name") for g in goals) != names
                or not all(trees_closed(t) for t in trees.values())
                or not all(xml_closed(g) for g in goals)):
            raise ValueError(f"Missing or open proof roots in {name}")
    print(f"Checked {sum(map(len, expected.values()))} session roots in {len(expected)} modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="check restored release bodies")
    parser.add_argument("--sessions", type=Path, help="audit a staged copy with fresh Why3 sessions")
    args = parser.parse_args()
    check_package(CRATE)
    targets = json.loads((ROOT / "targets.json").read_text())
    if not targets["claimed"] or set(targets["claimed"]) & set(targets["unclaimed"]):
        raise ValueError("Invalid Creusot proof selection")
    if args.release:
        check_release()
    if args.sessions:
        check_sessions(args.sessions, targets)
    print("Creusot publication package matches the profile")


if __name__ == "__main__":
    main()
