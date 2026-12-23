#!/usr/bin/env python3.11
"""Check publication inputs, optionally including release bodies and fresh proof sessions."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import tomllib
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CRATE = HERE / "crate"
INPUTS = ("Cargo.toml", "Cargo.lock", "why3find.json", "src/lib.rs")


def check_package(package):
    for name in INPUTS:
        if (package / name).read_bytes() != (ROOT / name).read_bytes():
            raise ValueError(f"{package / name} differs from the verification profile")
    sources = {p.relative_to(package).as_posix() for p in (package / "src").rglob("*") if p.is_file()}
    if sources != {"src/lib.rs"} or (package / "build.rs").exists():
        raise ValueError(f"Unexpected Rust inputs under {package}")
    if (package / "proofs.toml").read_bytes() != (CRATE / "proofs.toml").read_bytes():
        raise ValueError("Staged report differs from publication/crate/proofs.toml")
    cfg = tomllib.loads((package / "proofs.toml").read_text())
    for key in ("title", "explanation", "trusted_assumptions", "limitations", "environment"):
        if not cfg.get("report", {}).get(key, "").strip():
            raise ValueError(f"Missing report.{key}")
    if cfg["tool"] != {"name": "creusot", "version": "0.14.0", "target": "annotated"}:
        raise ValueError("Expected Creusot 0.14.0 with the annotated API selection")


def check_release():
    version = ROOT.parent
    lock = json.loads((version / "source.lock.json").read_text())
    release = (version / ".work/source/src/lib.rs").read_bytes()
    if hashlib.sha256(release).hexdigest() != lock["files"]["src/lib.rs"]["sha256"]:
        raise ValueError("Release source differs from source.lock.json")
    fork = (CRATE / "src/lib.rs").read_bytes()
    # The declarations and closing braces have the same indentation in both copies.
    for signature in (b"    fn default() -> Self {", b"    pub fn new() -> Specification {"):
        start = fork.index(signature)
        end = fork.index(b"\n    }\n", start) + len(b"\n    }\n")
        if release.count(fork[start:end]) != 1:
            raise ValueError(f"Constructor differs from the release: {signature!r}")
    print("Both handwritten constructors match the pinned release")


def check_sessions(package):
    sys.path.insert(0, str(ROOT / "scripts"))
    from verify import trees_closed, xml_closed

    check_package(package)
    expected = json.loads((ROOT / "targets.json").read_text())
    generated = package / "verif/data_encoding_rlib"
    for suffix in (".coma", "/proof.json", "/why3session.xml"):
        files = set((package / "verif").rglob("*" + suffix.split("/")[-1]))
        if not expected or files != {generated / (key + suffix) for key in expected}:
            raise ValueError(f"Unexpected {suffix} inventory")
    for name, names in expected.items():
        session = generated / name
        trees = json.loads((session / "proof.json").read_text())["proofs"]["Coma"]
        goals = ET.parse(session / "why3session.xml").findall("./file/theory[@name='Coma']/goal")
        if (not names or sorted(trees) != names or sorted(g.get("name") for g in goals) != names
                or not all(trees_closed(tree) for tree in trees.values())
                or not all(xml_closed(goal) for goal in goals)):
            raise ValueError(f"Missing or open proof roots in {name}")
    print(f"Checked {sum(map(len, expected.values()))} session roots in {len(expected)} modules")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--release", action="store_true", help="check the restored release constructors")
    parser.add_argument("--sessions", type=Path, help="audit a staged package after cargo creusot --why3session")
    args = parser.parse_args()
    check_package(CRATE)
    if args.release:
        check_release()
    if args.sessions:
        check_sessions(args.sessions)
    print("creusot publication package: ok")


if __name__ == "__main__":
    main()
