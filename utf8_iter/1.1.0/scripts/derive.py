#!/usr/bin/env python3
"""Derive and check the extraction-only source transformations."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[1] / "scripts"))
from aeneas_management import source

ADAPTATIONS = ROOT / "verification" / "adaptations"
WORK = ROOT / ".work"
RELEASE = WORK / "source"
DESTINATION = WORK / "adapted"
DISCRIMINANT = re.compile(r"(?P<name>\w+) = (?P<value>0x[0-9a-f]+)")
BYTE_ENUM = re.compile(r"pub enum (\w+) \{\n((?:    \w+ = 0x[0-9a-f]+,\n)+)\}")


def derive_byte_enums(path):
    code = path.read_text()
    transmute = "unsafe { core::mem::transmute($type_specific_ident) }"
    if code.count(transmute) != 1:
        raise ValueError("Unexpected byte_methods! constructor")
    code = code.replace(transmute, "Self::from_discriminant($type_specific_ident)")
    byte_enums = BYTE_ENUM.findall(code)
    if len(byte_enums) != 7:
        raise ValueError("Unexpected UTF-8 byte enum inventory")
    for name, body in byte_enums:
        variants = DISCRIMINANT.findall(body)
        if len({int(value, 16) for _, value in variants}) != len(variants):
            raise ValueError(f"Non-unique discriminant for {name}")
        arms = "".join(f"            {value} => Self::{variant},\n" for variant, value in variants)
        prefix = f"impl {name} {{\n"
        if code.count(prefix) != 1:
            raise ValueError(f"Unexpected impl for {name}")
        method = (
            "    const fn from_discriminant(byte: u8) -> Self {\n"
            "        match byte {\n"
            + arms
            + '            _ => panic!("invalid discriminant"),\n'
            + "        }\n    }\n\n"
        )
        code = code.replace(prefix, prefix + method)
    path.write_text(code)


def derive(destination):
    pinned_release = json.loads((ROOT / "source.lock.json").read_text())
    source.check(RELEASE, pinned_release)
    registry = json.loads((ROOT / "verification" / "registry-releases.json").read_text())
    dependency, = (item["entry"] for item in registry if item["entry"]["name"] == "utf_types")
    locked_dependency = json.loads((ADAPTATIONS / "utf_types.source.lock.json").read_text())
    source.validate_lock(locked_dependency)
    if dependency["cksum"] != locked_dependency["sha256"] or dependency["vers"] != locked_dependency["version"]:
        raise ValueError("Dependency source lock differs from the registry index entry")
    prefix = f"utf_types-{locked_dependency['version']}"
    candidates = list((WORK / "cargo-home" / "registry" / "cache").glob(f"*/{prefix}.crate"))
    archive, = (path for path in candidates if source.digest(path) == dependency["cksum"])

    shutil.copytree(RELEASE / "src", destination / "src")
    manifest = (RELEASE / "Cargo.toml").read_text()
    manifest += (ADAPTATIONS / "Cargo.toml.append").read_text()
    (destination / "Cargo.toml").write_text(manifest)
    shutil.copyfile(ADAPTATIONS / "Cargo.lock", destination / "Cargo.lock")
    for patch in ("handler-slices.patch", "constructor-names.patch", "size-hint.patch"):
        subprocess.run(
            ["patch", "-p1", "--fuzz=0", "-i", str(ADAPTATIONS / patch)],
            cwd=destination, check=True,
        )
    dependency_dir = destination / "utf_types"
    dependency_dir.mkdir()
    source.extract_archive(archive, dependency_dir, prefix)
    source.check(dependency_dir, locked_dependency)
    derive_byte_enums(dependency_dir / "src" / "utf8.rs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="derive-", dir=WORK) as temporary:
        derived = Path(temporary) / "source"
        derived.mkdir()
        derive(derived)
        expected = source.inventory(derived)
        if DESTINATION.exists():
            if source.inventory(DESTINATION) != expected:
                raise ValueError("Derived extraction workspace differs from pinned transformations")
        elif args.check:
            raise ValueError("Derived extraction workspace is missing")
        else:
            derived.rename(DESTINATION)
        print(f"Derived extraction workspace checked ({len(expected)} files)")


if __name__ == "__main__":
    main()
