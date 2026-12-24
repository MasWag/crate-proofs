#!/usr/bin/env python3.11
"""Verify the exact recording crate, including its eight expanded macro invocations."""
import json
from pathlib import Path
import re
import sys
import tomllib

HERE = Path(__file__).resolve().parent
PROFILE = HERE.parent
CRATE = HERE / "crate"
sys.path.insert(0, str(PROFILE / "scripts"))
import verify


def expand(text):
    # The release has one parameter in each arm and no nested macro pattern.
    head, rest = text.split("macro_rules! impl_varint {\n")
    arms, tail = rest.split("\n}\n\nimpl_varint!(usize, unsigned);")
    arms = dict(re.findall(r"    \(\$t:ty, (unsigned|signed)\) => \{\n(.*?)\n    \};", arms, re.S))
    if set(arms) != {"signed", "unsigned"}:
        raise ValueError("Unexpected macro arms")
    calls, body = ("impl_varint!(usize, unsigned);" + tail).split("// Below are the ", 1)
    expanded, count = re.subn(r"impl_varint!\(([iu](?:size|32|16|8)), (unsigned|signed)\);",
                              lambda m: arms[m[2]].replace("$t", m[1]), calls)
    if count != 8 or "$" in expanded or "impl_varint!" in expanded:
        raise ValueError("Unexpected impl_varint! expansion")
    return head + expanded + "// Below are the " + body


def check():
    receipt = json.loads((PROFILE / "evidence/summary.json").read_text())
    for filename, sha in receipt["maintained_sha256"].items():
        if verify.digest(PROFILE / filename) != sha:
            raise ValueError(f"Changed proof input {filename}")
    release = PROFILE.parent / "aeneas/upstream"
    verify.pinned.check(release, verify.read_json(PROFILE.parent / "aeneas/source.lock.json"))
    verify.check_source(PROFILE, release)
    inputs = {"Cargo.toml", "Cargo.lock", "why3find.json", "src/lib.rs", "src/spec.rs", "src/varint.rs"}
    if {p.relative_to(CRATE).as_posix() for p in CRATE.rglob("*") if p.is_file()} != inputs | {"proofs.toml"}:
        raise ValueError("Unexpected recording crate files")
    for name in inputs:
        expected = (PROFILE / name).read_bytes()
        if name == "src/varint.rs":
            expected = expand(expected.decode()).encode()
        if (CRATE / name).read_bytes() != expected:
            raise ValueError(f"Unexpected change to {name}")
    config = tomllib.loads((CRATE / "proofs.toml").read_text())
    if config["tool"] != {"name": "creusot", "version": "0.14.0", "target": "annotated"}:
        raise ValueError("Unexpected tool configuration")
    if not all(config["report"].get(key, "").strip() for key in
               ("title", "explanation", "trusted_assumptions", "limitations", "environment")):
        raise ValueError("Missing report fields")
    print("Recording crate matches the checked VarInt module with eight macro invocations expanded")


if __name__ == "__main__":
    check()
