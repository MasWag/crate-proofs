#!/usr/bin/env python3.11
"""Audit and import the pinned complete Creusot run for this detached recording."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import re
import xml.etree.ElementTree as ET

PROJECT = Path(__file__).resolve().parents[1]
PROFILE = PROJECT.parents[1]
REPO = PROJECT.parents[4]
ARCHIVE_SHA = "641e48e4b84171c435dd9a383aac25217b40a43cae7e7959e1103982409e50ba"
MANIFEST_SHA = "1a0d540b9a077faf61d4d71a4a2ccded651adae57344cc787ad4068ef247b730"
INPUTS_SHA = "a6ad65c93fc29eaba68bbcac5b23b2e84772bb0f0b7966251c078650e04ae7b2"
UCD_SHA = "09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9"
sys.path.insert(0, str(PROFILE / "scripts"))
from verify import session_json_closed, session_xml_closed


def require(condition, explanation):
    if not condition:
        raise ValueError(explanation)


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def load(path):
    return json.loads(path.read_text())


def inventory(path):
    return {file.relative_to(path).as_posix(): digest(file)
            for file in path.rglob("*") if file.is_file()}


def verify_inputs(imported, receipt):
    before = imported / "inputs-before.json"
    after = imported / "inputs-after.json"
    require(digest(before) == digest(after) == INPUTS_SHA, "Original input audit hashes differ")
    original_workspace = Path(receipt["workspace"])
    inputs = load(before)["inputs"]
    origin = None
    for name in inputs:
        original = Path(name)
        if original.as_posix().endswith("/unicode-ident/1.0.27/creusot/targets.json"):
            origin = original.parents[3]
    require(origin is not None, "Original repository prefix is missing")
    staged = imported / "staged-input"
    materialized = inventory(PROJECT / "src")
    require(materialized == inventory(staged / "src"), "Publication Rust source differs from audited source")
    for relative in ("Cargo.toml", "Cargo.lock", "why3find.json", "examples/native_xid.rs"):
        require(digest(PROJECT / relative) == digest(staged / relative), f"Cargo input changed: {relative}")
    for original_path, expected in inputs.items():
        original = Path(original_path)
        if original.is_relative_to(original_workspace):
            actual = staged / original.relative_to(original_workspace)
        elif original.is_relative_to(origin):
            relative = original.relative_to(origin)
            if relative.as_posix() == "unicode-ident/1.0.27/.work/unicode-reference/DerivedCoreProperties.txt":
                require(expected == UCD_SHA, "Pinned Unicode input identity differs")
                continue
            actual = REPO / relative
        else:
            raise ValueError(f"Unclassified proof input: {original}")
        require(digest(actual) == expected, f"Proof input differs from accepted run: {actual}")


def verify_original_tools(imported):
    snapshot = load(imported / "inputs-before.json")
    paths = snapshot["tools"]
    for name, expected in paths.items():
        path = Path(name)
        require(digest(path) == expected, f"Original proof tool input changed: {path}")
    data = Path(os.environ["CREUSOT_DATA_HOME"]).resolve()
    why3 = (data / "bin/why3").resolve()
    config = (data / "creusot_why3.conf").resolve()
    model = (data / "share/why3find/packages/creusot").resolve()
    require(str(why3) in paths and str(config) in paths
            and str(model / "creusot/prelude.coma") in paths, "Unpinned Why3 installation")
    return [why3, "-C", config, "prove", "-L", model]


def reconstruct(command, root, name):
    path = (root / name).with_suffix(".coma")
    result = subprocess.run([*command, path], capture_output=True, text=True, check=True, timeout=30)
    return sorted(re.findall(r"^  goal ([^\s]+)\s+:", result.stdout, re.M))


def verify_goals(imported, receipt, why3):
    expected = load(PROFILE / "targets.json")
    targets = receipt["targets"]
    require(receipt["success"] is True and receipt["target"] == "aarch64-apple-darwin"
            and receipt["rust_toolchain"] == "nightly-2026-08-03"
            and receipt["inputs_unchanged"] and receipt["tools_unchanged"]
            and receipt["prover_cache"] is False
            and all(receipt[k] == 0 for k in ("compile_exit", "prover_exit", "native_exit", "differential_exit")),
            "Original run was not an accepted fresh proof")
    generated = imported / "verif/unicode_ident_rlib"
    require(len(expected) == 856 and set(targets) == set(expected) ==
            {p.relative_to(generated).with_suffix("").as_posix() for p in generated.rglob("*.coma")},
            "Generated target inventory changed")
    with ThreadPoolExecutor(max_workers=4) as jobs:
        reconstructed = dict(zip(targets, jobs.map(lambda name: reconstruct(why3, generated, name), targets)))
    count = 0
    for name, item in targets.items():
        base = generated / name
        proof = base / "proof.json"
        session = base / "why3session.xml"
        require(item["coma_sha256"] == digest(base.with_suffix(".coma"))
                and item["proof_json_sha256"] == digest(proof)
                and item["proof_session_sha256"] == digest(session), f"Proof bytes differ: {name}")
        trees = load(proof)["proofs"]["Coma"]
        roots = item["roots"]
        xml_nodes = ET.parse(session).findall("./file/theory[@name='Coma']/goal")
        xml = {g.get("name"): g for g in xml_nodes}
        body = item["actual_body_root"]
        require(item["closed"] and item["scope"] == expected[name]["scope"]
                and item["body_roots"] == expected[name]["body_roots"]
                and body in expected[name]["body_roots"] and body in roots
                and len(xml) == len(xml_nodes) and roots == item["valid_roots"] ==
                sorted(trees) == sorted(xml) == reconstructed[name]
                and all(session_json_closed(trees[g]) and session_xml_closed(xml[g]) for g in roots),
                f"Open or inconsistent proof tree: {name}")
        count += len(roots)
    require(count == receipt["closed_root_count"] == 1280, "Root total differs from accepted audit")


def main():
    store = Path(os.environ["UNICODE_IDENT_PROOF_ARCHIVE_STORE"])
    descriptor = PROFILE / "evidence/archive.json"
    require(load(descriptor)["sha256"] == ARCHIVE_SHA, "Unrecognized Creusot archive")
    output = PROJECT / ".work/imported-creusot"
    output.parent.mkdir(exist_ok=True)
    subprocess.run([sys.executable, REPO / "scripts/aeneas_evidence.py", "restore",
                    descriptor, "--store", store, "--destination", output], check=True)
    manifest = output / "manifest.json"
    require(digest(manifest) == MANIFEST_SHA, "Original audit manifest differs")
    receipt = load(manifest)
    verify_inputs(output, receipt)
    verify_goals(output, receipt, verify_original_tools(output))
    print("Reaudited archived Creusot 0.14.0 proof run run-mlfvyk5s (856 targets, 1280 roots).")


if __name__ == "__main__":
    main()
