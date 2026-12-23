#!/usr/bin/env python3.11
"""Validate the original Creusot run before recording its adapted API claims."""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import xml.etree.ElementTree as ET

PROJECT = Path(__file__).resolve().parents[1]
PROFILE = PROJECT.parents[1]
RUN = "run-l5c80sff"
ARCHIVE_SHA = "0eee72ab2a90ae6c1dc46e1955eededb10f93f072e128bda5f92a042efe2911d"
MANIFEST_SHA = "8da66e5d70dccf9fa8e963fc1a59b2ca5def890182ad708390dfde3c706ab03c"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def load(path):
    return json.loads(path.read_text())


def inventory(root):
    return {path.relative_to(root).as_posix(): digest(path)
            for path in root.rglob("*") if path.is_file()}


def restore():
    descriptor = load(PROFILE / "evidence/archive.json")
    name = f"{ARCHIVE_SHA}.tar.gz"
    require(descriptor["archive_sha256"] == ARCHIVE_SHA and descriptor["run"] == RUN
            and descriptor["file"] == name, "Archive descriptor differs from the accepted run")
    archive = Path(os.environ["BITFLAGS_PROOF_ARCHIVE_STORE"]) / name
    require(digest(archive) == ARCHIVE_SHA, "Archive digest mismatch")
    output = PROJECT / ".work/imported-creusot"
    output.mkdir(parents=True)
    with tarfile.open(archive, "r:gz") as bundle:
        for member in bundle.getmembers():
            path = Path(member.name)
            require(not path.is_absolute() and ".." not in path.parts and path.parts[0] == RUN
                    and (member.isdir() or member.isfile()), "Unexpected archive entry")
        bundle.extractall(output)
    return output / RUN


def check_snapshot(run):
    path = run / "manifest.json"
    require(digest(path) == MANIFEST_SHA, "Original manifest digest mismatch")
    manifest = load(path)
    require(manifest["success"] and manifest["inputs_unchanged"] and manifest["tools_unchanged"]
            and manifest["prover_cache"] is False and manifest["target"] == "aarch64-apple-darwin"
            and manifest["rust_toolchain"] == "nightly-2026-08-03"
            and manifest["compile_exit"] == manifest["prover_exit"] == manifest["differential_exit"] == 0
            and all(batch["exit"] == 0 for batch in manifest["prover_batches"]), "Incomplete original run")
    retained = inventory(run)
    del retained["manifest.json"]
    require(retained == manifest["retained_files"], "Retained files or digests differ")
    before = load(run / "inputs-before.json")
    require(before == load(run / "inputs-after.json"), "Original proof inputs changed")
    original = Path(manifest["workspace"])
    staged = inventory(run / "staged-input")
    require({str(original / name): value for name, value in staged.items()}
            == {name: value for name, value in before["inputs"].items()
                if Path(name).is_relative_to(original)}, "Original compiled inputs differ from retained copy")
    require(all(digest(PROJECT / name) == value for name, value in staged.items())
            and inventory(PROJECT / "src") == inventory(run / "staged-input/src"),
            "Publication Cargo or source input differs from the run")
    for name, value in before["tools"].items():
        require(digest(Path(name)) == value, f"Original model or tool input differs: {name}")
    data = Path(os.environ["CREUSOT_DATA_HOME"]).resolve()
    why3 = (data / "bin/why3").resolve()
    config = (data / "creusot_why3.conf").resolve()
    model = (data / "share/why3find/packages/creusot").resolve()
    require(all(str(item) in before["tools"] for item in
                (why3, config, model / "creusot/prelude.coma")), "Why3 is outside the original installation")
    return manifest, [why3, "-C", config, "prove", "-L", model]


def json_closed(tree):
    if not isinstance(tree, dict):
        return False
    if isinstance(tree.get("prover"), str):
        return "children" not in tree
    children = tree.get("children")
    return (isinstance(tree.get("tactic"), str) and isinstance(children, list)
            and bool(children) and all(json_closed(child) for child in children))


def xml_closed(goal):
    return goal.get("proved") == "true" and (
        any(proof.get("obsolete") != "true" and proof.find("result") is not None
            and proof.find("result").get("status") == "valid" for proof in goal.findall("proof"))
        or any(transform.get("proved") == "true" and transform.findall("goal")
               and all(xml_closed(child) for child in transform.findall("goal"))
               for transform in goal.findall("transf"))
    )


def check_targets(run, manifest, command):
    model = run / "verif/bitflags_creusot_rlib"
    generated = {path.relative_to(model).with_suffix("").as_posix(): path for path in model.rglob("*.coma")}
    expected = load(PROFILE / "targets.json")
    targets = manifest["targets"]
    require(len(generated) == 100 and generated.keys() == expected.keys() == targets.keys(),
            "Generated target inventory differs")

    def check_target(name):
        coma = generated[name]
        base = coma.with_suffix("")
        proof, xml = base / "proof.json", base / "why3session.xml"
        archived = targets[name]
        trees = load(proof)["proofs"]["Coma"]
        nodes = ET.parse(xml).findall("./file/theory[@name='Coma']/goal")
        goals = {goal.get("name"): goal for goal in nodes}
        output = subprocess.run([*command, coma], check=True, capture_output=True, text=True, timeout=45)
        actual = sorted(re.findall(r"^  goal ([^\s]+)\s+:", output.stdout, re.M))
        roots = expected[name]["expected_roots"]
        require(expected[name]["primary_root"] in roots and len(nodes) == len(goals)
                and roots == archived["roots"] == archived["valid_roots"] == sorted(trees) == sorted(goals) == actual
                and all(json_closed(trees[root]) and xml_closed(goals[root]) for root in roots)
                and archived["closed"]
                and archived["coma_sha256"] == digest(coma)
                and archived["proof_json_sha256"] == digest(proof)
                and archived["proof_session_sha256"] == digest(xml),
                f"Missing or inconsistent closed root in {name}")
        return len(roots)

    with ThreadPoolExecutor(max_workers=4) as jobs:
        total = sum(jobs.map(check_target, generated))
    require(total == manifest["closed_root_count"] == 232, "Closed root count differs")


if __name__ == "__main__":
    run = restore()
    manifest, command = check_snapshot(run)
    check_targets(run, manifest, command)
    print(f"Reaudited original Creusot 0.14.0 {RUN}: 100 targets and 232 closed roots.")
