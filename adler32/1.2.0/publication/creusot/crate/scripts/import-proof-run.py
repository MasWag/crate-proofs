#!/usr/bin/env python3.11
"""Audit the accepted Creusot reader proof archive without replaying SMT."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import xml.etree.ElementTree as ET

PACKAGE = Path(__file__).resolve().parents[1]
RUN = "run-1oh0yy6e"
ARCHIVE_SHA = "0021040fbe35c390da0827113612bf81d9effcdde50ebd18cf4faa34509bf514"
RESULT_SHA = "9b036e23e82e733b6f6fcc07505812d3fb9c3a7ede6a50f75db9c5e27d1793aa"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def load(path):
    return json.loads(path.read_text())


def inventory(root):
    return {path.relative_to(root).as_posix(): digest(path)
            for path in root.rglob("*") if path.is_file()}


def restore():
    name = f"{ARCHIVE_SHA}.tar.gz"
    archive = Path(os.environ["ADLER32_PROOF_ARCHIVE_STORE"]) / name
    require(digest(archive) == ARCHIVE_SHA, "Archive digest mismatch")
    output = PACKAGE / ".work/imported-creusot"
    output.mkdir(parents=True)
    with tarfile.open(archive, "r:gz") as bundle:
        members = bundle.getmembers()
        names = [member.name for member in members]
        require(len(names) == len(set(names)), "Duplicate archive entry")
        for member in members:
            path = Path(member.name)
            require(bool(path.parts) and not path.is_absolute() and ".." not in path.parts
                    and path.parts[0] == RUN and (member.isdir() or member.isfile()),
                    "Unexpected archive entry")
        bundle.extractall(output, members=members)
    return output / RUN


def snapshot(run):
    path = run / "result.json"
    require(digest(path) == RESULT_SHA, "Original result digest mismatch")
    result = load(path)
    require(result["status"] == "proved" and result["inputs_unchanged"]
            and result["prover_cache"] is False and result["target"] == "aarch64-apple-darwin"
            and result["compile_exit"] == result["prove_exit"] == result["native_release_compile_exit"]
            == result["native_test_exit"] == 0, "Incomplete original run")
    before = load(run / "inputs-before.json")
    require(before == load(run / "inputs-after.json"), "Original proof inputs changed")
    staged = Path((run / "workspace-path.txt").read_text().strip())
    retained = inventory(run / "workspace-inputs")
    expected = {Path(name).relative_to(staged).as_posix(): value
                for name, value in before["inputs"].items() if Path(name).is_relative_to(staged)}
    require(retained and retained == expected, "Retained inputs differ from staged inputs")
    require(all(digest(PACKAGE / name) == value for name, value in retained.items())
            and inventory(PACKAGE / "src") == inventory(run / "workspace-inputs/src"),
            "Publication inputs differ from the compiled inputs")
    generated = {f"verif/{name}": sha for name, sha in inventory(run / "verif").items()}
    require(generated and generated == result["generated_sha256"], "Generated inventory differs")

    for name, value in before["tools"].items():
        require(digest(Path(name)) == value, f"Original model or tool input differs: {name}")
    data = Path(os.environ["CREUSOT_DATA_HOME"]).resolve()
    why3 = (data / "bin/why3").resolve()
    config = (data / "creusot_why3.conf").resolve()
    models = (data / "share/why3find/packages/creusot").resolve()
    require(all(str(path) in before["tools"] for path in (why3, config, models / "creusot/prelude.coma")),
            "Why3 or its models differ from the original installation")
    return result, [why3, "-C", config, "prove", "-L", models]


def json_closed(tree):
    if isinstance(tree.get("prover"), str):
        return "children" not in tree
    return isinstance(tree.get("tactic"), str) and bool(tree.get("children")) and all(
        json_closed(child) for child in tree["children"])


def xml_closed(goal):
    if goal.get("proved") != "true":
        return False
    return (
        any(proof.get("obsolete") != "true" and (result := proof.find("result")) is not None
            and result.get("status") == "valid" for proof in goal.findall("proof"))
        or any(transform.get("proved") == "true" and (children := transform.findall("goal"))
               and all(xml_closed(child) for child in children)
               for transform in goal.findall("transf"))
    )


def audit_targets(run, result, command):
    model = run / "verif/adler32_reader_creusot_rlib"
    generated = {path.relative_to(model).with_suffix("").as_posix(): path for path in model.rglob("*.coma")}
    expected = load(PACKAGE / "targets.json")
    require(len(generated) == 24 and generated.keys() == expected.keys() == result["targets"].keys(),
            "Generated target inventory differs")

    def audit_target(name):
        coma = generated[name]
        session = coma.with_suffix("")
        trees = load(session / "proof.json")["proofs"]["Coma"]
        nodes = ET.parse(session / "why3session.xml").findall("./file/theory[@name='Coma']/goal")
        goals = {node.get("name"): node for node in nodes}
        archived = result["targets"][name]
        why = subprocess.run([*command, coma], check=True, capture_output=True, text=True, timeout=45).stdout
        actual = sorted(re.findall(r"^\s*goal ([^\s]+)\s+:", why, re.M))
        roots = expected[name]["expected_roots"]
        require(archived["closed"] and expected[name]["primary_root"] in roots and len(nodes) == len(goals)
                and roots == archived["roots"] == archived["valid_roots"] == sorted(trees) == sorted(goals) == actual
                and all(json_closed(trees[root]) and xml_closed(goals[root]) for root in roots),
                f"Missing or inconsistent closed root in {name}")
        return len(roots)

    with ThreadPoolExecutor(max_workers=4) as jobs:
        count = sum(jobs.map(audit_target, generated))
    require(count == result["root_count"] == result["closed_root_count"] == 51, "Root count differs")


if __name__ == "__main__":
    run = restore()
    result, command = snapshot(run)
    audit_targets(run, result, command)
    print(f"Reaudited original Creusot 0.14.0 {RUN}: 24 targets and 51 closed roots.")
