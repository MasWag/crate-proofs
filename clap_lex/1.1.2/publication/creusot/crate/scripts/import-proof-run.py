#!/usr/bin/env python3.11
"""Restore and audit run-lyykle4x without replaying its SMT proofs."""

from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

PACKAGE = Path(__file__).resolve().parents[1]
PUBLICATION = PACKAGE.parents[1]
VERSION = PUBLICATION.parent
CREUSOT = VERSION / "creusot"
REPOSITORY = VERSION.parents[1]
RUN = "run-lyykle4x"
ARCHIVE_SHA = "795cd8270c6096ab033a1c0e7faaa80894d6bdfb18fbbd18eb85ebdf0b434c4b"
GENERATED = "verif/clap_lex_rlib"

sys.path[:0] = [str(REPOSITORY / "scripts"), str(CREUSOT / "scripts")]

from aeneas_evidence import restore
from verify import digest, files, read_json, trees_closed, xml_closed


def check(condition, message):
    if not condition:
        raise ValueError(message)


def inventory(directory):
    return {path.relative_to(directory).as_posix(): digest(path) for path in files(directory)}


def audit(run):
    result = read_json(run / "result.json")
    before = read_json(run / "inputs-before.json")
    after = read_json(run / "inputs-after.json")
    summary = read_json(CREUSOT / "evidence/summary.json")
    check(summary["run"] == RUN, "Unexpected maintained summary")
    check(summary["archive_sha256"] == ARCHIVE_SHA
          and digest(run / "result.json") == summary["result_sha256"],
          "The archived result does not match the maintained summary")
    for name, sha256 in summary["logs_and_fingerprints_sha256"].items():
        check(digest(run / name) == sha256, f"Archived file differs from the summary: {name}")
    check(result["status"] == "proved" and result["inputs_unchanged"] and before == after,
          "The run did not complete on unchanged inputs")
    check(result["target"] == "aarch64-apple-darwin"
          and result["compile_exit"] == result["prove_exit"] == 0
          and result["prover_cache"] is False, "Unexpected proof configuration or failed stage")

    original = Path((run / "workspace-path.txt").read_text().strip())
    inputs = before["inputs"]
    staged = {Path(name).relative_to(original).as_posix(): sha256 for name, sha256 in inputs.items()
              if Path(name).is_relative_to(original)}
    check(staged and staged == inventory(run / "workspace-inputs"),
          "Retained inputs differ from the compiled workspace")
    for name, sha256 in staged.items():
        check(digest(PACKAGE / name) == sha256, f"Publication package differs: {name}")
    for name, sha256 in summary["source_files_sha256"].items():
        check(digest(CREUSOT / name) == sha256, f"Maintained Creusot input differs: {name}")
    for name, sha256 in before["tools"].items():
        check(digest(Path(name)) == sha256, f"Tool or model changed: {name}")

    generated = {path.relative_to(run).as_posix(): digest(path) for path in files(run / "verif")}
    check(generated == result["generated_sha256"], "Generated artifacts differ from the run inventory")
    expected = read_json(CREUSOT / "targets.json")
    generated_root = run / GENERATED
    coma_files = set((run / "verif").rglob("*.coma"))
    check(summary["targets"] == expected and coma_files == {(generated_root / name).with_suffix(".coma") for name in expected}
          and expected.keys() == result["targets"].keys() and len(expected) == 76,
          "Unexpected generated target inventory")

    why3 = result["why3"]
    count = 0
    for name, roots in expected.items():
        observed = result["targets"][name]
        check(roots and observed["closed"] and
              roots == observed["expected_roots"] == observed["roots"] == observed["valid_roots"],
              f"Missing or unresolved root: {name}")
        session = generated_root / name
        output = subprocess.run(
            [why3["why3"], "-C", why3["why3-config"], "prove", "-L", result["model_dir"],
             str(session.with_suffix(".coma"))],
            check=True, capture_output=True, text=True,
        ).stdout
        check(roots == sorted(re.findall(r"^\s*goal ([^\s]+)\s+:", output, re.M)),
              f"Unexpected Coma roots: {name}")
        trees = read_json(session / "proof.json")["proofs"]["Coma"]
        goals = ET.parse(session / "why3session.xml").findall("./file/theory[@name='Coma']/goal")
        xml = {goal.get("name"): goal for goal in goals}
        check(len(goals) == len(xml) and roots == sorted(trees) == sorted(xml)
              and all(trees_closed(trees[root]) and xml_closed(xml[root]) for root in roots),
              f"Invalid proof tree or Why3 session: {name}")
        count += len(roots)
    check(count == result["root_count"] == result["closed_root_count"] == 222, "Root count differs")
    check(result["native_status"] == "passed" and result["native_test_exit"] == 0
          and digest(run / "native-tests.log") == result["native_log_sha256"],
          "Separate native test evidence differs")
    print(f"Audited {count} closed Creusot root goals across {len(expected)} Coma modules")


def main():
    evidence = PUBLICATION / "evidence"
    descriptor = read_json(evidence / "creusot-archive.json")
    check(descriptor["sha256"] == ARCHIVE_SHA, "Unrecognized Creusot archive")
    run = PACKAGE / ".work/imported-creusot" / RUN
    restore(descriptor, evidence, run)
    audit(run)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, subprocess.SubprocessError, ET.ParseError) as failure:
        sys.exit(str(failure))
