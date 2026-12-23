#!/usr/bin/env python3.11
"""Audit a retained local utf8-iter Creusot run without replaying SMT proofs."""

import argparse
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

from verify import ROOT, digest, files, read_json, trees_closed, xml_closed


def check(condition, message):
    if not condition:
        raise ValueError(message)


def audit(run):
    result = read_json(run / "result.json")
    before = read_json(run / "inputs-before.json")
    after = read_json(run / "inputs-after.json")
    expected = read_json(ROOT / "targets.json")
    check(result["status"] == "proved" and result["inputs_unchanged"] and before == after,
          "The run did not complete on unchanged inputs")
    check(not any(result[name] for name in
                  ("compile_exit", "prove_exit")),
          "One or more stages failed")
    check(result["prover_cache"] is False, "Prover cache was enabled")

    staged = Path((run / "workspace-path.txt").read_text().strip())
    retained = run / "workspace-inputs"
    input_digests = before["inputs"]
    staged_input_digests = {Path(name).relative_to(staged).as_posix(): value
                            for name, value in input_digests.items()
                            if Path(name).is_relative_to(staged)}
    observed_retained = {path.relative_to(retained).as_posix(): digest(path) for path in files(retained)}
    check(staged_input_digests and observed_retained == staged_input_digests,
          "Retained workspace inputs differ from the original staged files")
    for name, sha256 in input_digests.items():
        path = Path(name)
        if not path.is_relative_to(staged):
            check(path.is_file() and digest(path) == sha256, f"Input changed or missing: {path}")

    for name, sha256 in before["tools"].items():
        path = Path(name)
        check(path.is_file() and digest(path) == sha256, f"Tool changed or missing: {path}")

    generated = {path.relative_to(run).as_posix(): digest(path) for path in files(run / "verif")}
    check(generated and generated == result["generated_sha256"], "Generated inventory differs")
    generated_root = run / "verif/utf8_iter_creusot_rlib"
    coma_files = {path.relative_to(generated_root).with_suffix("").as_posix()
                  for path in generated_root.rglob("*.coma")}
    check(coma_files == expected.keys() == result["targets"].keys(), "Target inventory differs")
    check(result["native_status"] == "passed" and result["native_test_exit"] == 0,
          "Native differential test did not pass")
    check(digest(run / "native-tests.log") == result["native_log_sha256"],
          "Native differential log changed")
    count = 0
    for name, entry in expected.items():
        observed = result["targets"][name]
        roots = entry["expected_roots"]
        check(observed["closed"] and entry["primary_root"] in roots
              and roots == observed["roots"] == observed["valid_roots"],
              f"Missing body or unresolved root: {name}")
        session = generated_root / name
        why3 = result["why3"]
        data = subprocess.run(
            [why3["why3"], "-C", why3["why3-config"], "prove", "-L", result["model_dir"],
             str(session.with_suffix(".coma"))],
            check=True, capture_output=True, text=True,
        ).stdout
        check(roots == sorted(re.findall(r"^\s*goal ([^\s]+)\s+:", data, re.M)),
              f"Generated Coma roots differ: {name}")
        trees = read_json(session / "proof.json")["proofs"]["Coma"]
        xml = {goal.get("name"): goal for goal in ET.parse(session / "why3session.xml").findall(
            "./file/theory[@name='Coma']/goal")}
        check(roots == sorted(trees) == sorted(xml)
              and all(trees_closed(trees[root]) and xml_closed(xml[root]) for root in roots),
              f"Invalid proof tree or session root: {name}")
        count += len(roots)
    check(count == result["root_count"] == result["closed_root_count"] and count > 0,
          "Root count differs")
    print(f"Separate native differential status: {result['native_status']}")
    print(f"Audited {count} closed root goals across {len(expected)} files")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    args = parser.parse_args()
    try:
        audit(args.run.resolve())
    except (ValueError, OSError, KeyError, subprocess.SubprocessError, ET.ParseError) as failure:
        sys.exit(str(failure))
