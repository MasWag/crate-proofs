#!/usr/bin/env python3.11
"""Check a retained proof bundle independently of the proof runner."""
import argparse
import json
from pathlib import Path
import xml.etree.ElementTree as ET

from verify import ROOT, digest, files, session_json_closed, session_xml_closed


def audit(run):
    manifest_path = run / "manifest.json"
    manifest = json.loads(manifest_path.read_text())
    if not (manifest["success"] and not manifest["prover_cache"]
            and manifest["inputs_unchanged"] and manifest["tools_unchanged"]
            and manifest["compile_exit"] == manifest["prover_exit"] == manifest["differential_exit"] == 0
            and all(batch["exit"] == 0 for batch in manifest["prover_batches"])):
        raise ValueError("The run is missing a successful fresh proof or native stage")

    retained = {
        path.relative_to(run).as_posix(): digest(path)
        for path in files(run) - {manifest_path}
    }
    if retained != manifest["retained_files"]:
        raise ValueError("Retained file inventory or hash mismatch")
    before = json.loads((run / "inputs-before.json").read_text())
    if before != json.loads((run / "inputs-after.json").read_text()):
        raise ValueError("Original inputs or tools changed")

    staged = run / "staged-input"
    recorded = Path(manifest["workspace"])
    current_staged = {str(recorded / path.relative_to(staged)): digest(path) for path in files(staged)}
    expected_staged = {path: sha256 for path, sha256 in before["inputs"].items() if Path(path).is_relative_to(recorded)}
    if current_staged != expected_staged:
        raise ValueError("Compiled input differs from the retained copy")

    current = json.loads((ROOT / "targets.json").read_text())
    model = run / "verif/bitflags_creusot_rlib"
    generated = {path.relative_to(model).with_suffix("").as_posix(): path for path in model.rglob("*.coma")}
    if generated.keys() != current.keys() or generated.keys() != manifest["targets"].keys():
        raise ValueError("Unexpected generated target inventory")
    total = 0
    for name, coma in generated.items():
        session = coma.with_suffix("")
        proof_path, xml_path = session / "proof.json", session / "why3session.xml"
        proof = json.loads(proof_path.read_text())["proofs"]["Coma"]
        goals = {goal.get("name"): goal for goal in ET.parse(xml_path).findall(
            "./file/theory[@name='Coma']/goal")}
        expected = current[name]
        entry = manifest["targets"][name]
        roots = expected["expected_roots"]
        if not (expected["primary_root"] in roots and roots == entry["roots"] == entry["valid_roots"]
                == sorted(proof) == sorted(goals)
                and all(session_json_closed(proof[root]) and session_xml_closed(goals[root]) for root in roots)
                and entry["closed"]
                and entry["coma_sha256"] == digest(coma)
                and entry["proof_json_sha256"] == digest(proof_path)
                and entry["proof_session_sha256"] == digest(xml_path)):
            raise ValueError(f"Invalid or missing obligation in {name}")
        total += len(roots)
    if total != manifest["closed_root_count"]:
        raise ValueError("Closed root count mismatch")
    print(f"Audited {len(generated)} targets and {total} valid Why3 roots.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    audit(parser.parse_args().run.resolve())
