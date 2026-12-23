#!/usr/bin/env python3.11
"""Reconstruct and audit closed Why3find roots for a pinned Creusot 0.13 archive."""
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile
from types import SimpleNamespace

REPO = Path(__file__).resolve().parents[4]
audit_tools = runpy.run_path(str(REPO / "scripts/audit-proof-evidence.py"))
read_json = audit_tools["read_json"]
require = audit_tools["require"]
sha = audit_tools["sha"]
audit_session = audit_tools["audit_session"]
target_path = audit_tools["target_path"]

WORKSPACE = "/Users/keiichiw/workspace/crate-proofs/"
CREUSOT_LIBRARIES = {
    "float.coma": "c05148aafd64fd532c654a118a725e6f5118366f92826e4c20796edfad3fffcc",
    "int.coma": "a6f2addb613a8f563400e4fd68b8ceef4e02920388b487521724561b28c08b02",
    "prelude.coma": "7d72861f6c685d21ea0a530a50856b88853596d9c80cedcea22e3084a327bdf4",
    "slice.coma": "987b19170f1038c05ae5b801355ca616e8e4a8e452562acd0ed6ae0d94ff1e17",
}


def check_hash(path, expected):
    require(sha(path) == expected, f"Hash mismatch: {path}")


def check_sources(version, inputs):
    source_root = version / "crate/src"
    source_paths = {p.relative_to(version).as_posix() for p in source_root.rglob("*.rs")}
    recorded = {p for p in inputs if p.startswith("crate/src/") and p.endswith(".rs")}
    require(source_paths and source_paths == recorded, f"Rust source inventory mismatch: {version}")
    required = {"crate/Cargo.toml", "scripts/why3.conf", "why3find.json"}
    required.update(["Cargo.toml", "Cargo.lock"] if (version / "Cargo.toml").exists()
                    else ["crate/Cargo.lock"])
    require(required <= inputs.keys(), f"Manifest/configuration fingerprint missing: {version}")
    for name in recorded | required:
        check_hash(version / name, inputs[name])


def check_registry(inputs):
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    installed = set()
    for name, expected in inputs.items():
        if "/cargo/registry/src/" not in name:
            continue
        _, package, file = name.split("/cargo/registry/src/", 1)[1].split("/", 2)
        # The local registry cache may use a different index-directory hash.
        candidates = sorted((cargo_home / "registry/src").glob(f"*/{package}/{file}"))
        require(any(p.is_file() and sha(p) == expected for p in candidates),
                f"Registry model/input missing or changed: {package}/{file}")
        installed.add(package)
    return sorted(installed)


def check_prelude(inputs, library):
    expected = {
        Path(name).name: digest for name, digest in inputs.items()
        if "/packages/creusot/creusot/" in name
    }
    if expected:
        require(expected == CREUSOT_LIBRARIES, "Unexpected original Creusot prelude inventory")
    model_paths = set((library / "creusot").iterdir())
    require(model_paths == {library / "creusot" / name for name in CREUSOT_LIBRARIES},
            "Unexpected root-reconstruction prelude inventory")
    for name, digest in CREUSOT_LIBRARIES.items():
        check_hash(library / "creusot" / name, digest)


def audit(version, args, active):
    pin = read_json(version / "publication/archive.json")
    run = target_path(pin["run"])
    require(len(run.parts) == 1 and version not in active, "Invalid archive run or dependency cycle")
    base = version / "verification/evidence" / run
    manifest = base / "manifest.json"
    check_hash(manifest, pin["manifest_sha256"])
    proof = read_json(manifest)
    require(proof["cache"] is False and proof["total_session_goals"] == pin["closed_roots"],
            "Unexpected manifest verdict")
    inputs = proof["inputs_sha256"]
    check_sources(version, inputs)
    if "tools_sha256" in proof:
        for filename in ("inputs-before.json", "inputs-after.json"):
            snapshot = read_json(base / filename)
            require(snapshot["inputs_sha256"] == inputs
                    and snapshot["tools_sha256"] == proof["tools_sha256"],
                    f"Original input/tool snapshot mismatch: {filename}")
    check_prelude(inputs, args.why3_library[0])
    registry = check_registry(inputs)

    dependency = proof.get("dependency_manifest")
    if dependency:
        require(dependency.startswith(WORKSPACE), "Unrecognized original dependency root")
        relative = target_path(dependency.removeprefix(WORKSPACE))
        dependency_manifest = REPO / relative
        check_hash(dependency_manifest, proof["dependency_manifest_sha256"])
        dependency_version = dependency_manifest.parents[3]
        result = audit(dependency_version, args, active | {version})
        require(result["manifest_sha256"] == proof["dependency_manifest_sha256"],
                "Dependency selected a different archive")
        for name in read_json(dependency_manifest)["inputs_sha256"]:
            if name.startswith("crate/src/") or name == "crate/Cargo.toml":
                original = WORKSPACE + (dependency_version / name).relative_to(REPO).as_posix()
                require(original in inputs, f"Dependency proof input missing: {original}")
                check_hash(dependency_version / name, inputs[original])

    logs = dict(proof.get("log_sha256", {})) | pin.get("additional_log_sha256", {})
    if "versions_sha256" in proof:
        logs["versions.txt"] = proof["versions_sha256"]
    require({"compile.log", "prove.log", "versions.txt"} <= logs.keys(), "Original logs not pinned")
    for name, digest in logs.items():
        check_hash(base / target_path(name), digest)
    require((base / "versions.txt").read_text().splitlines()[0] == "cargo-creusot 0.13.0",
            "Unexpected original compiler version")
    if "prove.exit" in logs:
        require((base / "prove.exit").read_text().strip() == "0", "Original prover did not pass")

    selected = proof["targets"]
    opened = proof["expected_open"]
    excluded = proof["excluded_generated"]
    known = set(selected) | set(opened) | set(excluded)
    require(len(selected) == pin["selected_targets"] and len(opened) == pin["open_targets"]
            and len(excluded) == pin["excluded_targets"]
            and len(known) == len(selected) + len(opened) + len(excluded)
            and len(known) == proof["generated_target_count"],
            "Original target classification mismatch")
    for name in known:
        target_path(name)
    for filename in ("proof.json", "target.coma"):
        present = {p.parent.relative_to(base).as_posix() for p in base.rglob(filename)}
        require(present == set(selected) | set(opened), f"Archived {filename} inventory mismatch")
    total = sum(audit_session(base, name, item, False, args) for name, item in selected.items())
    require(total == pin["closed_roots"], "Closed root count mismatch")
    for name, item in opened.items():
        audit_session(base, name, item, True, args)
    if opened:
        require((base / "open-prove.exit").read_text().strip() == "1",
                "Unexpected original expected-open prover exit")
    check_api_spans(version, base, selected, opened)
    check_sources(version, inputs)
    check_prelude(inputs, args.why3_library[0])
    check_hash(manifest, pin["manifest_sha256"])
    return {
        "mode": "audit-import",
        "source_run": str(run),
        "manifest_sha256": pin["manifest_sha256"],
        "selected_targets": len(selected),
        "closed_roots": total,
        "open_targets": len(opened),
        "excluded_targets": len(excluded),
        "original_why3_sha256": proof.get("tools_sha256", {}).get("why3", {}).get("sha256")
        or next((digest for name, digest in inputs.items() if name.endswith("/bin/why3")), None),
        "registry_inputs_checked": registry,
    }


def check_api_spans(version, base, selected, opened):
    mappings = read_json(version / "publication/api-map.json")
    require(isinstance(mappings, list) and mappings, "Missing reviewed API inventory")
    observed = set()
    for item in mappings:
        name = item["target"]
        require(name in selected and name not in observed and f"{name}__refines" not in opened,
                f"Missing, open, or duplicate mapped body: {name}")
        observed.add(name)
        file = version / target_path(item["file"])
        require(file.is_relative_to(version / "crate/src"), f"Mapped API is outside crate source: {name}")
        lines = file.read_text().splitlines()
        line = item["declaration_line"]
        method = name.rsplit("/", 1)[-1]
        require(isinstance(line, int) and 1 <= line <= len(lines)
                and re.search(rf"\bfn {re.escape(method)}\s*[(<]", lines[line - 1]),
                f"Mapped Rust declaration is missing: {name}")
        coma = base / target_path(name) / "target.coma"
        header = coma.read_text().splitlines()[0]
        if version.parent.name != "httpdate":
            match = re.fullmatch(r'\(\* #"([^"]+)" (\d+) \d+ (\d+) \d+ \*\)', header)
            original = WORKSPACE + file.relative_to(REPO).as_posix()
            require(match and match[1] == original and int(match[2]) == line and int(match[3]) >= line,
                    f"Original Coma source span changed: {name}")


def main():
    library = Path(os.environ["CREUSOT_013_PRELUDE"]).resolve(strict=True)
    version = Path.cwd()
    require(version.parent.parent == REPO, "Run from the archived crate's version directory")
    with tempfile.TemporaryDirectory(prefix="creusot-archive-audit-") as tmp:
        config = Path(tmp) / "why3.conf"
        config.write_text("[main]\n")
        args = SimpleNamespace(why3_config=config, why3_library=[library], reconstruct_root_goals=True)
        receipt = audit(version, args, set())
    why3_path = shutil.which("why3")
    require(why3_path is not None, "Why3 executable is not on PATH")
    why3 = subprocess.run([why3_path, "--version"], check=True, capture_output=True, text=True)
    receipt["reconstruction_why3_version"] = why3.stdout.strip()
    receipt["reconstruction_why3_sha256"] = sha(Path(why3_path))
    print(json.dumps(receipt))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
        print(f"Archive audit failed: {exc}", file=sys.stderr)
        sys.exit(1)
