#!/usr/bin/env python3.11
"""Summarise a finished verify.py run into evidence/summary.json and evidence/archive.json.

Usage: record-evidence.py .work/runs/run-XXXX
The run directory is archived locally (tar.gz under .work/evidence-archives); the
archive is not published.
"""
import hashlib
import json
import sys
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def main():
    run = Path(sys.argv[1]).resolve()
    result = json.loads((run / "result.json").read_text())
    archives = ROOT / ".work/evidence-archives"
    archives.mkdir(parents=True, exist_ok=True)
    tmp = archives / f"{run.name}.tar.gz"
    members = sorted(p for p in run.rglob("*") if p.is_file())
    with tarfile.open(tmp, "w:gz") as tar:
        for p in members:
            tar.add(p, arcname="payload/" + p.relative_to(run).as_posix())
    sha = digest(tmp)
    final = archives / f"{sha}.tar.gz"
    tmp.rename(final)
    before = json.loads((run / "inputs-before.json").read_text())["inputs"]
    sources = {}
    for name, value in before.items():
        p = Path(name)
        try:
            sources[p.relative_to(ROOT).as_posix()] = value
        except ValueError:
            continue
    logs = {p.name: digest(p) for p in sorted(run.iterdir())
            if p.is_file() and p.name != "result.json"}
    summary = {
        "schema_version": 1,
        "run": run.name,
        "run_dir": str(run),
        "scope": "Selected bit-set 0.11.1 / bit-vec 0.10.1 methods instantiated at B = u32 with "
                 "Creusot 0.14.0 on arm64 macOS; open modules recorded in targets.json.",
        "status": result.get("status"),
        "error": result.get("error"),
        "target": result.get("target"),
        "prover_cache": result.get("prover_cache"),
        "compile_exit": result.get("compile_exit"),
        "prove_exit": result.get("prove_exit"),
        "inputs_unchanged": result.get("inputs_unchanged"),
        "modules": len(result.get("targets", {})),
        "expected_closed_modules": result.get("expected_closed_modules"),
        "expected_open_modules": result.get("expected_open_modules"),
        "root_count": result.get("root_count"),
        "closed_root_count": result.get("closed_root_count"),
        "native_status": result.get("native_status"),
        "native_logs_sha256": result.get("native_logs_sha256"),
        "versions": result.get("versions"),
        "result_sha256": digest(run / "result.json"),
        "logs_and_fingerprints_sha256": logs,
        "source_files_sha256": sources,
        "archive_sha256": sha,
        "open_modules": {n: t["reason"] for n, t in result.get("targets", {}).items() if t.get("expected_open")},
    }
    (ROOT / "evidence").mkdir(exist_ok=True)
    (ROOT / "evidence/summary.json").write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    archive = {
        "schema_version": 1,
        "kind": "local-evidence-archive",
        "availability": "local-only",
        "archive": final.name,
        "local_path": str(final),
        "sha256": sha,
        "files": len(members),
        "compressed_bytes": final.stat().st_size,
        "uncompressed_bytes": sum(p.stat().st_size for p in members),
        "member_root": "payload/",
        "manifest_sha256": digest(ROOT / "evidence/summary.json"),
        "public_url": None,
        "scope": "Original execution records of the run; not a new verification result.",
    }
    (ROOT / "evidence/archive.json").write_text(json.dumps(archive, indent=2, sort_keys=True) + "\n")
    print(summary["status"], summary["closed_root_count"], "of", summary["root_count"], sha)


if __name__ == "__main__":
    main()
