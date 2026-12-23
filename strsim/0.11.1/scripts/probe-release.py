#!/usr/bin/env python3
"""Record unmodified release extraction for every public algorithm."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1]
PROFILE = ROOT / "aeneas/profiles/default"
sys.path.insert(0, str(REPO / "scripts"))
from aeneas_management import source, tools

ALGORITHMS = [
    "generic_hamming", "hamming", "generic_jaro", "jaro",
    "generic_jaro_winkler", "jaro_winkler", "generic_levenshtein",
    "levenshtein", "normalized_levenshtein", "osa_distance",
    "generic_damerau_levenshtein", "damerau_levenshtein",
    "normalized_damerau_levenshtein", "sorensen_dice",
]


def run(argv, log, env):
    with log.open("wb") as output:
        return subprocess.run(
            argv, cwd=ROOT, env=env, stdout=output, stderr=subprocess.STDOUT
        ).returncode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true")
    args = parser.parse_args()
    release = json.loads((ROOT / "source.lock.json").read_text())
    source.check(source.directory(ROOT), release)
    lock, key = tools.identity(PROFILE)
    store = REPO / ".work/tools" / key
    receipt = tools.check(store, lock)
    env = tools.environment(store, lock)
    env["RUSTUP_TOOLCHAIN"] = lock["extraction_rust"]
    if args.offline:
        env["CARGO_NET_OFFLINE"] = "true"
    run_dir = Path(tempfile.mkdtemp(prefix="release-probe-", dir=ROOT / ".work"))
    env["CARGO_TARGET_DIR"] = str(run_dir / "target")
    env["XDG_CACHE_HOME"] = str(run_dir / "cache")
    stats = {}
    for api in ALGORITHMS:
        case = run_dir / api
        case.mkdir()
        llbc = case / "strsim.llbc"
        charon = [
            "charon", "cargo", "--preset=aeneas", "--start-from", f"crate::{api}",
            "--dest-file", str(llbc), "--", "--lib", "--locked",
        ]
        stats[api] = {"charon": run(charon, case / "charon.log", env)}
        if stats[api]["charon"] == 0 and llbc.is_file():
            aeneas = ["aeneas", "-backend", "lean", "-dest", str(case), str(llbc)]
            stats[api]["aeneas"] = run(aeneas, case / "aeneas.log", env)
            stats[api]["lean_files"] = {
                path.name: source.digest(path) for path in case.glob("*.lean")
            }
            stats[api]["llbc_sha256"] = source.digest(llbc)
    source.write_json(run_dir / "summary.json", {
        "source_archive_sha256": release["sha256"], "toolchain": receipt,
        "algorithms": stats,
    })
    print(run_dir)


if __name__ == "__main__":
    main()
