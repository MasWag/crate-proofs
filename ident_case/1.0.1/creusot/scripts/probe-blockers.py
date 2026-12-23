#!/usr/bin/env python3.11
"""Re-run the Creusot blocker probes for the three string methods.

Each probe stages the pinned release in a fresh neutral workspace, applies one add-only
patch from ../probes (the release body unchanged, the method exposed to the proof build,
for from_str with its full contract), runs `cargo creusot --only coma`, and records the
compiler result. A probe "reproduces" when compilation fails with the recorded message.
This is diagnostic evidence for blockers, not a proof.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERSION = ROOT.parent
REPO = VERSION.parents[1]
sys.path.insert(0, str(REPO / "scripts"))
from aeneas_management import source as pinned  # noqa: E402

EXPECTED = {
    "apply-to-variant": "the trait bound `std::str::CharIndices<'_>: creusot_std::prelude::IteratorSpec` is not satisfied",
    "apply-to-field": "the trait bound `std::str::Chars<'_>: creusot_std::prelude::IteratorSpec` is not satisfied",
    "from-str": 'Unsupported constant expression: "lowercase"',
}


def main():
    lock = json.loads((ROOT / "toolchain.lock.json").read_text())
    data = Path(os.environ.get("CREUSOT_DATA_HOME",
                               Path.home() / ".local/share/creusot-v0.14.0/data")).resolve()
    env = dict(os.environ, CREUSOT_DATA_HOME=str(data), RUSTUP_TOOLCHAIN=lock["rust_toolchain"],
               RUSTUP_AUTO_INSTALL="0", CARGO_NET_OFFLINE="true", TMPDIR="/private/tmp",
               PATH=os.pathsep.join([str(data / "bin"), str(data.parent / "cargo/bin"),
                                     "/opt/homebrew/opt/rustup/bin", os.environ["PATH"]]))
    release = VERSION / ".work/source"
    pinned.check(release, json.loads((VERSION / "source.lock.json").read_text()))
    runs = ROOT / ".work/probes"
    runs.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix="probe-", dir=runs))
    results = {}
    for name, message in EXPECTED.items():
        workspace = Path(tempfile.mkdtemp(prefix=f"ident-case-probe-{name}-", dir="/private/tmp")) / "input"
        shutil.copytree(release, workspace)
        (workspace / "Cargo.toml.orig").unlink()
        for f in ("Cargo.toml", "Cargo.lock", "why3find.json"):
            shutil.copy2(ROOT / f, workspace / f)
        subprocess.run(["patch", "-p1", "-f", "-F", "0", "-s", "-i", str(ROOT / "probes" / f"{name}.patch")],
                       cwd=workspace, check=True)
        result = subprocess.run(["cargo", "creusot", "--only", "coma", "--", "--locked", "--offline"],
                                cwd=workspace, env=env, capture_output=True, text=True, timeout=600)
        log = result.stdout + result.stderr
        (run / f"{name}.log").write_text(log)
        results[name] = {"exit": result.returncode, "expected_message": message,
                         "reproduces": result.returncode != 0 and message in log}
    (run / "probes.json").write_text(json.dumps(results, indent=2) + "\n")
    print(run)
    print(json.dumps(results, indent=2))
    return 0 if all(r["reproduces"] for r in results.values()) else 1


if __name__ == "__main__":
    raise SystemExit(main())
