#!/usr/bin/env python3
"""Regenerate the release model with its concrete inherited Clone dictionary."""

import json
import os
import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
PROFILE = ROOT / "aeneas/profiles/default"


def check_model(config, target, output, cargo_args, env):
    output.mkdir()
    llbc = output / config["llbc"]
    # Charon retains the concrete dictionary only when the impl itself is a root.
    # The shared extractor accepts method roots but rejects an impl-only selector.
    roots = config["entries"] + config["foreign_impl_entries"] + config["foreign_impl_roots"]
    charon = [
        "charon", "cargo", "--preset=aeneas",
        *[flag for root in roots for flag in ("--start-from", root)],
        *[flag for path in config["charon_include"] for flag in ("--include", path)],
        "--dest-file", str(llbc), "--", *cargo_args,
    ]
    aeneas = ["aeneas", "-backend", "lean", "-dest", str(output), str(llbc)]
    for name, argv in (("charon", charon), ("aeneas", aeneas)):
        print(json.dumps(argv), flush=True)
        with (output / f"{name}.log").open("w") as log:
            subprocess.run(argv, cwd=ROOT, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)

    models = config["models"]
    if {path.relative_to(output).as_posix() for path in output.rglob("*.lean")} != set(models):
        raise ValueError("Regenerated model inventory differs")
    for filename, definitions in models.items():
        generated = (output / filename).read_bytes()
        source = generated.decode()
        if re.search(r"(?m)^\s*(?:axiom|opaque|partial\s+def)\b|\b(?:sorry|admit)\b", source):
            raise ValueError(f"Unsupported or incomplete generated model: {filename}")
        for name in definitions:
            if not re.search(rf"(?m)^\s*def\s+{re.escape(name)}(?=\s|\(|:)", source):
                raise ValueError(f"Missing generated definition: {name}")
        maintained = PROFILE / "proofs/Generated" / target / filename
        if generated != maintained.read_bytes():
            raise ValueError(f"Regenerated model differs: {maintained}")

def main():
    config = json.loads((PROFILE / "extraction.json").read_text())
    env = os.environ.copy()
    env["RUSTUP_TOOLCHAIN"] = env["AENEAS_EXTRACT_RUST"]
    version = subprocess.check_output(["rustc", "-vV"], cwd=ROOT, env=env, text=True)
    target = next(line.removeprefix("host: ") for line in version.splitlines() if line.startswith("host: "))
    run = Path(env["AENEAS_RUN_DIR"]).resolve()
    cargo_args = config["cargo_args"]
    check_model(config, target, run / "extraction-0", cargo_args, env)
    check_model(config, target, run / "extraction-1", [*cargo_args, "--no-default-features"], env)
    print("Default-feature and no-default-feature models match maintained bytes.")


if __name__ == "__main__":
    main()
