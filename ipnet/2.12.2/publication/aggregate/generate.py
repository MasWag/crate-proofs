"""Materialize or compare a standalone Lake package from an audited split run."""
import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DEFAULT = ROOT / "aeneas/profiles/default/proofs"
DEST = HERE / "proofs"
SUPPLEMENT = ROOT / "aeneas/aggregate"
MODELS = {"Four/Funs.lean", "Four/Types.lean", "Four/FunsExternal.lean"}
CLAIMS = ("Aggregate.aggregate_optimal", "Aggregate6.aggregate_optimal", "Tagged.aggregate_optimal")


def require(cond, message):
    if not cond:
        raise SystemExit(message)


def check_replay(run):
    summary = json.loads((SUPPLEMENT / "summary.json").read_text())
    for name, expected in summary["sha256"].items():
        if name == "native.log":
            continue  # Native tests are a separate check.
        require(hashlib.sha256((run / name).read_bytes()).hexdigest() == expected,
                f"Review required for changed replay file {name}")
    inputs = (run / "before.sha256").read_bytes()
    require(inputs == (run / "after.sha256").read_bytes(), "Run inputs changed")
    for line in inputs.decode().splitlines():
        expected, filename = line.split("  ", 1)
        require(hashlib.sha256((ROOT / filename).read_bytes()).hexdigest() == expected,
                f"Replay required for changed input {filename}")
    log = (run / "audit.log").read_text()
    for claim in CLAIMS:
        require(f"'{claim}' depends on axioms: [propext, Classical.choice, Quot.sound]" in log,
                f"Missing audited claim {claim}")
    with tempfile.TemporaryDirectory(dir=HERE) as temp:
        tmp = Path(temp)
        for src in SUPPLEMENT.glob("*.lean"):
            (tmp / src.name).write_bytes(src.read_bytes())
        subprocess.run([sys.executable, SUPPLEMENT / "families.py"], cwd=tmp, check=True)
        for src in tmp.glob("*.lean"):
            path = ("Four/" if src.name == "FunsExternal.lean" else "") + src.name
            require(src.read_bytes() == (run / path).read_bytes(), f"Proof drift in {path}")
    require((run / "Ipnet.lean").read_text() == "module\npublic import Four.Funs\n",
            "Unexpected model import")


def package(run):
    check_replay(run)
    files = {name: (DEFAULT / name).read_bytes() for name in ("lean-toolchain", "lake-manifest.json")}
    # Follow the actual Lean imports. Leave out the unused external signature
    # template, supplemental checks, logs, and every compiled artifact.
    pending = ["Combine"]
    while pending:
        module = pending.pop()
        path = module.replace(".", "/") + ".lean"
        if path in files:
            continue
        data = (run / path).read_bytes()
        if path.startswith("Proofs/"):
            require(data == (DEFAULT / path).read_bytes(), f"Default proof drift in {path}")
        files[path] = data
        for dep in re.findall(r"(?m)^(?:public )?import ([\w.]+)$", data.decode()):
            if dep != "Aeneas":
                pending.append(dep)
    require(MODELS <= files.keys(), "Missing split model")
    roots = sorted({name[:-5].split("/")[0] for name in files if name.endswith(".lean")})
    globs = [name + ".+" if name in ("Proofs", "Four") else name for name in roots]
    files["lakefile.toml"] = ('''name = "ipnet-aggregate"
defaultTargets = ["Aggregation"]

[[lean_lib]]
name = "Aggregation"
roots = [''' + ", ".join(f'"{name}"' for name in roots) + ''']
globs = [''' + ", ".join(f'"{name}"' for name in globs) + ''']

[[require]]
name = "aeneas"
path = ".proofs-toolchain/aeneas/backends/lean"
''').encode()
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="completed directory from aeneas/aggregate/verify.sh")
    parser.add_argument("--write", action="store_true", help="refresh tracked sources")
    args = parser.parse_args()
    files = package(args.run)
    for name, data in files.items():
        dest = DEST / name
        if args.write:
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
        require(dest.read_bytes() == data, f"Different content in {name}")
    actual = {f.relative_to(DEST).as_posix() for f in DEST.rglob("*")
              if not any(p.startswith(".") for p in f.relative_to(DEST).parts) and f.is_file()}
    require(actual == files.keys(), f"Unexpected files: {actual ^ files.keys()}")
    print(f"Matched {len(files)} package files for {len(CLAIMS)} mapped contracts")


if __name__ == "__main__":
    main()
