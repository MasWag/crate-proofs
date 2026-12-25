"""Verify release inputs, then extract the three bit-set query methods."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
import tarfile
import tomllib


def inputs():
    src = Path(".work/source")
    files = json.loads(Path("source.lock.json").read_text())["files"]
    for path, info in files.items():
        if sha256((src / path).read_bytes()).hexdigest() != info["sha256"]:
            sys.exit(f"Release input differs: {path}")
    for path in (src / "src").rglob("*.rs"):
        if str(path.relative_to(src)) not in files:
            sys.exit(f"Unlisted source: {path}")

    cfg = json.loads(Path("aeneas/profiles/default/extraction.json").read_text())
    metadata = subprocess.check_output([
        "cargo", "metadata", "--format-version", "1", "--locked", "--offline",
        "--no-default-features",
    ])
    dep, = (p for p in json.loads(metadata)["packages"] if p["name"] == "bit-vec")
    locked, = (p for p in tomllib.loads(Path("Cargo.lock").read_text())["package"]
               if p["name"] == "bit-vec")
    root = Path(dep["manifest_path"]).parent
    archive = root.parents[2] / "cache" / root.parent.name / "bit-vec-0.10.1.crate"
    if dep["version"] != "0.10.1" or sha256(archive.read_bytes()).hexdigest() != locked["checksum"]:
        sys.exit("Unexpected bit-vec release")
    with tarfile.open(archive) as tf:
        for path in [root / "Cargo.toml", *(root / "src").rglob("*.rs")]:
            if path.read_bytes() != tf.extractfile(str(path.relative_to(root.parent))).read():
                sys.exit(f"Changed bit-vec input: {path}")
    return cfg


def extract(out):
    cfg = inputs()
    args = ["charon", "cargo", "--preset=aeneas"]
    for method in ("count", "len", "is_empty"):
        args.extend(["--start-from", f"crate::set::_::{method}"])
    for name in cfg["include"] + ["core::iter::traits::iterator::Iterator::fold"]:
        args.extend(["--include", name])
    llbc = out / "Fresh.llbc"
    subprocess.run([*args, "--dest-file", llbc, "--", *cfg["cargo_args"]], check=True)
    subprocess.run([
        "aeneas", "-backend", "lean", "-split-files", "-filter-trait-methods",
        "-dest", out / "Fresh", llbc,
    ], check=True)


if __name__ == "__main__":
    if sys.argv[1] == "--check":
        inputs()
    else:
        extract(Path(sys.argv[1]))
