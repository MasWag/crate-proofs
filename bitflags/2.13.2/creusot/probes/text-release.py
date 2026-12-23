#!/usr/bin/env python3.11
"""Reproduce Creusot 0.14 translation blockers on the restored release."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[2]
sys.path.insert(0, str(REPO / "scripts"))
from aeneas_management import source as pinned

TARGETS = {
    "name": {
        "traits": ("    pub const fn is_named", "    pub const fn is_unnamed",
                   "    fn from_name"),
    },
    "reader": {
        "parser": ("pub fn from_str<B", "pub fn from_str_strict", "pub fn from_str_truncate"),
        "traits": ("                fn parse_hex(input:",),
    },
    "writer": {
        "parser": ("pub fn to_writer<B", "pub fn to_writer_strict", "pub fn to_writer_truncate"),
        "traits": ("                fn write_hex<W:",),
    },
}

EXPECTED = {
    "name": ("<impl str>::is_empty", "PartialEq<&B> for &A", "without variants"),
    "reader": ("<impl str>::trim", "<impl str>::split", "Iterator>::next",
               "<impl str>::strip_prefix", "<impl str>::starts_with", "from_str_radix",
               "Try>::branch", "FromResidual", "without variants"),
    "writer": ("fmt::Write::write_str", "fmt::Write::write_fmt", "core::fmt::rt",
               "Try>::branch", "FromResidual", "without variants"),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_probe(case, modules, release, env, receipt):
    stage = Path(tempfile.mkdtemp(prefix=f"bitflags-text-{case}-", dir="/private/tmp"))
    shutil.copytree(release, stage, dirs_exist_ok=True)
    manifest = stage / "Cargo.toml"
    manifest.write_text(manifest.read_text() +
                        '\n[workspace]\n\n[dependencies.creusot-std]\nversion = "=0.14.0"\n')
    for mod, declarations in modules.items():
        path = stage / "src" / f"{mod}.rs"
        original = path.read_text()
        # Retain inner Rust module attributes and documentation in place.
        start = 0 if original.startswith("use ") else original.index("\nuse ") + 1
        annotations = []
        for declaration in declarations:
            lines = [index for index, line in enumerate(original.splitlines(), 1)
                     if line.startswith(declaration)]
            if not lines:
                raise ValueError(f"Missing release declaration {declaration}")
            annotations.extend(lines)
        updated = "\n".join(
            ("#[check(terminates)]\n#[ensures(true)]\n" if index in annotations else "") + line
            for index, line in enumerate(original.splitlines(), 1)
        ) + "\n"
        path.write_text(updated[:start] + "use creusot_std::prelude::*;\n\n" + updated[start:])
    subprocess.run(["cargo", "update", "--offline"], cwd=stage, env=env,
                   check=True, text=True, capture_output=True, timeout=90)
    command = ["cargo", "creusot", "--only", "coma", "--", "--lib", "--locked", "--offline"]
    compile = subprocess.run(command, cwd=stage, env=env, text=True, capture_output=True, timeout=120)
    log = compile.stdout + compile.stderr
    (receipt / f"{case}.log").write_text(log)
    inputs = (stage / "Cargo.toml", stage / "Cargo.lock", *sorted((stage / "src").rglob("*.rs")))
    checked = {snippet: snippet in log for snippet in EXPECTED[case]}
    return {
        "workspace": str(stage), "command": command, "exit": compile.returncode,
        "diagnostics": checked,
        "inputs_sha256": {str(path.relative_to(stage)): digest(path) for path in inputs},
    }


def main():
    lock = json.loads((ROOT / "toolchain.lock.json").read_text())
    data = Path(os.environ["CREUSOT_DATA_HOME"]).resolve()
    launcher = shutil.which("cargo-creusot")
    compiler = data / "toolchains" / lock["rust_toolchain"] / "bin/creusot-rustc"
    if launcher is None or digest(Path(launcher)) != lock["files_sha256"]["cargo-creusot"]:
        raise ValueError("Put the pinned cargo-creusot launcher on PATH")
    if digest(compiler) != lock["files_sha256"]["creusot-rustc"]:
        raise ValueError("The selected Creusot compiler differs from the lock")
    if any(os.environ.get(key) for key in (
        "RUSTC", "RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER",
        "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_DIR", "CARGO_BUILD_TARGET",
        "CREUSOT_RUSTC", "OUTPUT_DIR", "OUTPUT_FILE",
    )):
        raise ValueError("Compiler, target or output overrides conflict with the pinned probe")
    env = dict(os.environ, RUSTUP_TOOLCHAIN=lock["rust_toolchain"], CARGO_NET_OFFLINE="true")
    release = ROOT.parent / ".work/source"
    source_lock = json.loads((ROOT.parent / "source.lock.json").read_text())
    pinned.check(release, source_lock)
    output = ROOT / ".work/text-probes"
    output.mkdir(exist_ok=True, parents=True)
    receipt = Path(tempfile.mkdtemp(prefix="release-", dir=output))
    results = {case: run_probe(case, modules, release, env, receipt)
               for case, modules in TARGETS.items()}
    (receipt / "result.json").write_text(json.dumps(results, indent=2) + "\n")
    pinned.check(release, source_lock)
    print(receipt)
    if not all(result["exit"] != 0 and all(result["diagnostics"].values())
               for result in results.values()):
        raise RuntimeError("One or more expected release diagnostics did not reproduce")


if __name__ == "__main__":
    main()
