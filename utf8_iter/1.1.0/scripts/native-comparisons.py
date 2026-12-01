#!/usr/bin/env python3
"""Run the same locked native oracles on release and derived source."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
NATIVE = ROOT / "verification" / "native"
DERIVED = ROOT / ".work" / "adapted"


def stage(path, mode):
    release = mode == "release"
    upstream = ROOT if release else DERIVED
    manifest = {
        "utf8_iter": f"{{ path = {json.dumps(str(upstream))} }}",
        "utf_types": '"=1.0.0"' if release else f"{{ path = {json.dumps(str(DERIVED / 'utf_types'))} }}",
    }
    published = (NATIVE / "Cargo.toml").read_text().split("[dependencies]", maxsplit=1)[0]
    text = published + "[dependencies]\n"
    text += "".join(f"{crate} = {declaration}\n" for crate, declaration in manifest.items())
    if not release:
        text += f"\n[patch.crates-io]\nutf_types = {manifest['utf_types']}\n"
    text += "\n[workspace]\n"
    (path / "Cargo.toml").write_text(text)
    # Reuse the checked registry graph. Cargo path dependencies remove only the
    # registry metadata for the corresponding package from its lock entry.
    packages = tomllib.loads((NATIVE / "Cargo.lock").read_text())["package"]
    assert [entry["name"] for entry in packages] == [
        "utf8-iter-native-checks", "utf8_iter", "utf_types",
    ]
    converted = {"utf8_iter"} if release else {"utf8_iter", "utf_types"}
    lock = "version = 4\n"
    for entry in packages:
        lock += "\n[[package]]\n"
        for key, value in entry.items():
            if entry["name"] in converted and key in {"source", "checksum"}:
                continue
            lock += f"{key} = {json.dumps(value)}\n"
    (path / "Cargo.lock").write_text(lock)
    shutil.copytree(NATIVE / "src", path / "src")


def run(path, target, *, release=False):
    cargo = os.environ["UTF8_ITER_REAL_CARGO"]
    toolchain = os.environ["AENEAS_NATIVE_TOOLCHAIN"]
    neutral = os.environ["UTF8_ITER_NEUTRAL_CWD"]
    env = dict(os.environ, CARGO_HOME=str(ROOT / ".work" / "cargo-home"))
    argv = [cargo, f"+{toolchain}", "run", "--offline", "--locked", "--manifest-path",
            str(path / "Cargo.toml"), "--bin", target]
    if release:
        argv.append("--release")
    subprocess.run(argv, cwd=neutral, env=env, check=True)


def main():
    for mode in ("release", "adapted"):
        with tempfile.TemporaryDirectory(prefix=f"native-{mode}-", dir=ROOT / ".work") as temp:
            path = Path(temp)
            stage(path, mode)
            print(f"Checking the {mode} decoder against the native oracle", flush=True)
            run(path, "decoder", release=True)
            if mode == "release":
                print("Replaying the two release findings", flush=True)
                run(path, "caught-panic")
                run(path, "exhausted-offset")


if __name__ == "__main__":
    main()
