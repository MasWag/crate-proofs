#!/usr/bin/env python3.11
"""Reproduce the unchanged classifier and character-cast translation blockers."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from prepare import ROOT, pinned


def main():
    lock = json.loads((ROOT / "toolchain.lock.json").read_text())
    source_lock = json.loads((ROOT.parent / "source.lock.json").read_text())
    release = pinned.restore(ROOT.parent, offline=True)
    pinned.check(release, source_lock)
    launcher = shutil.which("cargo-creusot")
    if launcher is None or pinned.digest(Path(launcher)) != lock["files_sha256"]["cargo-creusot"]:
        raise RuntimeError("Put the pinned Creusot launcher on PATH")
    data = Path(os.environ["CREUSOT_DATA_HOME"]).resolve()
    compiler = data / "toolchains" / lock["rust_toolchain"] / "bin/creusot-rustc"
    if pinned.digest(compiler) != lock["files_sha256"]["creusot-rustc"]:
        raise RuntimeError("The selected Creusot compiler differs from the lock")

    work = ROOT / ".work/release-probes"
    work.mkdir(exist_ok=True, parents=True)
    evidence = Path(tempfile.mkdtemp(prefix="run-", dir=work))
    neutral = Path(tempfile.mkdtemp(prefix="unicode-ident-release-probes-", dir="/private/tmp"))
    env = dict(os.environ, RUSTUP_TOOLCHAIN=lock["rust_toolchain"], CARGO_NET_OFFLINE="true",
               CARGO_TARGET_DIR=str(neutral / "build"))
    original = (release / "src/lib.rs").read_text()
    annotated = original.replace(
        "#[rustfmt::skip]\nmod tables;", "use creusot_std::prelude::*;\n\n#[rustfmt::skip]\nmod tables;"
    ).replace("pub fn is_xid_", "#[ensures(true)]\npub fn is_xid_")
    table_source = (release / "src/tables.rs").read_text()
    constants = table_source
    for item in ("TRIE_START", "TRIE_CONTINUE", "LEAF"):
        constants = constants.replace(f"static {item}:", f"const {item}:")
    cases = [
        ("termination", annotated.replace("#[ensures(true)]", "#[check(terminates)]\n#[ensures(true)]"),
         table_source, ("is_ascii", "wrapping_shr", "get_unchecked", "program (terminates) context")),
        ("immutable-static", annotated, table_source, ("unsupported definition kind", "TRIE_START", "Static")),
        ("const-char-cast", annotated, constants, ("unsupported cast from char to u128",)),
        ("minimal-char-cast",
         "#![no_std]\nuse creusot_std::prelude::*;\n"
         "#[ensures(result@ == ch@)]\npub fn scalar(ch: char) -> u128 { ch as u128 }\n",
         constants, ("unsupported cast from char to u128",)),
    ]
    records = {}
    command = ["cargo", "creusot", "--only", "coma", "--", "--lib", "--locked", "--offline"]
    for name, lib, tables, diagnostics in cases:
        stage = neutral / name
        (stage / "src").mkdir(parents=True)
        if name == "const-char-cast":
            # Without the standard is_ascii contract Creusot supplies an
            # impossible precondition and never reaches the branch cast.
            lib += "\n#[cfg(creusot)]\nmod std_model;\n"
            shutil.copyfile(ROOT / "src/std_model.rs", stage / "src/std_model.rs")
        (stage / "src/lib.rs").write_text(lib)
        (stage / "src/tables.rs").write_text(tables)
        for filename in ("Cargo.toml", "Cargo.lock", "why3find.json"):
            shutil.copyfile(ROOT / filename, stage / filename)
        receipt = evidence / name
        shutil.copytree(stage, receipt)
        result = subprocess.run(command, cwd=stage, env=env, text=True, capture_output=True, timeout=120)
        log = result.stdout + result.stderr
        (receipt / "compile.log").write_text(log)
        records[name] = {
            "command": command,
            "cwd": str(stage),
            "exit_code": result.returncode,
            "diagnostic_reproduced": result.returncode != 0 and all(s in log for s in diagnostics),
            "files_sha256": {
                path.relative_to(receipt).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
                for path in sorted(receipt.rglob("*")) if path.is_file()
            },
        }
    pinned.check(release, source_lock)
    (evidence / "result.json").write_text(json.dumps(records, indent=2) + "\n")
    print(evidence)
    if not all(case["diagnostic_reproduced"] for case in records.values()):
        raise RuntimeError("One or more expected release probe diagnostics did not reproduce")


if __name__ == "__main__":
    main()
