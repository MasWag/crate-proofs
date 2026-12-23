#!/usr/bin/env python3.11
"""Run and audit the Creusot profile in a fresh neutral Cargo workspace."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import xml.etree.ElementTree as ET

from prepare import ROOT, REPO, pinned, prepare


def digest(path):
    with Path(path).open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def files(root):
    return {path for path in root.rglob("*") if path.is_file() and "__pycache__" not in path.parts}


def hashes(paths):
    return {str(path): digest(path) for path in sorted(set(paths))}


def session_json_closed(tree):
    if not isinstance(tree, dict):
        return False
    if isinstance(tree.get("prover"), str):
        return "children" not in tree
    children = tree.get("children")
    return (isinstance(tree.get("tactic"), str) and isinstance(children, list)
            and bool(children) and all(session_json_closed(child) for child in children))


def session_xml_closed(goal):
    return goal.get("proved") == "true" and (
        any(proof.get("obsolete") != "true" and proof.find("result") is not None
            and proof.find("result").get("status") == "valid" for proof in goal.findall("proof"))
        or any(transform.get("proved") == "true" and transform.findall("goal")
               and all(session_xml_closed(child) for child in transform.findall("goal"))
               for transform in goal.findall("transf"))
    )


def main():
    forbidden = {
        "RUSTC", "RUSTDOC", "RUSTFLAGS", "RUSTDOCFLAGS", "CARGO_ENCODED_RUSTFLAGS",
        "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CREUSOT_RUSTC",
        "CARGO_BUILD_TARGET", "CARGO_TARGET_DIR", "OUTPUT_DIR", "OUTPUT_FILE",
    }
    if any(os.environ.get(name) for name in forbidden):
        raise ValueError("Compiler, target and output overrides conflict with this pinned run")
    lock = json.loads((ROOT / "toolchain.lock.json").read_text())
    expected = json.loads((ROOT / "targets.json").read_text())
    data = Path(os.environ["CREUSOT_DATA_HOME"]).resolve()
    env = dict(os.environ, RUSTUP_TOOLCHAIN=lock["rust_toolchain"], CARGO_NET_OFFLINE="true",
               PATH=f"{data / 'bin'}:{os.environ['PATH']}",
               WHY3CONFIG=str(data / "creusot_why3.conf"),
               DUNE_DIR_LOCATIONS=f"why3find:lib:{data / 'share/why3find'}")
    launcher = shutil.which("cargo-creusot", path=env["PATH"])
    if launcher is None:
        raise ValueError("Put the pinned Creusot 0.14 launcher on PATH")
    data_files = {
        "cargo-creusot": Path(launcher),
        "creusot-rustc": data / "toolchains" / lock["rust_toolchain"] / "bin/creusot-rustc",
        **{name: data / "bin" / name for name in ("why3", "why3find", "z3", "alt-ergo")},
        "why3-config": data / "creusot_why3.conf",
    }
    if {name: digest(path) for name, path in data_files.items()} != lock["files_sha256"]:
        raise ValueError("Installed Creusot or prover files differ from the reviewed tool lock")
    models = data / "share/why3find/packages/creusot"
    if {path.name: digest(path) for path in (models / "creusot").glob("*.coma")} != lock["prelude_sha256"]:
        raise ValueError("Installed Creusot prover prelude differs from the reviewed lock")

    runs = ROOT / ".work/runs"
    runs.mkdir(exist_ok=True, parents=True)
    run = Path(tempfile.mkdtemp(prefix="run-", dir=runs))
    workspace = Path(tempfile.mkdtemp(prefix="heck-creusot-", dir="/private/tmp")) / "input"
    print(f"Evidence: {run}\nNeutral workspace: {workspace}", flush=True)

    def invoke(args, log=None, timeout=90):
        args = [str(item) for item in args]
        if log is None:
            return subprocess.check_output(args, cwd=workspace, env=env, text=True, timeout=timeout)
        with (run / log).open("w") as output:
            print("$", repr(args), file=output, flush=True)
            return subprocess.run(args, cwd=workspace, env=env, stdout=output,
                                  stderr=subprocess.STDOUT, timeout=timeout).returncode

    manifest = {"success": False, "workspace": str(workspace), "target": lock["target"],
                "rust_toolchain": lock["rust_toolchain"], "prover_cache": False}
    try:
        prepare(workspace)
        metadata = json.loads(invoke(["cargo", "metadata", "--locked", "--offline",
                                      "--format-version", "1"]))
        (run / "cargo-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
        model = next(package for package in metadata["packages"] if package["name"] == "creusot-std")
        if model["version"] != lock["creusot_release"] or not (model["source"] or "").startswith("registry+"):
            raise ValueError("The resolved Creusot standard model must be the released registry crate")
        configs = [path / ".cargo" for path in (workspace, *workspace.parents)]
        configs.append(Path(env.get("CARGO_HOME", Path.home() / ".cargo")))
        maintained = {
            *files(ROOT / "src"), *files(ROOT / "scripts"), *files(ROOT / "tests"),
            ROOT / "Cargo.toml", ROOT / "Cargo.lock", ROOT / "source.patch",
            ROOT / "targets.json", ROOT / "why3find.json", ROOT / "toolchain.lock.json",
            ROOT / "AGENTS.md", ROOT / "specification.md",
            ROOT.parent / "source.lock.json", ROOT.parent / "tests/native_behavior.rs",
            ROOT.parent / "verification/native/compare.rs",
            REPO / "scripts/aeneas_management/source.py",
        }
        maintained.update(ROOT / name for name in ("README.md", "assumptions.md", "correspondence.md")
                          if (ROOT / name).is_file())
        why3 = data_files["why3"]
        libraries = Path(invoke([why3, "--print-libdir"]).strip())
        datadir = Path(invoke([why3, "--print-datadir"]).strip())
        tools = {path.resolve() for path in data_files.values()}
        tools.update({Path(invoke(["rustup", "which", name]).strip()) for name in ("cargo", "rustc")})
        tools.update({libraries / "why3server", *files(libraries / "plugins"),
                      *files(datadir / "stdlib"), *files(datadir / "drivers"), *files(models)})
        for package in metadata["packages"]:
            path = Path(package["manifest_path"])
            if path.parent != workspace:
                tools.update(files(path.parent))
        identity = invoke(["rustc", "-vV"])
        if f"host: {lock['target']}" not in identity:
            raise ValueError("The reviewed runtime target is aarch64-apple-darwin")
        manifest["versions"] = {
            "rustc": identity.strip(),
            "cargo-creusot": invoke([data_files["cargo-creusot"], "creusot", "version"]).splitlines()[0],
            **{name: invoke([data_files[name], "--version"]).strip()
               for name in ("why3", "why3find", "z3", "alt-ergo")},
        }

        def snapshot():
            inherited = {directory / name for directory in configs
                         for name in ("config", "config.toml") if (directory / name).is_file()}
            excluded = {"target", "verif", "why3find.proofs", ".why3find"}
            staged = {path for child in workspace.iterdir() if child.name not in excluded
                      for path in ([child] if child.is_file() else files(child))}
            return {"inputs": hashes(maintained | staged | inherited), "tools": hashes(tools)}

        before = snapshot()
        (run / "inputs-before.json").write_text(json.dumps(before, indent=2) + "\n")
        manifest["compile_exit"] = invoke(
            ["cargo", "creusot", "--only", "coma", "--", "--locked", "--offline"], "compile.log")
        if manifest["compile_exit"]:
            raise RuntimeError("Creusot compilation failed")
        output = workspace / "verif/heck_rlib"
        generated = {path.relative_to(output).with_suffix("").as_posix(): path
                     for path in output.rglob("*.coma")}
        if generated.keys() != expected.keys():
            raise ValueError(f"Unexpected verification target inventory: {generated.keys() ^ expected.keys()}")

        manifest["prover_exit"] = invoke(
            [data_files["why3find"], "prove", "--no-autodetect-provers", "--no-cache",
             "-s", "-j", "3", "--summary", "verif"], "proof.log", timeout=240)
        manifest["targets"] = {}
        for name, coma in sorted(generated.items()):
            session = coma.with_suffix("")
            why = subprocess.run([why3, "-C", data_files["why3-config"], "prove", "-L", models, coma],
                                 cwd=workspace, env=env, capture_output=True, text=True,
                                 check=True, timeout=20).stdout
            roots = sorted(re.findall(r"^\s*goal ([^\s]+)\s+:", why, re.M))
            trees = json.loads((session / "proof.json").read_text())["proofs"]["Coma"]
            xml = {goal.get("name"): goal for goal in ET.parse(session / "why3session.xml").findall(
                "./file/theory[@name='Coma']/goal")}
            valid = [goal for goal in roots if session_json_closed(trees.get(goal))
                     and goal in xml and session_xml_closed(xml[goal])]
            entry = expected[name]
            manifest["targets"][name] = {
                **entry, "roots": roots, "valid_roots": valid, "coma_sha256": digest(coma),
                "proof_json_sha256": digest(session / "proof.json"),
                "proof_session_sha256": digest(session / "why3session.xml"),
                "closed": entry["body_root"] in roots and roots == sorted(trees) == sorted(xml) == valid,
            }

        manifest["native_exit"] = invoke(
            ["cargo", "test", "--locked", "--offline"], "native.log", timeout=120)
        manifest["differential_exit"] = invoke(
            ["bash", ROOT / "tests/compare-native.sh", workspace], "differential.log", timeout=120)
        pinned.check(ROOT.parent / ".work/source",
                     json.loads((ROOT.parent / "source.lock.json").read_text()))
        after = snapshot()
        (run / "inputs-after.json").write_text(json.dumps(after, indent=2) + "\n")
        manifest["inputs_unchanged"] = before["inputs"] == after["inputs"]
        manifest["tools_unchanged"] = before["tools"] == after["tools"]
        manifest["closed_root_count"] = sum(len(t["valid_roots"]) for t in manifest["targets"].values())
        manifest["success"] = (
            manifest["prover_exit"] == manifest["native_exit"] == manifest["differential_exit"] == 0
            and manifest["inputs_unchanged"] and manifest["tools_unchanged"]
            and all(target["closed"] for target in manifest["targets"].values())
        )
    finally:
        (run / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    if not manifest["success"]:
        raise RuntimeError(f"Verification or native checks failed. See {run}")
    print("Creusot roots and native observations audited.", flush=True)


if __name__ == "__main__":
    main()
