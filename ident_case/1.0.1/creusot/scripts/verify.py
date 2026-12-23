#!/usr/bin/env python3.11
"""Run the ident_case 1.0.1 Creusot profile in a fresh neutral Cargo workspace.

Stages the checksum-pinned release (../.work/source, checked against ../source.lock.json),
replaces its manifest with ./Cargo.toml + ./Cargo.lock, applies the add-only
./source.patch (rejected if it removes or changes any release line), compiles Coma,
checks the target inventory against ./targets.json, proves every target with fresh
why3find sessions (no cache), audits proof trees per goal root, runs the release
tests natively, and compares input/tool fingerprints before and after.

Target expectations in targets.json:
  closed   - a contract target; every root must be closed (counts as a claim);
  no-claim - generated without a contract; roots must close, but nothing is claimed;
  open     - expected to stay open with a recorded reason; reported, never claimed.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
VERSION = ROOT.parent
REPO = VERSION.parents[1]
sys.path.insert(0, str(REPO / "scripts"))
from aeneas_management import source as pinned  # noqa: E402


def digest(path):
    with Path(path).open("rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def files(root):
    return {p for p in Path(root).rglob("*") if p.is_file() and "__pycache__" not in p.parts}


def hashes(paths):
    return {str(p): digest(p) for p in sorted(set(paths))}


def tree_closed(tree):
    if not isinstance(tree, dict):
        return False
    if isinstance(tree.get("prover"), str):
        return "children" not in tree
    children = tree.get("children")
    return (isinstance(tree.get("tactic"), str) and isinstance(children, list)
            and bool(children) and all(tree_closed(c) for c in children))


def xml_closed(goal):
    return goal.get("proved") == "true" and (
        any(p.get("obsolete") != "true" and p.find("result") is not None
            and p.find("result").get("status") == "valid" for p in goal.findall("proof"))
        or any(t.get("proved") == "true" and t.findall("goal")
               and all(xml_closed(c) for c in t.findall("goal")) for t in goal.findall("transf")))


def check_add_only(patch_text):
    for line in patch_text.splitlines():
        if line.startswith("-") and not line.startswith("---"):
            raise ValueError("source.patch removes or changes a release line")


def main():
    if sys.flags.optimize:
        raise ValueError("Run without Python optimization")
    forbidden = {"RUSTC", "RUSTDOC", "RUSTFLAGS", "RUSTDOCFLAGS", "CARGO_ENCODED_RUSTFLAGS",
                 "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CREUSOT_RUSTC",
                 "CARGO_BUILD_TARGET", "CARGO_TARGET_DIR", "OUTPUT_DIR", "OUTPUT_FILE"}
    if any(os.environ.get(name) for name in forbidden):
        raise ValueError("Compiler, target and output overrides conflict with this pinned run")
    lock = json.loads((ROOT / "toolchain.lock.json").read_text())
    expected = json.loads((ROOT / "targets.json").read_text())
    data = Path(os.environ.get("CREUSOT_DATA_HOME",
                               Path.home() / ".local/share/creusot-v0.14.0/data")).resolve()
    path = os.pathsep.join([str(data / "bin"), str(data.parent / "cargo/bin"),
                            "/opt/homebrew/opt/rustup/bin", os.environ["PATH"]])
    env = dict(os.environ, CREUSOT_DATA_HOME=str(data), RUSTUP_TOOLCHAIN=lock["rust_toolchain"],
               RUSTUP_AUTO_INSTALL="0", CARGO_NET_OFFLINE="true", TMPDIR="/private/tmp", PATH=path,
               WHY3CONFIG=str(data / "creusot_why3.conf"),
               DUNE_DIR_LOCATIONS=f"why3find:lib:{data / 'share/why3find'}")
    launcher = shutil.which("cargo-creusot", path=env["PATH"])
    if launcher is None:
        raise ValueError("Put the pinned Creusot 0.14 launcher on PATH")
    tools_files = {
        "cargo-creusot": Path(launcher),
        "creusot-rustc": data / "toolchains" / lock["rust_toolchain"] / "bin/creusot-rustc",
        **{name: data / "bin" / name for name in ("why3", "why3find", "z3", "alt-ergo")},
        "why3-config": data / "creusot_why3.conf",
    }
    if {n: digest(p) for n, p in tools_files.items()} != lock["files_sha256"]:
        raise ValueError("Installed Creusot or prover files differ from the tool lock")
    models = data / "share/why3find/packages/creusot"
    if {p.name: digest(p) for p in (models / "creusot").glob("*.coma")} != lock["prelude_sha256"]:
        raise ValueError("Installed Creusot prelude differs from the tool lock")

    release_lock = json.loads((VERSION / "source.lock.json").read_text())
    release = VERSION / ".work/source"
    pinned.check(release, release_lock)
    patch = ROOT / "source.patch"
    check_add_only(patch.read_text())

    runs = ROOT / ".work/runs"
    runs.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix="run-", dir=runs))
    # Cargo reads config from the invocation directory and its ancestors: stay outside the repo.
    workspace = Path(tempfile.mkdtemp(prefix="ident-case-creusot-", dir="/private/tmp")) / "input"
    print(f"Evidence: {run}\nNeutral workspace: {workspace}", flush=True)

    def invoke(args, log=None, timeout=300):
        args = [str(a) for a in args]
        if log is None:
            return subprocess.check_output(args, cwd=workspace, env=env, text=True, timeout=timeout)
        with (run / log).open("w") as out:
            print("$", repr(args), file=out, flush=True)
            return subprocess.run(args, cwd=workspace, env=env, stdout=out,
                                  stderr=subprocess.STDOUT, timeout=timeout).returncode

    manifest = {"success": False, "workspace": str(workspace), "target": lock["target"],
                "rust_toolchain": lock["rust_toolchain"], "prover_cache": False}
    try:
        shutil.copytree(release, workspace)
        (workspace / "Cargo.toml.orig").unlink()
        for name in ("Cargo.toml", "Cargo.lock", "why3find.json"):
            shutil.copy2(ROOT / name, workspace / name)
        subprocess.run(["patch", "-p1", "-f", "-F", "0", "-i", str(patch)], cwd=workspace,
                       check=True, stdout=subprocess.DEVNULL)
        leftovers = [p for p in workspace.rglob("*") if p.suffix in (".orig", ".rej")]
        if leftovers:
            raise ValueError(f"Patch left backup or reject files: {leftovers}")
        metadata = json.loads(invoke(["cargo", "metadata", "--locked", "--offline",
                                      "--format-version", "1"]))
        (run / "cargo-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
        model = next(p for p in metadata["packages"] if p["name"] == "creusot-std")
        if model["version"] != lock["creusot_release"] or not (model["source"] or "").startswith("registry+"):
            raise ValueError("The resolved Creusot standard model must be the released registry crate")
        why3 = tools_files["why3"]
        libraries = Path(invoke([why3, "--print-libdir"]).strip())
        datadir = Path(invoke([why3, "--print-datadir"]).strip())
        tools = {p.resolve() for p in tools_files.values()}
        tools.update({Path(invoke(["rustup", "which", n]).strip()) for n in ("cargo", "rustc")})
        tools.update({Path(invoke(["rustup", "which", "--toolchain", lock["native_rust_toolchain"], n]).strip())
                      for n in ("cargo", "rustc")})
        tools.update({libraries / "why3server", *files(libraries / "plugins"),
                      *files(datadir / "stdlib"), *files(datadir / "drivers"), *files(models)})
        for package in metadata["packages"]:
            manifest_path = Path(package["manifest_path"])
            if manifest_path.parent != workspace:
                tools.update(files(manifest_path.parent))
        identity = invoke(["rustc", "-vV"])
        if f"host: {lock['target']}" not in identity:
            raise ValueError("The reviewed host is aarch64-apple-darwin")
        manifest["versions"] = {
            "rustc": identity.strip(),
            "cargo-creusot": invoke([tools_files["cargo-creusot"], "creusot", "version"]).splitlines()[0],
            **{n: invoke([tools_files[n], "--version"]).strip() for n in ("why3", "why3find", "z3", "alt-ergo")},
        }
        configs = [p / ".cargo" for p in (workspace, *workspace.parents)]
        configs.append(Path(env.get("CARGO_HOME", Path.home() / ".cargo")))
        maintained = {*files(ROOT / "scripts"), *files(ROOT / "probes"),
                      *(ROOT / n for n in ("Cargo.toml", "Cargo.lock", "source.patch", "targets.json",
                                           "why3find.json", "toolchain.lock.json", "AGENTS.md",
                                           "README.md", "specification.md", "correspondence.md")),
                      VERSION / "source.lock.json", REPO / "scripts/aeneas_management/source.py"}

        def snapshot():
            inherited = {d / n for d in configs for n in ("config", "config.toml") if (d / n).is_file()}
            excluded = {"target", "verif", "why3find.proofs", ".why3find"}
            staged = {p for child in workspace.iterdir() if child.name not in excluded
                      for p in ([child] if child.is_file() else files(child))}
            return {"inputs": hashes(maintained | staged | files(release) | inherited),
                    "tools": hashes(tools)}

        before = snapshot()
        (run / "inputs-before.json").write_text(json.dumps(before, indent=2) + "\n")
        manifest["compile_exit"] = invoke(["cargo", "creusot", "--only", "coma", "--", "--locked",
                                           "--offline"], "compile.log")
        if manifest["compile_exit"]:
            raise RuntimeError("Creusot compilation failed")
        output = workspace / "verif/ident_case_rlib"
        generated = {p.relative_to(output).with_suffix("").as_posix(): p for p in output.rglob("*.coma")}
        if generated.keys() != expected.keys():
            raise ValueError(f"Unexpected target inventory: {sorted(generated.keys() ^ expected.keys())}")
        # why3find exits non-zero while expected-open targets exist; acceptance is decided
        # per target below, so prover_exit is recorded but not required to be zero.
        manifest["prover_exit"] = invoke(
            [tools_files["why3find"], "prove", "--no-autodetect-provers", "--no-cache", "-s", "-j", "3",
             "--summary", "verif"], "proof.log", timeout=600)
        manifest["targets"] = {}
        ok = True
        for name, coma in sorted(generated.items()):
            session = coma.with_suffix("")
            why = subprocess.run([why3, "-C", tools_files["why3-config"], "prove", "-L", models, coma],
                                 cwd=workspace, env=env, capture_output=True, text=True,
                                 check=True, timeout=60).stdout
            roots = sorted(re.findall(r"^\s*goal ([^\s]+)\s+:", why, re.M))
            trees = (json.loads((session / "proof.json").read_text())["proofs"].get("Coma", {})
                     if (session / "proof.json").is_file() else {})
            xml = ({g.get("name"): g for g in ET.parse(session / "why3session.xml").findall(
                "./file/theory[@name='Coma']/goal")} if (session / "why3session.xml").is_file() else {})
            valid = [g for g in roots if tree_closed(trees.get(g)) and g in xml and xml_closed(xml[g])]
            if not roots or roots != expected[name]["roots"] or roots != sorted(trees) or roots != sorted(xml):
                raise ValueError(f"Unexpected Coma or proof-session root inventory: {name}")
            closed = roots == valid
            expectation = expected[name]["expect"]
            if expectation in ("closed", "no-claim"):
                meets = closed
            else:
                # An expected-open target must fail exactly at its recorded roots, each of
                # which must have a solver session entry that is not valid (not a timeout
                # of the whole run or a missing session).
                failing = expected[name]["failing_roots"]
                meets = (sorted(set(roots) - set(valid)) == sorted(failing)
                         and all(r in xml and not xml_closed(xml[r]) for r in failing))
            ok = ok and meets
            manifest["targets"][name] = {**expected[name], "roots": roots, "valid_roots": valid,
                                         "closed": closed, "meets_expectation": meets,
                                         "coma_sha256": digest(coma)}
        evidence = run / "verif"
        shutil.copytree(workspace / "verif", evidence)
        manifest["claims"] = sorted(n for n, t in manifest["targets"].items()
                                    if t["expect"] == "closed" and t["closed"])
        # Native evidence uses the locked native toolchain, debug and release, on the
        # release code (all Creusot additions are inert without cfg(creusot)).
        native = lock["native_rust_toolchain"]
        target_dir = run / "native-target"
        manifest["native_exit"] = max(
            invoke(["cargo", f"+{native}", "test", "--locked", "--offline", "--target-dir", target_dir],
                   "native-debug.log"),
            invoke(["cargo", f"+{native}", "test", "--release", "--locked", "--offline",
                    "--target-dir", target_dir], "native-release.log"))
        shutil.rmtree(target_dir, ignore_errors=True)
        pinned.check(release, release_lock)
        after = snapshot()
        (run / "inputs-after.json").write_text(json.dumps(after, indent=2) + "\n")
        manifest["inputs_unchanged"] = before["inputs"] == after["inputs"]
        manifest["tools_unchanged"] = before["tools"] == after["tools"]
        manifest["success"] = (ok and manifest["native_exit"] == 0 and bool(manifest["claims"])
                               and manifest["inputs_unchanged"] and manifest["tools_unchanged"])
    finally:
        (run / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    if not manifest["success"]:
        raise RuntimeError(f"Creusot run did not meet its expectations. See {run}")
    print(f"Creusot run passed: claims {manifest['claims']}", flush=True)


if __name__ == "__main__":
    main()
