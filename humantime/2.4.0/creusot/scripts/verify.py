#!/usr/bin/env python3.11
"""Run the humantime Creusot proofs and native comparisons from fresh local inputs."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[2]
sys.path.insert(0, str(REPO / "scripts"))
from aeneas_management import source as pinned


def read_json(path):
    return json.loads(path.read_text())


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def files(path):
    return {p for p in path.rglob("*") if p.is_file() and "__pycache__" not in p.parts}


def snapshot(paths):
    return {str(path): digest(path) for path in sorted(set(paths))}


def trees_closed(tree):
    if not isinstance(tree, dict):
        return False
    if isinstance(tree.get("prover"), str):
        return "children" not in tree
    children = tree.get("children")
    return (isinstance(tree.get("tactic"), str) and isinstance(children, list)
            and bool(children) and all(trees_closed(child) for child in children))


def xml_closed(goal):
    if goal.get("proved") != "true":
        return False
    return (
        any(proof.get("obsolete") != "true" and (result := proof.find("result")) is not None
            and result.get("status") == "valid" for proof in goal.findall("proof"))
        or any(transform.get("proved") == "true" and (children := transform.findall("goal"))
               and all(xml_closed(child) for child in children)
               for transform in goal.findall("transf"))
    )


def check_annotations(release, src):
    """Reject changes outside the enumerated Creusot annotations."""
    counts = {}
    original = files(release / "src")
    if {p.name for p in files(src)} != {p.name for p in original} | {"std_model.rs"}:
        raise ValueError("Source inventory differs from the release")
    for path in original:
        rows = (src / path.name).read_bytes().splitlines(keepends=True)
        kept = []
        inside = False
        for row in rows:
            if row.strip() == b"// creusot:begin":
                if inside:
                    raise ValueError("Nested proof block")
                inside = True
            elif row.strip() == b"// creusot:end":
                if not inside:
                    raise ValueError("Unexpected end of proof block")
                inside = False
            elif not inside and not re.fullmatch(rb"#\[cfg_attr\(creusot, .+\)\]", row.strip()):
                kept.append(row)
        if inside or b"".join(kept) != path.read_bytes():
            raise ValueError(f"Release correspondence failed for {path.name}")
        counts[path.name] = len(rows) - len(kept)
    return counts


def main():
    if sys.flags.optimize:
        raise ValueError("Run the evidence checker without Python optimization")
    overrides = {
        "RUSTC", "RUSTDOC", "RUSTFLAGS", "RUSTDOCFLAGS", "CARGO_ENCODED_RUSTFLAGS",
        "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CREUSOT_RUSTC",
        "CARGO_BUILD_TARGET", "CARGO_TARGET_DIR", "OUTPUT_DIR", "OUTPUT_FILE",
    }
    conflicting = sorted(name for name in overrides if os.environ.get(name))
    if conflicting:
        raise ValueError(f"Remove compiler, target or output overrides: {conflicting}")
    lock = read_json(ROOT / "toolchain.lock.json")
    parser = argparse.ArgumentParser()
    parser.add_argument("--inventory", action="store_true")
    parser.add_argument("--variant", default="release", choices=("release", "adapted-derive"))
    args = parser.parse_args()
    inventory = args.inventory
    variant = args.variant
    ledger = read_json(ROOT / "targets.json")[variant]
    expected = {k: v["roots"] for k, v in ledger.items() if v["expect"] == "proved"}
    release = ROOT.parent / ".work/source"
    release_lock_file = ROOT.parent / "source.lock.json"
    release_lock = read_json(release_lock_file)
    pinned.check(release, release_lock)
    base = Path.home() / ".local/share/creusot-v0.14.0"
    data = Path(os.environ.get("CREUSOT_DATA_HOME", base / "data")).resolve()
    env = dict(os.environ, CREUSOT_DATA_HOME=str(data), RUSTUP_TOOLCHAIN=lock["rust_toolchain"], CARGO_NET_OFFLINE="true",
               TMPDIR="/private/tmp", PATH=f"{data / 'bin'}:{data.parent / 'cargo/bin'}:{os.environ['PATH']}",
               WHY3CONFIG=str(data / "creusot_why3.conf"),
               DUNE_DIR_LOCATIONS=f"why3find:lib:{data / 'share/why3find'}")
    launcher = shutil.which("cargo-creusot", path=env["PATH"])
    if launcher is None:
        raise ValueError("Put the pinned Creusot 0.14 launcher on PATH")
    executables = {
        "cargo-creusot": Path(launcher),
        "creusot-rustc": data / "toolchains" / lock["rust_toolchain"] / "bin/creusot-rustc",
        **{name: data / "bin" / name for name in ("why3", "why3find", "z3", "alt-ergo")},
        "why3-config": data / "creusot_why3.conf",
    }
    if {name: digest(path) for name, path in executables.items()} != lock["files_sha256"]:
        raise ValueError("Installed Creusot or prover files differ from the reviewed tool lock")
    models = data / "share/why3find/packages/creusot"
    if {path.name: digest(path) for path in (models / "creusot").glob("*.coma")} != lock["prelude_sha256"]:
        raise ValueError("Installed Creusot prelude differs from the reviewed tool lock")

    runs = ROOT / ".work/runs"
    runs.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix="run-", dir=runs))
    print(run, flush=True)
    # Cargo resolves config from its invocation directory and ancestors.
    # Keep both invocation and manifest outside the repository's patch.
    workspace = Path(tempfile.mkdtemp(prefix="humantime-creusot-", dir="/private/tmp"))
    run.joinpath("workspace-path.txt").write_text(f"{workspace}\n")
    staged = set()
    for name in ("Cargo.toml", "Cargo.lock", "why3find.json"):
        shutil.copy2(ROOT / name, workspace / name)
        staged.add(workspace / name)
    counts = check_annotations(release, ROOT / "src")
    if variant == "adapted-derive":
        from adapt_derives import adapt
        adapt(ROOT / "src", workspace / "src")
        staged.update(files(workspace / "src"))
    for name in (("native",) if variant == "adapted-derive" else ("src", "native")):
        shutil.copytree(ROOT / name, workspace / name)
        staged.update(files(workspace / name))

    native_script = workspace / "scripts/native-comparison.sh"
    native_script.parent.mkdir()
    shutil.copy2(ROOT / "scripts/native-comparison.sh", native_script)
    staged.add(native_script)
    shutil.copy2(ROOT / "scripts/adapt_derives.py", workspace / "scripts")
    staged.add(workspace / "scripts/adapt_derives.py")
    staged_hashes = snapshot(staged)

    def run_command(args, log=None, *, command_env=env, timeout=600):
        result = subprocess.run(args, cwd=workspace, env=command_env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
        if log:
            (run / log).write_text(result.stdout + result.stderr)
        else:
            result.check_returncode()
        return result

    manifest = {
        "status": "incomplete",
        "target": lock["target"],
        "variant": variant,
        "annotation_only_added_lines": counts,
        "prover_cache": False,
        "why3": {key: str(executables[key]) for key in ("why3", "why3-config")},
        "model_dir": str(models),
    }
    try:
        why3 = executables["why3"]
        why3find = executables["why3find"]
        rust_toolchain = lock["rust_toolchain"]
        native_toolchain = lock["native_rust_toolchain"]
        versions = {
            "rustc": run_command(["rustc", "-vV"]).stdout.strip(),
            "rustc-native": run_command(["rustc", f"+{native_toolchain}", "-vV"]).stdout.strip(),
            "cargo-creusot": run_command(["cargo", "creusot", "version"]).stdout.strip(),
            **{name: run_command([executables[name], "--version"]).stdout.strip()
               for name in ("why3", "why3find", "z3", "alt-ergo")},
        }
        if not versions["cargo-creusot"].startswith("cargo-creusot 0.14.0\n"):
            raise ValueError("Unexpected Creusot version")
        if f"host: {lock['target']}" not in versions["rustc"]:
            raise ValueError("The reviewed host is aarch64-apple-darwin")
        versions["cargo-creusot"] = versions["cargo-creusot"].splitlines()[0]
        manifest["versions"] = versions
        metadata = json.loads(run_command(
            ["cargo", "metadata", "--format-version", "1", "--locked", "--offline"]).stdout)
        write_json(run / "metadata.json", metadata)
        selected = {p["name"]: p["version"] for p in metadata["packages"]}
        for name in ("creusot-std", "creusot-std-proc", "pearlite-syn"):
            if selected.get(name) != "0.14.0":
                raise ValueError(f"Unexpected selected {name} version")
        libraries = Path(run_command([why3, "--print-libdir"]).stdout.strip())
        datadir = Path(run_command([why3, "--print-datadir"]).stdout.strip())
        tool_files = {path.resolve() for path in executables.values()}
        sysroot = Path(run_command(["rustc", "--print", "sysroot"]).stdout.strip())
        tool_files.update((sysroot / "lib").glob("librustc_driver*.dylib"))
        tool_files.update((sysroot / "lib").glob("libLLVM*.dylib"))
        rust_source = sysroot / "lib/rustlib/src/rust/library"
        for source in ("alloc/src/string.rs", "std/src/time.rs", "core/src/time.rs", "core/src/char/methods.rs", "core/src/num/niche_types.rs"):
            tool_files.add(rust_source / source)
        tool_files.update({libraries / "why3server", *files(libraries / "plugins"),
                           *files(datadir / "stdlib"), *files(datadir / "drivers"), *files(models)})
        for channel in (rust_toolchain, native_toolchain):
            for name in ("cargo", "rustc"):
                tool_files.add(Path(run_command(["rustup", "which", "--toolchain", channel, name]).stdout.strip()))
        locked_packages = {
            (pkg["name"], pkg["version"]): pkg
            for pkg in tomllib.loads((workspace / "Cargo.lock").read_text())["package"]
        }
        package_dirs = set()
        for package in metadata["packages"]:
            manifest_path = Path(package["manifest_path"])
            if manifest_path.parent != workspace:
                source = manifest_path.parent
                package_dirs.add(source)
                if package["name"] in ("creusot-std", "creusot-std-proc", "pearlite-syn"):
                    key = package["name"], package["version"]
                    archive = source.parents[2] / "cache" / source.parent.name / f"{source.name}.crate"
                    if digest(archive) != locked_packages[key]["checksum"]:
                        raise ValueError(f"Cargo archive differs from its lock checksum: {archive}")
                    with tempfile.TemporaryDirectory(prefix="humantime-dependency-") as extracted:
                        unpacked = Path(extracted)
                        pinned.extract_archive(archive, unpacked, source.name)
                        installed = pinned.inventory(source)
                        installed.pop(".cargo-ok", None)
                        if installed != pinned.inventory(unpacked):
                            raise ValueError(f"Cargo's selected proof model differs from its archive: {source}")
                    tool_files.add(archive)
        config_paths = [*(path / ".cargo" for path in (workspace, *workspace.parents)),
                        Path(env.get("CARGO_HOME", str(Path.home() / ".cargo")))]
        input_files = {release_lock_file, *files(release), *staged,
                       REPO / "scripts/aeneas_management/source.py",
                       REPO / "scripts/aeneas_management/__init__.py"}
        input_files.update(ROOT / name for name in (
            "Cargo.toml", "Cargo.lock", "why3find.json", "toolchain.lock.json", "specification.md",
            "AGENTS.md", "README.md", "correspondence.md", "assumptions.md"))
        input_files.add(ROOT / "targets.json")
        input_files.update(files(ROOT / "publication"))
        input_files.add(ROOT / "proofs.toml")
        archive = ROOT.parent / ".work/cache" / (release_lock["sha256"] + ".crate")
        input_files.add(archive)
        if digest(archive) != release_lock["sha256"]:
            raise ValueError("Release archive checksum mismatch")

        def fingerprint():
            maintained = set().union(*(files(ROOT / name) for name in ("src", "scripts", "native")))
            dependencies = set().union(*(files(path) for path in package_dirs))
            observed_staged = {workspace / name for name in ("Cargo.toml", "Cargo.lock", "why3find.json")}
            observed_staged.update(files(workspace / "src") | files(workspace / "native") | files(workspace / "scripts"))
            if observed_staged != staged:
                raise ValueError("The staged input inventory changed")
            configs = {directory / name for directory in config_paths for name in ("config", "config.toml")
                       if (directory / name).is_file()}
            if snapshot(staged) != staged_hashes:
                raise ValueError("Staged inputs changed")
            for path in staged:
                if variant == "adapted-derive" and path.parent == workspace / "src":
                    continue
                if digest(path) != digest(ROOT / path.relative_to(workspace)):
                    raise ValueError(f"Staged copy changed: {path}")
            return {"inputs": snapshot(input_files | maintained | configs),
                    "tools": snapshot(tool_files | dependencies)}

        before = fingerprint()
        write_json(run / "inputs-before.json", before)
        retained = run / "workspace-inputs"
        for path in staged:
            copy = retained / path.relative_to(workspace)
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, copy)
            if digest(copy) != before["inputs"][str(path)]:
                raise ValueError(f"Retained copy differs from staged input: {copy}")
        compile_result = run_command(
            ["cargo", "creusot", "--only", "coma", "--", "--lib", "--locked", "--offline"], "compile.log")
        manifest["compile_exit"] = compile_result.returncode
        if compile_result.returncode:
            raise ValueError("Creusot compilation failed")
        generated_root = workspace / "verif/humantime_rlib"
        generated = {p.relative_to(generated_root).with_suffix("").as_posix(): p
                     for p in sorted(generated_root.rglob("*.coma"))}
        if not generated or set(generated.values()) != set((workspace / "verif").rglob("*.coma")):
            raise ValueError("Missing or unexpected Coma modules")
        def root_names(coma):
            why = run_command([why3, "-C", executables["why3-config"], "prove", "-L", models, coma]).stdout
            return sorted(re.findall(r"^\s*goal ([^\s]+)\s+:", why, re.M))
        with ThreadPoolExecutor(max_workers=4) as pool:
            draft = dict(zip(generated, pool.map(root_names, generated.values()), strict=True))
        if inventory:
            write_json(run / "draft.json", draft)
            manifest["status"] = "inventory-only"
            return 0
        if draft != {name: entry["roots"] for name, entry in ledger.items()}:
            write_json(run / "draft.json", draft)
            raise ValueError("Unexpected generated inventory")
        if not expected or any(entry["expect"] not in ("open", "proved") for entry in ledger.values()):
            raise ValueError("Invalid target classification")
        manifest["generated_module_count"] = len(draft)
        manifest["generated_root_count"] = sum(map(len, draft.values()))
        manifest["unselected"] = sorted(ledger.keys() - expected.keys())
        selected = {k: generated[k] for k in expected}

        translated = snapshot(generated.values())
        proof_result = run_command(
            [why3find, "prove", "--no-autodetect-provers", "--no-cache", "-s", "-j", "3", "--summary",
             *selected.values()], "proof.log", timeout=900)
        manifest["prove_exit"] = proof_result.returncode
        manifest["targets"] = {}
        for name, coma in selected.items():
            roots = draft[name]
            session = coma.with_suffix("")
            tree_path = session / "proof.json"
            xml_path = session / "why3session.xml"
            trees = read_json(tree_path)["proofs"]["Coma"] if tree_path.is_file() else {}
            goals = ET.parse(xml_path).findall("./file/theory[@name='Coma']/goal")
            xml = {goal.get("name"): goal for goal in goals}
            if len(xml) != len(goals):
                raise ValueError(f"Duplicate Why3 root in {name}")
            valid = [root for root in roots if trees_closed(trees.get(root))
                     and root in xml and xml_closed(xml[root])]
            manifest["targets"][name] = {
                "expected_roots": expected[name], "roots": roots, "valid_roots": valid,
                "closed": (bool(roots)
                           and roots == expected[name]
                           and roots == sorted(trees) == sorted(xml) == valid),
            }
        if translated != snapshot((workspace / "verif").rglob("*.coma")):
            raise ValueError("Coma modules changed during solving")
        evidence = run / "verif"
        shutil.copytree(workspace / "verif", evidence)
        manifest["generated_sha256"] = {p.relative_to(run).as_posix(): digest(p)
                                        for p in sorted(files(evidence))}
        manifest["root_count"] = sum(len(target["roots"]) for target in manifest["targets"].values())
        manifest["closed_root_count"] = sum(len(target["valid_roots"]) for target in manifest["targets"].values())

        if variant == "release":
            native = run_command(["bash", native_script, archive], "native-tests.log")
            manifest["native_test_exit"] = native.returncode
            manifest["native_log_sha256"] = digest(run / "native-tests.log")
            manifest["native_status"] = "passed" if native.returncode == 0 else "failed"
        else:
            manifest["native_status"] = "separate"
        check_annotations(release, ROOT / "src")
        pinned.check(release, release_lock)
        after = fingerprint()
        write_json(run / "inputs-after.json", after)
        manifest["inputs_unchanged"] = before == after
        if (manifest["inputs_unchanged"] and not proof_result.returncode
                and manifest["root_count"] > 0
                and all(target["closed"] for target in manifest["targets"].values())):
            manifest["status"] = "proved"
    except (ValueError, OSError, ET.ParseError, subprocess.SubprocessError) as failure:
        manifest["error"] = str(failure)
    finally:
        write_json(run / "result.json", manifest)
    print(manifest.get("error", manifest["status"]), manifest.get("closed_root_count"),
          "of", manifest.get("root_count"), "roots, native", manifest.get("native_status"))
    return 0 if manifest["status"] == "proved" and manifest["native_status"] in ("passed", "separate") else 1


if __name__ == "__main__":
    raise SystemExit(main())
