#!/usr/bin/env python3.11
"""Run the anstyle-parse 1.0.1 Creusot proofs, the source-correspondence check and the native
comparison from fresh local inputs."""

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
    if sys.argv[1:] not in ([], ["--inventory"]):
        raise ValueError("Usage: verify.py [--inventory]")
    inventory = sys.argv[1:] == ["--inventory"]
    target_file = {} if inventory else read_json(ROOT / "targets.json")
    expected = target_file.get("targets", {})
    excluded = target_file.get("excluded", {})
    if set(expected) & set(excluded):
        raise ValueError("A module is both a target and excluded")
    release = ROOT.parent / ".work/source"
    release_lock_file = ROOT.parent / "source.lock.json"
    release_lock = read_json(release_lock_file)
    pinned.check(release, release_lock)
    archive = ROOT.parent / ".work/cache" / (release_lock["sha256"] + ".crate")
    if digest(archive) != release_lock["sha256"]:
        raise ValueError("The distribution archive differs from its locked checksum")
    # utf8parse 0.2.2 is pinned by the release Cargo.lock; the annotated copy embeds it.
    release_packages = tomllib.loads((release / "Cargo.lock").read_text())["package"]
    utf8parse_sum = next(p["checksum"] for p in release_packages
                         if p["name"] == "utf8parse" and p["version"] == "0.2.2")
    utf8parse_archive = (Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
                         / "registry/cache/index.crates.io-1949cf8c6b5b557f/utf8parse-0.2.2.crate")
    if digest(utf8parse_archive) != utf8parse_sum:
        raise ValueError("The utf8parse archive differs from the release lock checksum")
    base = Path.home() / ".local/share/creusot-v0.14.0"
    data = Path(os.environ.get("CREUSOT_DATA_HOME", base / "data")).resolve()
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
    # The Homebrew rustup proxies must precede ~/.cargo/bin (creusot-rustc driver loading).
    rustup_bins = (Path("/opt/homebrew/opt/rustup/bin"), cargo_home / "bin")
    path = os.pathsep.join(map(str, (data / "bin", data.parent / "cargo/bin", *rustup_bins, os.environ["PATH"])))
    env = dict(os.environ, CREUSOT_DATA_HOME=str(data), RUSTUP_TOOLCHAIN=lock["rust_toolchain"], CARGO_NET_OFFLINE="true",
               RUSTUP_AUTO_INSTALL="0", TMPDIR="/private/tmp", PATH=path,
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
    workspace = Path(tempfile.mkdtemp(prefix="anstyle-parse-creusot-", dir="/private/tmp"))
    run.joinpath("workspace-path.txt").write_text(f"{workspace}\n")
    staged = set()
    cargo_inputs = ("Cargo.toml", "Cargo.lock", "why3find.json")
    for name in cargo_inputs:
        shutil.copy2(ROOT / name, workspace / name)
        staged.add(workspace / name)
    for name in ("src", "native"):
        shutil.copytree(ROOT / name, workspace / name)
        staged.update(files(workspace / name))

    native_script = workspace / "scripts/native-comparisons.sh"
    correspondence_script = workspace / "scripts/check-correspondence.py"
    native_script.parent.mkdir()
    for script in (native_script, correspondence_script):
        shutil.copy2(ROOT / "scripts" / script.name, script)
        staged.add(script)

    def correspondence(log):
        result = run_command([sys.executable, "-I", correspondence_script, workspace / "src", archive,
                              utf8parse_archive, "--json", run / f"{log}.json"], f"{log}.log")
        if result.returncode:
            raise ValueError(f"Source correspondence check failed ({log})")
        return read_json(run / f"{log}.json")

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
            package = next(p for p in metadata["packages"] if p["name"] == name)
            if selected.get(name) != "0.14.0" or not (package["source"] or "").startswith("registry+"):
                raise ValueError(f"Unexpected selected {name} version")
        libraries = Path(run_command([why3, "--print-libdir"]).stdout.strip())
        datadir = Path(run_command([why3, "--print-datadir"]).stdout.strip())
        tool_files = {path.resolve() for path in executables.values()}
        sysroot = Path(run_command(["rustc", "--print", "sysroot"]).stdout.strip())
        tool_files.update((sysroot / "lib").glob("librustc_driver*.dylib"))
        tool_files.update((sysroot / "lib").glob("libLLVM*.dylib"))
        rust_source = sysroot / "lib/rustlib/src/rust/library"
        for source in ("core/src/num/uint_macros.rs", "core/src/char/methods.rs",
                       "core/src/char/mod.rs", "core/src/char/convert.rs", "core/src/array/mod.rs",
                       "core/src/default.rs", "core/src/tuple.rs", "alloc/src/vec/mod.rs",
                       "core/src/option.rs"):
            tool_files.add(rust_source / source)
        tool_files.update({libraries / "why3server", *files(libraries / "plugins"),
                           *files(datadir / "stdlib"), *files(datadir / "drivers"), *files(models)})
        for channel in (rust_toolchain, native_toolchain):
            for name in ("cargo", "rustc"):
                tool_files.add(Path(run_command(["rustup", "which", "--toolchain", channel, name]).stdout.strip()))
        for name, channel in (("rustc", rust_toolchain), ("rustc-native", native_toolchain)):
            compiler = run_command(["rustup", "which", "--toolchain", channel, "rustc"]).stdout.strip()
            if versions[name] != run_command([compiler, "-vV"]).stdout.strip():
                raise ValueError(f"PATH resolved {name} outside the locked toolchain")
        tool_files.add(Path(shutil.which("rustup", path=env["PATH"])).resolve())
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
                    package_archive = source.parents[2] / "cache" / source.parent.name / f"{source.name}.crate"
                    if digest(package_archive) != locked_packages[key]["checksum"]:
                        raise ValueError(f"Cargo archive differs from its lock checksum: {package_archive}")
                    with tempfile.TemporaryDirectory(prefix="anstyle-parse-dependency-") as extracted:
                        unpacked = Path(extracted)
                        pinned.extract_archive(package_archive, unpacked, source.name)
                        installed = pinned.inventory(source)
                        installed.pop(".cargo-ok", None)
                        if installed != pinned.inventory(unpacked):
                            raise ValueError(f"Cargo's selected proof model differs from its archive: {source}")
                    tool_files.add(package_archive)
        config_paths = [*(path / ".cargo" for path in (workspace, *workspace.parents)),
                        Path(env.get("CARGO_HOME", str(Path.home() / ".cargo")))]
        input_files = {release_lock_file, archive, utf8parse_archive, *files(release), *staged,
                       *files(ROOT / "probes"),
                       REPO / "scripts/aeneas_management/source.py",
                       REPO / "scripts/aeneas_management/__init__.py"}
        input_files.update(ROOT / name for name in (
            "Cargo.toml", "Cargo.lock", "why3find.json", "toolchain.lock.json", "specification.md",
            "AGENTS.md", "README.md", "correspondence.md", "assumptions.md"))
        if not inventory:
            input_files.add(ROOT / "targets.json")

        def fingerprint():
            maintained = set().union(*(files(ROOT / name) for name in ("src", "scripts", "native")))
            dependencies = set().union(*(files(path) for path in package_dirs))
            observed_staged = {workspace / name for name in cargo_inputs}
            observed_staged.update(files(workspace / "src") | files(workspace / "native") | files(workspace / "scripts"))
            if observed_staged != staged:
                raise ValueError("The staged input inventory changed")
            configs = {directory / name for directory in config_paths for name in ("config", "config.toml")
                       if (directory / name).is_file()}
            for path in staged:
                relative = path.relative_to(workspace)
                original = ROOT / relative
                if digest(path) != digest(original):
                    raise ValueError(f"Staged copy changed: {path}")
            return {"inputs": snapshot(input_files | maintained | configs),
                    "tools": snapshot(tool_files | dependencies)}

        before = fingerprint()
        write_json(run / "inputs-before.json", before)
        manifest["correspondence_before"] = not correspondence("correspondence-before")["failures"]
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
        generated_root = workspace / "verif/anstyle_parse_rlib"
        generated = {p.relative_to(generated_root).with_suffix("").as_posix(): p
                     for p in sorted(generated_root.rglob("*.coma"))}
        if not generated or set(generated.values()) != set((workspace / "verif").rglob("*.coma")):
            raise ValueError("Missing or unexpected Coma modules")
        def root_names(coma):
            result = subprocess.run([why3, "-C", executables["why3-config"], "prove", "-L", models, coma],
                                    cwd=workspace, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.PIPE, timeout=600)
            if result.returncode:
                # Recorded per module; an unparsable target module fails the run below.
                return {"error": (result.stdout + result.stderr).strip().splitlines()[-1:]}
            return sorted(re.findall(r"^\s*goal ([^\s]+)\s+:", result.stdout, re.M))
        with ThreadPoolExecutor(max_workers=4) as pool:
            draft = dict(zip(generated, pool.map(root_names, generated.values()), strict=True))
        if inventory:
            write_json(run / "draft.json", draft)
            manifest["status"] = "inventory-only"
            return 0
        broken = sorted(name for name in expected if isinstance(draft[name], dict))
        if broken:
            raise ValueError(f"Target modules that Why3 cannot parse: {broken}")
        if generated.keys() != expected.keys() | excluded.keys():
            raise ValueError("Unexpected verification module inventory: "
                             f"{generated.keys() ^ (expected.keys() | excluded.keys())}")
        # Excluded modules are generated but not proved and not claimed (see targets.json).
        manifest["excluded"] = {name: {"reason": excluded[name], "roots": draft[name]}
                                for name in sorted(excluded)}

        translated = snapshot(generated.values())
        proof_result = run_command(
            [why3find, "prove", "--no-autodetect-provers", "--no-cache", "-s", "-j", "4", "--summary",
             *(generated[name] for name in sorted(expected))], "proof.log", timeout=1800)
        manifest["prove_exit"] = proof_result.returncode
        manifest["targets"] = {}
        for name in sorted(expected):
            coma = generated[name]
            roots = draft[name]
            session = coma.with_suffix("")
            tree_path = session / "proof.json"
            xml_path = session / "why3session.xml"
            trees = read_json(tree_path)["proofs"]["Coma"] if tree_path.is_file() else {}
            xml = {goal.get("name"): goal for goal in ET.parse(xml_path).findall(
                "./file/theory[@name='Coma']/goal")} if xml_path.is_file() else {}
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

        native = run_command(["bash", native_script, archive, utf8parse_archive], "native-tests.log",
                             timeout=1800)
        manifest["native_test_exit"] = native.returncode
        manifest["native_log_sha256"] = digest(run / "native-tests.log")
        manifest["native_status"] = "passed" if native.returncode == 0 else "failed"
        manifest["correspondence_after"] = not correspondence("correspondence-after")["failures"]
        pinned.check(release, release_lock)
        after = fingerprint()
        write_json(run / "inputs-after.json", after)
        manifest["inputs_unchanged"] = before == after
        if (manifest["inputs_unchanged"] and not proof_result.returncode
                and manifest["correspondence_before"] and manifest["correspondence_after"]
                and manifest["root_count"] > 0
                and all(target["closed"] for target in manifest["targets"].values())):
            manifest["status"] = "proved"
    except (ValueError, OSError, subprocess.SubprocessError) as failure:
        manifest["error"] = str(failure)
    finally:
        write_json(run / "result.json", manifest)
    print(manifest.get("error", manifest["status"]), manifest.get("closed_root_count"),
          "of", manifest.get("root_count"), "roots, native", manifest.get("native_status"))
    return 0 if manifest["status"] == "proved" and manifest["native_status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
