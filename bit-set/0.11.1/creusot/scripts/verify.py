#!/usr/bin/env python3.11
"""Run the bit-set 0.11.1 Creusot proofs and the native differential test from fresh inputs.

Adapted from clap_lex/1.1.2/creusot/scripts/verify.py.  Stages:
  1. pinned inputs: release source lock and archive, bit-vec 0.10.1 archive and its
     extracted registry source, vendored-body correspondence (scripts/vendor.py);
  2. tool lock: Creusot 0.14.0 launcher, creusot-rustc, Why3, why3find, provers,
     Why3 config and Creusot prelude hashes;
  3. fresh neutral workspace under /private/tmp (no ancestor .cargo/config.toml);
  4. `cargo creusot --only coma`, goal inventory against targets.json;
  5. `why3find prove --no-cache`, every expected root closed in both proof.json
     and why3session.xml;
  6. native differential test (debug and release) as a separate stage;
  7. input/tool fingerprints before and after.
"""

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
sys.path.insert(0, str(ROOT / "scripts"))
from aeneas_management import source as pinned
import vendor

BIT_VEC_SHA256 = "5727b15fa97d4f4fee0a3b7c3d550ed0269f54329207b86388de918604e31269"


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


def check_registry_source(archive, source, checksum, prefix):
    if digest(archive) != checksum:
        raise ValueError(f"Registry archive differs from its pinned checksum: {archive}")
    with tempfile.TemporaryDirectory(prefix="bit-set-dependency-") as extracted:
        unpacked = Path(extracted)
        pinned.extract_archive(archive, unpacked, prefix)
        installed = pinned.inventory(source)
        installed.pop(".cargo-ok", None)
        if installed != pinned.inventory(unpacked):
            raise ValueError(f"Extracted registry source differs from its archive: {source}")


def main():
    if sys.flags.optimize:
        raise ValueError("Run the evidence checker without Python optimization")
    overrides = {
        "RUSTC", "RUSTDOC", "RUSTFLAGS", "RUSTDOCFLAGS", "CARGO_ENCODED_RUSTFLAGS",
        "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER", "CREUSOT_RUSTC",
        "CARGO_BUILD_TARGET", "CARGO_TARGET_DIR", "OUTPUT_DIR", "OUTPUT_FILE",
        "CARGO_BUILD_RUSTFLAGS", "CARGO_BUILD_RUSTC", "CARGO_BUILD_RUSTC_WRAPPER",
        "CARGO_BUILD_RUSTC_WORKSPACE_WRAPPER", "CARGO_BUILD_RUSTDOCFLAGS",
    }
    conflicting = sorted(name for name in overrides if os.environ.get(name))
    conflicting += sorted(name for name, value in os.environ.items() if value and (
        re.fullmatch(r"CARGO_TARGET_.+_(RUSTFLAGS|LINKER|RUNNER)", name) or name.startswith("CARGO_PROFILE_")))
    if conflicting:
        raise ValueError(f"Remove compiler, target or output overrides: {conflicting}")
    if sys.argv[1:] not in ([], ["--inventory"], ["--quick-open"], ["--release"]):
        raise ValueError("Usage: verify.py [--inventory | --quick-open | --release]")
    optimized = sys.argv[1:] == ["--release"]
    inventory = sys.argv[1:] == ["--inventory"]
    lock = read_json(ROOT / "toolchain.lock.json")
    targets = {} if inventory else read_json(ROOT / "targets.json")
    expected = {} if inventory else targets["closed"]
    expected_open = {} if inventory else targets.get("open", {})
    if optimized:
        # The release configuration must discharge both trait refinements.
        if set(expected_open) != {
            "bit_vec/impl_Clone_for_BitVec_u32/clone_from__refines",
            "set/impl_Clone_for_BitSet_u32/clone_from__refines",
        }:
            raise ValueError("Review the release refinement inventory")
        expected.update({k: v["roots"] for k, v in expected_open.items()})
        expected_open = {}

    release = ROOT.parent / ".work/source"
    release_lock_file = ROOT.parent / "source.lock.json"
    release_lock = read_json(release_lock_file)
    pinned.check(release, release_lock)
    archive = ROOT.parent / ".work/cache" / (release_lock["sha256"] + ".crate")
    if digest(archive) != release_lock["sha256"]:
        raise ValueError("The distribution archive differs from its locked checksum")
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
    registry = "index.crates.io-1949cf8c6b5b557f"
    bit_vec_archive = cargo_home / "registry/cache" / registry / "bit-vec-0.10.1.crate"
    bit_vec_source = cargo_home / "registry/src" / registry / "bit-vec-0.10.1"
    if Path(vendor.CFG["bit_vec_source"]).expanduser().resolve() != (bit_vec_source / "src").resolve():
        raise ValueError("vendor.json names a different bit-vec source directory")
    check_registry_source(bit_vec_archive, bit_vec_source, BIT_VEC_SHA256, "bit-vec-0.10.1")
    if vendor.check() != 0:
        raise ValueError("Vendored bodies differ from the release beyond the enumerated annotations/adaptations")

    base = Path.home() / ".local/share/creusot-v0.14.0"
    data = Path(os.environ.get("CREUSOT_DATA_HOME", base / "data")).resolve()
    rustup_bins = (cargo_home / "bin", Path("/opt/homebrew/opt/rustup/bin"))
    path = os.pathsep.join(map(str, (data / "bin", data.parent / "cargo/bin", *rustup_bins, os.environ["PATH"])))
    env = dict(os.environ, CREUSOT_DATA_HOME=str(data), RUSTUP_TOOLCHAIN=lock["rust_toolchain"],
               CARGO_NET_OFFLINE="true", TMPDIR="/private/tmp", PATH=path,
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
    if {name: digest(p) for name, p in executables.items()} != lock["files_sha256"]:
        raise ValueError("Installed Creusot or prover files differ from the reviewed tool lock")
    models = data / "share/why3find/packages/creusot"
    if {p.name: digest(p) for p in (models / "creusot").glob("*.coma")} != lock["prelude_sha256"]:
        raise ValueError("Installed Creusot prelude differs from the reviewed tool lock")

    runs = ROOT / ".work/runs"
    runs.mkdir(parents=True, exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix="run-", dir=runs))
    print(run, flush=True)
    # Cargo resolves config from its invocation directory and ancestors; keep both
    # the invocation and the manifest outside the repository's creusot-std patch.
    workspace = Path(tempfile.mkdtemp(prefix="bit-set-creusot-", dir="/private/tmp"))
    run.joinpath("workspace-path.txt").write_text(f"{workspace}\n")
    staged = set()
    cargo_inputs = ("Cargo.toml", "Cargo.lock", "why3find.json")
    for name in cargo_inputs:
        shutil.copy2(ROOT / name, workspace / name)
        staged.add(workspace / name)
    for name in ("src", "tests"):
        shutil.copytree(ROOT / name, workspace / name)
        staged.update(files(workspace / name))

    # In release mode the debug assertion is inactive. Prove the stronger
    # contract for arbitrary sources. Export Clone's old-value resolution
    # guarantee from BitVec so BitSet can use it across the module boundary.
    annotations = {
        Path("src/bit_vec/mod.rs"): b"    #[requires(source.valid())] //@\n",
        Path("src/set.rs"): b"    #[requires(other.valid())] //@\n",
    } if optimized else {}

    def staged_bytes(relative):
        data = (ROOT / relative).read_bytes()
        if relative in annotations:
            line = annotations[relative]
            if data.count(line) != 1 or not re.match(
                rb"    #\[ensures\([^\n]+\)\] //@\n    fn clone_from\(",
                data.partition(line)[2],
            ):
                raise ValueError(f"Unexpected clone_from annotation in {relative}")
            data = data.replace(line, b"    #[ensures(resolve(*self))] //@\n")
        return data

    for relative in annotations:
        (workspace / relative).write_bytes(staged_bytes(relative))

    def run_command(args, log=None, *, timeout=900):
        result = subprocess.run(args, cwd=workspace, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
        if log:
            (run / log).write_text(result.stdout + result.stderr)
        else:
            result.check_returncode()
        return result

    manifest = {
        "status": "incomplete",
        "cargo_profile": "release" if optimized else "dev",
        "target": lock["target"],
        "prover_cache": False,
        "why3": {key: str(executables[key]) for key in ("why3", "why3-config")},
        "model_dir": str(models),
        "native_status": "not-run",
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
        for name, version in (("creusot-std", "0.14.0"), ("creusot-std-proc", "0.14.0"),
                              ("pearlite-syn", "0.14.0"), ("bit-set", "0.11.1"), ("bit-vec", "0.10.1")):
            package = next(p for p in metadata["packages"] if p["name"] == name)
            if selected.get(name) != version or not (package["source"] or "").startswith("registry+"):
                raise ValueError(f"Unexpected selected {name} version or source")
        libraries = Path(run_command([why3, "--print-libdir"]).stdout.strip())
        datadir = Path(run_command([why3, "--print-datadir"]).stdout.strip())
        tool_files = {p.resolve() for p in executables.values()}
        sysroot = Path(run_command(["rustc", "--print", "sysroot"]).stdout.strip())
        tool_files.update((sysroot / "lib").glob("librustc_driver*.dylib"))
        tool_files.update((sysroot / "lib").glob("libLLVM*.dylib"))
        rust_source = sysroot / "lib/rustlib/src/rust/library"
        for source in ("core/src/num/uint_macros.rs", "core/src/iter/traits/iterator.rs",
                       "core/src/iter/sources/repeat.rs", "core/src/iter/adapters/take.rs",
                       "core/src/slice/mod.rs", "core/src/slice/iter.rs", "core/src/option.rs",
                       "alloc/src/vec/mod.rs"):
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
                if package["name"] in ("creusot-std", "creusot-std-proc", "pearlite-syn", "bit-set", "bit-vec"):
                    key = package["name"], package["version"]
                    package_archive = source.parents[2] / "cache" / source.parent.name / f"{source.name}.crate"
                    check_registry_source(package_archive, source, locked_packages[key]["checksum"], source.name)
                    tool_files.add(package_archive)
        config_paths = [*(p / ".cargo" for p in (workspace, *workspace.parents)),
                        Path(env.get("CARGO_HOME", str(Path.home() / ".cargo")))]
        input_files = {release_lock_file, archive, bit_vec_archive, *files(release), *files(bit_vec_source), *staged,
                       ROOT.parent / "aeneas/profiles/default/specification.md",
                       REPO / "scripts/aeneas_management/source.py",
                       REPO / "scripts/aeneas_management/__init__.py"}
        input_files.update(ROOT / name for name in (
            "Cargo.toml", "Cargo.lock", "why3find.json", "toolchain.lock.json", "specification.md",
            "assumptions.md", "AGENTS.md", "README.md", "correspondence.md"))
        if not inventory:
            input_files.add(ROOT / "targets.json")

        def fingerprint():
            maintained = set().union(*(files(ROOT / name) for name in ("src", "scripts", "tests")))
            dependencies = set().union(*(files(p) for p in package_dirs))
            observed = {workspace / name for name in cargo_inputs}
            observed.update(files(workspace / "src") | files(workspace / "tests"))
            if observed != staged:
                raise ValueError("The staged input inventory changed")
            configs = {directory / name for directory in config_paths for name in ("config", "config.toml")
                       if (directory / name).is_file()}
            for p in staged:
                if p.read_bytes() != staged_bytes(p.relative_to(workspace)):
                    raise ValueError(f"Staged copy changed: {p}")
            return {"inputs": snapshot(input_files | maintained | configs),
                    "tools": snapshot(tool_files | dependencies)}

        before = fingerprint()
        write_json(run / "inputs-before.json", before)
        retained = run / "workspace-inputs"
        for p in staged:
            copy = retained / p.relative_to(workspace)
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(p, copy)
            if digest(copy) != before["inputs"][str(p)]:
                raise ValueError(f"Retained copy differs from staged input: {copy}")
        cargo_flags = ["--release"] if optimized else []
        compile_result = run_command(
            ["cargo", "creusot", "--only", "coma", "--", "--lib", *cargo_flags, "--locked", "--offline"], "compile.log")
        manifest["compile_exit"] = compile_result.returncode
        if compile_result.returncode:
            raise ValueError("Creusot compilation failed")
        generated_root = workspace / "verif/bit_set_rlib"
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
        if expected.keys() & expected_open.keys():
            raise ValueError("A module is listed both as closed and open")
        if generated.keys() != expected.keys() | expected_open.keys():
            raise ValueError(f"Unexpected verification target inventory: "
                             f"{sorted(generated.keys() ^ (expected.keys() | expected_open.keys()))}")

        translated = snapshot(generated.values())
        # Keep the reviewed search budget for every required proof. During
        # iteration, spend less time on the explicitly unclaimed open modules.
        prover = [why3find, "prove", "--no-autodetect-provers", "--no-cache", "-s",
                  "-j", "4", "--summary"]
        if sys.argv[1:] == ["--quick-open"] and expected_open:
            required = run_command([*prover, *(generated[n] for n in expected)],
                                   "proof.log", timeout=3600)
            quick_flags = ["--time", "1", "--depth", "2", "-H", "2"]
            exploratory = run_command([*prover, *quick_flags, *(generated[n] for n in expected_open)],
                                      "open.log", timeout=3600)
            manifest.update(required_exit=required.returncode, open_exit=exploratory.returncode,
                            open_flags=quick_flags,
                            prove_exit=required.returncode or exploratory.returncode)
            if required.returncode or exploratory.returncode not in (0, 1):
                raise ValueError("Unexpected prover failure; inspect proof.log and open.log")
        else:
            proof_result = run_command([*prover, *generated.values()], "proof.log", timeout=3600)
            manifest["prove_exit"] = proof_result.returncode
        manifest["targets"] = {}
        for name, coma in generated.items():
            roots = draft[name]
            session = coma.with_suffix("")
            tree_path = session / "proof.json"
            xml_path = session / "why3session.xml"
            trees = read_json(tree_path)["proofs"]["Coma"] if tree_path.is_file() else {}
            xml = {goal.get("name"): goal for goal in ET.parse(xml_path).findall(
                "./file/theory[@name='Coma']/goal")} if xml_path.is_file() else {}
            valid = [root for root in roots if trees_closed(trees.get(root))
                     and root in xml and xml_closed(xml[root])]
            if name in expected:
                manifest["targets"][name] = {
                    "expected_roots": expected[name], "roots": roots, "valid_roots": valid,
                    "closed": (bool(roots) and roots == expected[name]
                               and roots == sorted(trees) == sorted(xml) == valid),
                }
            else:
                manifest["targets"][name] = {
                    "expected_open": True, "reason": expected_open[name]["reason"],
                    "expected_roots": expected_open[name]["roots"], "roots": roots, "valid_roots": valid,
                    "closed": bool(roots) and roots == sorted(trees) == sorted(xml) == valid,
                    "roots_as_recorded": roots == expected_open[name]["roots"],
                }
        if translated != snapshot((workspace / "verif").rglob("*.coma")):
            raise ValueError("Coma modules changed during solving")
        evidence = run / "verif"
        shutil.copytree(workspace / "verif", evidence)
        manifest["generated_sha256"] = {p.relative_to(run).as_posix(): digest(p)
                                        for p in sorted(files(evidence))}
        closed_targets = [t for n, t in manifest["targets"].items() if n in expected]
        open_targets = [t for n, t in manifest["targets"].items() if n in expected_open]
        manifest["root_count"] = sum(len(t["roots"]) for t in manifest["targets"].values())
        manifest["closed_root_count"] = sum(len(t["valid_roots"]) for t in manifest["targets"].values())
        manifest["expected_closed_modules"] = len(closed_targets)
        manifest["expected_open_modules"] = len(open_targets)
        manifest["unexpectedly_closed_open_modules"] = sorted(
            n for n, t in manifest["targets"].items() if n in expected_open and t["closed"])
        # Closed modules whose Coma mentions an open module's item name. A closed
        # caller that uses an open callee's contract is only conditional; this
        # list lets the status page classify such callers (it can over-report
        # benign references, e.g. in statically dead branches).
        open_names = {n: n.rsplit("/", 1)[-1].removesuffix("__refines") for n in expected_open}
        dependents = {}
        for name, coma in generated.items():
            if name in expected_open:
                continue
            text = coma.read_text()
            hits = sorted(o for o, item in open_names.items()
                          if re.search(rf"\b{re.escape(item)}\b", text))
            if hits:
                dependents[name] = hits
        manifest["closed_modules_referencing_open"] = dependents

        native_logs = []
        native_ok = True
        for profile in ([], ["--release"]):
            label = "release" if profile else "debug"
            log = f"native-{label}.log"
            result = subprocess.run(
                ["cargo", f"+{native_toolchain}", "test", "--locked", "--offline", *profile, "--test", "differential"],
                cwd=workspace, env=dict(env, RUSTUP_TOOLCHAIN=native_toolchain), text=True,
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=1800)
            (run / log).write_text(result.stdout + result.stderr)
            native_logs.append(log)
            native_ok = native_ok and result.returncode == 0 and "test result: ok. 3 passed" in result.stdout
        manifest["native_logs_sha256"] = {log: digest(run / log) for log in native_logs}
        manifest["native_status"] = "passed" if native_ok else "failed"
        pinned.check(release, release_lock)
        after = fingerprint()
        write_json(run / "inputs-after.json", after)
        manifest["inputs_unchanged"] = before == after
        if (manifest["inputs_unchanged"] and manifest["root_count"] > 0
                and manifest["native_status"] == "passed"
                and closed_targets and all(t["closed"] for t in closed_targets)
                and all(t["roots_as_recorded"] for t in open_targets)
                and (open_targets or manifest["prove_exit"] == 0)):
            manifest["status"] = "proved" if not open_targets else "proved-with-recorded-open-modules"
    except (ValueError, OSError, subprocess.SubprocessError) as failure:
        manifest["error"] = str(failure)
    finally:
        write_json(run / "result.json", manifest)
    print(manifest.get("error", manifest["status"]), manifest.get("closed_root_count"),
          "of", manifest.get("root_count"), "roots, native", manifest.get("native_status"))
    return 0 if manifest["status"].startswith("proved") and manifest["native_status"] == "passed" else 1


if __name__ == "__main__":
    raise SystemExit(main())
