"""Fresh macOS Creusot run with an independent Why3 root inventory."""
import argparse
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
DATA = Path(os.environ.get(
    "CESU8_CREUSOT_DATA", Path.home() / "Library/Application Support/creusot.creusot"
))
WHY3 = DATA / "bin/why3"
CONFIG = DATA / "creusot_why3.conf"
MODELS = DATA / "share/why3find/packages/creusot"
TOOLCHAIN = "nightly-2026-08-03"
CREUSOT_REV = "1457ef3b0a378c30b8a878a7afb87fe637448957"
CREUSOT_GIT = "https://github.com/creusot-rs/creusot"
CREUSOT_SOURCE = f"git+{CREUSOT_GIT}?rev={CREUSOT_REV}#{CREUSOT_REV}"
CREUSOT_PACKAGES = {"creusot-std", "creusot-std-proc", "pearlite-syn"}
TARGETS = {
    "append_encoded_scalar": ("selected", "vc_append_encoded_scalar"),
    "dec_surrogate": ("selected", "vc_dec_surrogate"),
    "dec_surrogates": ("selected", "vc_dec_surrogates"),
    "decode_from_iter": ("selected", "vc_decode_from_iter"),
    "decode_one": ("selected", "vc_decode_one"),
    "decoder_specs/advance_suffix": ("selected", "vc_advance_suffix"),
    "decoder_specs/append_ascii": ("selected", "vc_append_ascii"),
    "decoder_specs/append_scalar": ("selected", "vc_append_scalar"),
    "decoder_specs/ascii_output": ("selected", "vc_ascii_output"),
    "decoder_specs/continuation_byte": ("selected", "vc_continuation_byte"),
    "decoder_specs/extend_bytes": ("selected", "vc_extend_bytes"),
    "decoder_specs/first_suffix": ("selected", "vc_first_suffix"),
    "decoder_specs/next_byte": ("selected", "vc_next_byte"),
    "decoder_specs/prepend_cons": ("selected", "vc_prepend_cons"),
    "decoder_specs/prepend_empty": ("selected", "vc_prepend_empty"),
    "decoder_specs/prepend_end": ("selected", "vc_prepend_end"),
    "decoder_specs/scalar_char_value": ("selected", "vc_scalar_char_value"),
    "decoder_specs/supplementary_output": ("selected", "vc_supplementary_output"),
    "decoder_specs/three_byte_output": ("selected", "vc_three_byte_output"),
    "decoder_specs/two_byte_output": ("selected", "vc_two_byte_output"),
    "decoder_lemmas/canonical_ownership": ("selected", "vc_canonical_ownership"),
    "decoder_lemmas/char_cons": ("selected", "vc_char_cons"),
    "decoder_lemmas/char_head_tail": ("selected", "vc_char_head_tail"),
    "decoder_lemmas/join_byte_subsequences": ("selected", "vc_join_byte_subsequences"),
    "decoder_lemmas/encoding_excludes_markers": ("selected", "vc_encoding_excludes_markers"),
    "decoder_lemmas/excludes_markers_concat": ("selected", "vc_excludes_markers_concat"),
    "decoder_lemmas/excludes_markers_split": ("selected", "vc_excludes_markers_split"),
    "decoder_lemmas/fallback": ("selected", "vc_fallback"),
    "decoder_lemmas/fallback_canonical": ("selected", "vc_fallback_canonical"),
    "decoder_lemmas/fallback_sound": ("selected", "vc_fallback_sound"),
    "decoder_lemmas/fallback_step": ("selected", "vc_fallback_step"),
    "decoder_lemmas/fallback_witness": ("selected", "vc_fallback_witness"),
    "decoder_lemmas/scalar_excludes_markers": ("selected", "vc_scalar_excludes_markers"),
    "decoder_lemmas/step_bounds": ("selected", "vc_step_bounds"),
    "decoder_lemmas/step_canonical": ("selected", "vc_step_canonical"),
    "decoder_lemmas/step_sound": ("selected", "vc_step_sound"),
    "decoder_lemmas/token_excludes_markers": ("selected", "vc_token_excludes_markers"),
    "decoder_lemmas/utf8_excludes_markers": ("selected", "vc_utf8_excludes_markers"),
    "enc_surrogate": ("selected", "vc_enc_surrogate"),
    "encode_model/advance_bytes": ("selected", "vc_advance_bytes"),
    "encode_model/capacity_identity": ("selected", "vc_capacity_identity"),
    "encode_model/compatible_encoding": ("selected", "vc_compatible_encoding"),
    "encode_model/concat_compatibility": ("scalar", "vc_concat_compatibility"),
    "encode_model/lift_compatibility": ("scalar", "vc_lift_compatibility"),
    "encode_model/octet": ("selected", "vc_octet"),
    "encode_model/scalar_compatibility": ("scalar", "vc_scalar_compatibility"),
    "encode_model/split_encoding": ("selected", "vc_split_encoding"),
    "from_cesu8": ("selected", "vc_from_cesu8"),
    "from_cesu8_internal": ("selected", "vc_from_cesu8_internal"),
    "from_java_cesu8": ("selected", "vc_from_java_cesu8"),
    "impl_Clone_for_Cesu8DecodingError/clone": ("excluded", None),
    "impl_Debug_for_Cesu8DecodingError/fmt": ("excluded", None),
    "impl_Display_for_Cesu8DecodingError/fmt": ("excluded", None),
    "impl_Eq_for_Variant/assert_fields_are_eq": ("excluded", None),
    "impl_Error_for_Cesu8DecodingError/cause": ("excluded", None),
    "impl_Error_for_Cesu8DecodingError/description": ("excluded", None),
    "impl_PartialEq_for_Variant/eq": ("selected", "vc_eq_Variant"),
    "impl_PartialEq_for_Variant/eq__refines": ("selected", "refines"),
    "is_valid_cesu8": ("selected", "vc_is_valid_cesu8"),
    "is_valid_java_cesu8": ("selected", "vc_is_valid_java_cesu8"),
    "low_utf8_digit": ("selected", "vc_low_utf8_digit"),
    "middle_utf8_digits": ("selected", "vc_middle_utf8_digits"),
    "no_null": ("selected", "vc_no_null"),
    "round_trip/cesu8_round_trip": ("consumer", "vc_cesu8_round_trip"),
    "round_trip/java_cesu8_round_trip": ("consumer", "vc_java_cesu8_round_trip"),
    "round_trip/round_trip_model": ("consumer", "vc_round_trip_model"),
    "surrogate_pair_payload": ("selected", "vc_surrogate_pair_payload"),
    "to_cesu8": ("selected", "vc_to_cesu8"),
    "to_cesu8_internal": ("selected", "vc_to_cesu8_internal"),
    "to_java_cesu8": ("selected", "vc_to_java_cesu8"),
    "unicode/UTF8_CHAR_WIDTH": ("selected", "vc_utf8_char_width"),
}
ENV = {
    **os.environ,
    "RUSTUP_TOOLCHAIN": TOOLCHAIN,
    "PATH": str(DATA / "bin") + os.pathsep + os.environ["PATH"],
}


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def files(path):
    return sorted(child for child in path.rglob("*") if child.is_file())


def hashes(paths):
    return {str(path): sha256(path) for path in sorted(set(paths))}


def invoke(command, cwd, log=None, timeout=240):
    if log is None:
        return subprocess.check_output(command, cwd=cwd, env=ENV, text=True,
                                       timeout=timeout).strip()
    with log.open("w") as output:
        output.write("$ " + repr([str(arg) for arg in command]) + "\n")
        output.flush()
        try:
            return subprocess.run(command, cwd=cwd, env=ENV, stdout=output,
                                  stderr=subprocess.STDOUT, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            output.write(f"\nTimed out after {timeout} seconds\n")
            return 124


def required_binary(name):
    path = shutil.which(name, path=ENV["PATH"])
    if path is None:
        raise RuntimeError(f"missing executable {name}")
    return Path(path).resolve()


def tool_paths(workspace, metadata):
    executable = [
        required_binary("cargo"), required_binary("cargo-creusot"),
        (DATA / f"toolchains/{TOOLCHAIN}/bin/creusot-rustc").resolve(),
        *[(DATA / "bin" / name).resolve() for name in ("why3", "why3find", "z3", "alt-ergo")],
        Path(invoke(["rustup", "which", "cargo"], workspace)),
        Path(invoke(["rustup", "which", "rustc"], workspace)),
    ]
    libdir = Path(invoke([WHY3, "--print-libdir"], workspace))
    datadir = Path(invoke([WHY3, "--print-datadir"], workspace))
    for path in (libdir / "why3server", datadir / "drivers", datadir / "stdlib", MODELS):
        if not path.exists():
            raise RuntimeError(f"missing Why3 installation input {path}")
    paths = [
        *executable, CONFIG, libdir / "why3server", *files(datadir / "drivers"),
        *files(datadir / "stdlib"), *files(libdir / "plugins"), *files(MODELS),
    ]
    for package in metadata["packages"]:
        manifest = Path(package["manifest_path"])
        if manifest.parent != workspace:
            paths.extend([manifest, *files(manifest.parent / "src")])
    return paths



def cargo_configs(workspace):
    locations = [path / ".cargo" for path in [workspace, *workspace.parents]]
    locations.append(Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")))
    return sorted({directory / name for directory in locations for name in ("config", "config.toml")
                   if (directory / name).is_file()})

def root_inventory(workspace, coma):
    process = subprocess.run([WHY3, "-C", CONFIG, "prove", "-L", MODELS, coma],
                             cwd=workspace, env=ENV, capture_output=True, text=True,
                             check=True, timeout=30)
    return sorted(re.findall(r"^\s*goal ([^\s]+)\s+:", process.stdout, re.M))


def json_tree_passes(tree):
    if not isinstance(tree, dict):
        return False
    if isinstance(tree.get("prover"), str):
        return "children" not in tree
    children = tree.get("children")
    return isinstance(tree.get("tactic"), str) and isinstance(children, list) and bool(children) and all(
        json_tree_passes(child) for child in children
    )


def xml_tree_passes(goal):
    if goal.get("proved") != "true":
        return False
    valid_leaf = any(
        proof.get("obsolete") != "true" and proof.find("result") is not None
        and proof.find("result").get("status") == "valid" for proof in goal.findall("proof")
    )
    valid_transform = any(
        transform.get("proved") == "true" and transform.findall("goal")
        and all(xml_tree_passes(child) for child in transform.findall("goal"))
        for transform in goal.findall("transf")
    )
    return valid_leaf or valid_transform


def collect(workspace, coma, status, body_root):
    reconstructed = root_inventory(workspace, coma)
    entry = {
        "class": status,
        "coma": str(coma.relative_to(workspace)),
        "coma_sha256": sha256(coma),
        "roots": reconstructed,
        "application_root": body_root,
        "closed": False,
    }
    json_name = ".".join(coma.relative_to(workspace).with_suffix("").parts) + ".json"
    json_path = workspace / "why3find.proofs" / json_name
    xml_path = coma.with_suffix("") / "why3session.xml"
    if json_path.exists() and xml_path.exists():
        json_roots = json.loads(json_path.read_text())["proofs"].get("Coma", {})
        xml_roots = {goal.get("name"): goal for goal in ET.parse(xml_path).findall("./file/theory/goal")}
        entry["json_sha256"] = sha256(json_path)
        entry["xml_sha256"] = sha256(xml_path)
        entry["session_roots_match"] = reconstructed == sorted(json_roots) == sorted(xml_roots)
        entry["valid_roots"] = [
            name for name in reconstructed if name in xml_roots
            and json_tree_passes(json_roots.get(name)) and xml_tree_passes(xml_roots[name])
        ]
        entry["closed"] = entry["session_roots_match"] and body_root in reconstructed and (
            reconstructed == entry["valid_roots"]
        )
    return entry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--targets", nargs="+", help="run a fresh proof diagnostic for named Coma files")
    parser.add_argument("--quick", action="store_true", help="use a short per-query trial solver budget")
    args = parser.parse_args()
    if args.quick and not args.targets:
        parser.error("--quick requires --targets")
    blocked_variables = {
        "RUSTFLAGS", "RUSTDOCFLAGS", "RUSTC", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER",
        "CARGO_ENCODED_RUSTFLAGS", "CARGO_TARGET_DIR", "CARGO_BUILD_TARGET", "CREUSOT_RUSTC",
        "OUTPUT_DIR", "OUTPUT_FILE",
    }
    if blocked_variables.intersection(os.environ):
        raise RuntimeError("unset Rust, Cargo, and Creusot compiler/output overrides")
    evidence = ROOT / "evidence"
    evidence.mkdir(exist_ok=True)
    run = Path(tempfile.mkdtemp(prefix="trial-" if args.targets else "run-", dir=evidence))
    workspace = run / "workspace"
    workspace.mkdir()
    print(f"Evidence directory {run}", flush=True)
    copied = [ROOT / name for name in ("Cargo.toml", "Cargo.lock", "why3find.json")] + files(ROOT / "src")
    for path in copied:
        destination = workspace / path.relative_to(ROOT)
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(path, destination)
    maintained = [
        *copied, *files(ROOT / "scripts"), *files(ROOT / "tests"),
        ROOT / "AGENTS.md", ROOT / "specification.md", ROOT / "assumptions.md",
        ROOT / "decoder-investigation.md",
        ROOT.parent / "source.lock.json", *cargo_configs(workspace),
    ]
    copy_inputs = [workspace / path.relative_to(ROOT) for path in copied]
    if any(sha256(left) != sha256(right) for left, right in zip(copied, copy_inputs)):
        raise RuntimeError("copied proof inputs differ from maintained sources")
    local_inputs = [*maintained, *copy_inputs]
    input_before = hashes(local_inputs)
    metadata = json.loads(invoke(["cargo", "metadata", "--locked", "--offline", "--format-version", "1"],
                                 workspace))
    (run / "cargo-metadata.json").write_text(json.dumps(metadata, indent=2) + "\n")
    models = {
        package["name"]: package for package in metadata["packages"]
        if package["source"] == CREUSOT_SOURCE
    }
    if models.keys() != CREUSOT_PACKAGES or any(
        package["version"] != "0.15.0-dev" for package in models.values()
    ):
        raise RuntimeError("unexpected Creusot model packages")
    model = models["creusot-std"]
    rust_model_checkout = Path(model["manifest_path"]).parent.parent
    if any(
        Path(package["manifest_path"]).resolve()
        != (rust_model_checkout / name / "Cargo.toml").resolve()
        for name, package in models.items()
    ):
        raise RuntimeError("Creusot model packages are not in the same checkout")
    model_commit = invoke(["git", "rev-parse", "HEAD"], rust_model_checkout)
    model_status = invoke(
        ["git", "status", "--porcelain", "--untracked-files=no"], rust_model_checkout
    )
    if model_commit != CREUSOT_REV or model_status:
        raise RuntimeError("Creusot model checkout does not match the pinned Git source")
    tool_inputs = tool_paths(workspace, metadata)
    tool_before = hashes(tool_inputs)
    tool_versions = {
        "rustc": invoke(["rustc", "-vV"], workspace),
        "cargo": invoke(["cargo", "--version"], workspace),
        "why3": invoke([WHY3, "--version"], workspace),
        "why3find": invoke([DATA / "bin/why3find", "--version"], workspace),
        "z3": invoke([DATA / "bin/z3", "--version"], workspace),
        "alt-ergo": invoke([DATA / "bin/alt-ergo", "--version"], workspace),
    }
    tool_versions["creusot_source_commit"] = model_commit
    tool_versions["creusot_source_status"] = model_status
    manifest = {
        "schema_version": 1,
        "inputs": input_before,
        "tools": tool_before,
        "versions": tool_versions,
        "selected_model": model["manifest_path"],
        "cache": False,
        "success": False,
    }
    try:
        compile_exit = invoke(
            ["cargo", "creusot", "--only", "coma", "--", "--locked", "--offline"],
            workspace, run / "compile.log",
        )
        manifest["compile_exit"] = compile_exit
        if compile_exit:
            raise RuntimeError(f"Creusot compilation exited with {compile_exit}")
        generated = {
            str(path.relative_to(workspace / "verif/cesu8_rlib").with_suffix("")): path
            for path in (workspace / "verif/cesu8_rlib").rglob("*.coma")
        }
        if args.targets:
            unknown = set(args.targets) - set(generated)
            if unknown:
                raise RuntimeError(f"no generated Coma for {sorted(unknown)}")
            manifest["trial_exit"] = invoke(
                ["bash", ROOT / "scripts/prove.sh",
                 *(["--time", "0.5", "--depth", "4"] if args.quick else []),
                 *(generated[name].relative_to(workspace) for name in args.targets)],
                workspace, run / "trial.log",
            )
            manifest["targets"] = {
                name: collect(workspace, generated[name], "trial", TARGETS.get(
                    name, ("trial", "vc_" + name.rsplit("/", 1)[-1])
                )[1]) for name in args.targets
            }
            manifest["inputs_unchanged"] = input_before == hashes(local_inputs)
            manifest["tools_unchanged"] = tool_before == hashes(tool_inputs)
            if manifest["trial_exit"]:
                raise RuntimeError(f"proof diagnostic status {manifest['trial_exit']} in {run}")
            return
        if set(generated) != set(TARGETS):
            raise RuntimeError(f"generated inventory differs: {sorted(set(generated) ^ set(TARGETS))}")
        for status in ("selected", "scalar", "consumer"):
            paths = [generated[name].relative_to(workspace)
                     for name, (category, _) in TARGETS.items() if category == status]
            manifest[status + "_exit"] = invoke(
                ["bash", ROOT / "scripts/prove.sh", *paths],
                workspace, run / (status + ".log"), timeout=480 if status == "selected" else 100,
            )
        manifest["targets"] = {
            name: collect(workspace, path, *TARGETS[name]) for name, path in sorted(generated.items())
        }
        manifest["inputs_unchanged"] = input_before == hashes(local_inputs)
        manifest["tools_unchanged"] = tool_before == hashes(tool_inputs)
        manifest["scalar_lift_closed"] = manifest["scalar_exit"] == 0 and all(
            entry["closed"] for entry in manifest["targets"].values() if entry["class"] == "scalar"
        )
        manifest["consumers_closed"] = manifest["consumer_exit"] == 0 and all(
            entry["closed"] for entry in manifest["targets"].values() if entry["class"] == "consumer"
        )
        manifest["success"] = (
            manifest["selected_exit"] == 0 and manifest["inputs_unchanged"]
            and manifest["tools_unchanged"] and manifest["scalar_lift_closed"]
            and manifest["consumers_closed"]
            and all(entry["closed"] for entry in manifest["targets"].values()
                    if entry["class"] == "selected")
        )
    finally:
        (run / "manifest.json").write_text(json.dumps(manifest, indent=2) + "\n")
    if not manifest["success"]:
        raise RuntimeError(f"selected proofs failed their audit in {run}")
    print("Selected proof sessions passed the reconstructed root audit.", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.SubprocessError) as error:
        sys.exit(str(error))
