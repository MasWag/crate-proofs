"""Check the recording copy without a release cache or a verifier invocation."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent
POP = HERE.parent
PROFILE = POP.parent
CRATE = HERE / "crate"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def selection():
    targets = json.loads((POP / "targets.json").read_text())
    original = json.loads((PROFILE / "targets.json").read_text())
    delta = sorted(set(targets["claimed"]) - set(original["claimed"]))
    expected = {"population/prefix", "trait_BitBlock/count_zeros"}
    expected.update(f"impl_BitBlock_for_{ty}/count_{bit}{suffix}"
                    for ty in ("u8", "u16", "u32", "u64", "usize")
                    for bit in ("ones", "zeros") for suffix in ("", "__refines"))
    require(set(delta) == expected and sum(len(targets["roots"][m]) for m in delta) == 59,
            "unexpected population selection")
    return [f"verif/bit_vec_rlib/{m}.coma" for m in delta]


def annotated():
    summary = json.loads((POP / "summary.json").read_text())
    for name, sha in summary["inputs"].items():
        require(hashlib.sha256((PROFILE / name).read_bytes()).hexdigest() == sha, name)
    lock = (PROFILE.parent / "source.lock.json").read_bytes()
    require(hashlib.sha256(lock).hexdigest() == summary["source_lock"], "source lock")
    # Recover the release from the original annotated copy and check both files.
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "profile"
        source = Path(tmp) / ".work/source/src"
        source.mkdir(parents=True)
        (root / "scripts").mkdir(parents=True)
        (root / "src").mkdir()
        shutil.copyfile(PROFILE / "scripts/annotate.py", root / "scripts/base.py")
        shutil.copyfile(PROFILE / "scripts/blocks.rs", root / "scripts/blocks.rs")
        for name in ("annotate.py", "model.rs"):
            shutil.copyfile(POP / name, root / "scripts" / name)
        for name in ("lib.rs", "util.rs"):
            shutil.copyfile(PROFILE / "src" / name, source / name)
        subprocess.run([sys.executable, "-B", "-c",
                        "import base; base.RELEASE.write_text(base.strip(base.RELEASE.read_text()))"],
                       cwd=root / "scripts", check=True)
        for name in ("lib.rs", "util.rs"):
            require(hashlib.sha256((source / name).read_bytes()).hexdigest()
                    == json.loads(lock)["files"]["src/" + name]["sha256"], name)
        for flags in ([], ["--check"]):
            subprocess.run([sys.executable, "-B", "annotate.py", *flags],
                           cwd=root / "scripts", check=True)
        return (root / "src/lib.rs").read_text()


def expand(text):
    head, macro = text.split("macro_rules! bit_block_impl {\n")
    pattern, body = macro.split("\n", 1)
    require(pattern.startswith("    ($(($t: ident, $size: expr, $lbits: expr)),*) => ($("), pattern)
    body, calls = body.split("\n    )*)\n}\n\nbit_block_impl! {\n")
    calls, tail = calls.split("\n}", 1)
    rows = re.findall(r"^    \((\w+), (.+), (\d+)\),?  // creusot-annotation$", calls, re.M)
    require(len(calls.splitlines()) == len(rows) == 5, "unexpected bit_block_impl arguments")
    impls = [body.replace("$t", ty).replace("$size", size).replace("$lbits", bits)
             for ty, size, bits in rows]
    require(all("$" not in impl for impl in impls), "unexpanded argument")
    return head + "\n\n".join(impls) + tail


def check():
    selection()
    for name in ("Cargo.toml", "Cargo.lock", "src/util.rs", "why3find.json"):
        expected = (PROFILE / name).read_bytes().replace(b'name = "bit-vec-creusot"', b'name = "bit-vec"', 1)
        require((CRATE / name).read_bytes() == expected, name)
    require((CRATE / "src/lib.rs").read_bytes() == expand(annotated()).encode(), "src/lib.rs")
    cfg = tomllib.loads((CRATE / "proofs.toml").read_text())
    require(cfg["tool"] == {"name": "creusot", "version": "0.14.0", "target": "annotated"}, "tool")
    for key in ("title", "explanation", "limitations", "trusted_assumptions", "environment"):
        require(cfg["report"][key].strip(), key)
    print("Population recording matches the release overlay and five expanded implementations")


def audit(workspace):
    sys.path.insert(0, str(PROFILE / "scripts"))
    import verify

    for name in ("Cargo.toml", "Cargo.lock", "src/util.rs", "src/lib.rs", "why3find.json"):
        require((workspace / name).read_bytes() == (CRATE / name).read_bytes(), name)
    roots = json.loads((POP / "targets.json").read_text())["roots"]
    for path in selection():
        session = (workspace / path).with_suffix("")
        module = Path(path).relative_to("verif/bit_vec_rlib").with_suffix("").as_posix()
        trees = json.loads((session / "proof.json").read_text())["proofs"]["Coma"]
        goals = ET.parse(session / "why3session.xml").findall("./file/theory[@name='Coma']/goal")
        require(sorted(trees) == sorted(g.get("name") for g in goals) == roots[module], module)
        require(all(verify.trees_closed(tree) for tree in trees.values()), module)
        require(all(verify.xml_closed(goal) for goal in goals), module)
    print("Checked 59 population roots in 22 Why3 sessions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sessions", type=Path, help="Audit a locally proved recording workspace")
    args = parser.parse_args()
    check()
    if args.sessions:
        audit(args.sessions)
