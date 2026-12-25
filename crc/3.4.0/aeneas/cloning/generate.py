"""Recover one erased static reference per monomorphization, then prove value copying."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def named(item, *parts):
    return item and item["item_meta"]["name"][:len(parts)] == [
        {"Ident": [part, 0]} for part in parts
    ]


def normalize(raw, dst, tag, kind, width, lanes):
    doc = json.loads(raw.read_bytes())
    crate = doc["translated"]
    entry = tag.lower()
    opts = crate["options"]
    require(opts["monomorphize"] and opts["start_from"] == [f"crate::{entry}"], tag)
    region = "'static, " if kind == "Digest" else ""
    ty = f"{kind}<{region}u{width}, Table<{lanes}>>"
    anchor = f"pub fn {entry}(dst: &mut {ty}, src: &{ty}) {{ dst.clone_from(src) }}"
    require(anchor in crate["files"][0]["contents"].splitlines(), f"anchor drift: {tag}")

    decl, = (t for t in crate["type_decls"] if named(t, "crc", kind))
    field = decl["kind"]["Struct"][0]
    ref_id, field_ty = field["ty"]["Value"]
    shared = field_ty["Ref"]
    impls = [f["signature"]["inputs"][0]["Value"][1]["Ref"][1]
             for f in crate["fun_decls"] if named(f, "core", "clone", "impls")]
    if kind == "Digest":
        # Digest<'static, ...>::crc and Clone's receiver share this type ID.
        require(field["name"] == "crc" and impls.count({"Deduplicated": ref_id}) == 1, tag)
        ref = shared
    else:
        # Crc::algorithm already retains 'static. Restore only its counterpart
        # inside the shared-reference Clone signature, never the outer borrow.
        require(field["name"] == "algorithm" and shared[0] == "Static", tag)
        inner, = impls
        ref = inner["Value"][1]["Ref"]
        require(ref[1:] == shared[1:], f"referent mismatch: {tag}")
    require(ref[0] == "Erased" and ref[2] == "Shared", tag)
    ref[0] = "Static"

    # Keep anonymous temporaries distinct for the Lean backend.
    for fun in crate["fun_decls"]:
        if fun and isinstance(fun["body"], dict):
            for local in fun["body"]["Structured"]["locals"]["locals"]:
                if local["name"] is None:
                    local["name"] = f'local{local["index"]}'
    dst.write_text(json.dumps(doc))


def model_array(template, tag, width, lanes):
    """Only the core Copy-array external is trusted. No crc function is modeled."""
    name = f"ArrayArrayU{width}256{lanes}.Insts.CoreCloneClone.clone"
    ty = f"Array (Array Std.U{width} 256#usize) {lanes}#usize"
    text = " ".join(template.read_text().split())
    rust = f"core::array::{{core::clone::Clone<[[u{width}; 256]; {lanes}]>}}::clone<[u{width}; 256], {lanes}>"
    require(text.count("axiom ") == 1 and rust in text and
            text.endswith(f"axiom {name} : {ty} → Result ({ty})"), f"external drift: {tag}")
    return f"""module
public import Aeneas
public import CloneProofs.{tag}.Types
@[expose] public section
open Aeneas Aeneas.Std

-- Trusted core::array Clone model for this Copy element type.
def {name}
    (a : {ty}) : Result ({ty}) := .ok a
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    out = args.output
    imports, statements, mappings = [], [], []
    for width in (8, 16, 32, 64, 128):
        for lanes in (0, 1, 16):
            for kind in ("Crc", "Digest"):
                tag = f"{kind[0]}{width}L{lanes}"
                sub = Path("CloneProofs") / tag
                with tempfile.TemporaryDirectory() as work:
                    path = Path(work) / f"{tag}.llbc"
                    normalize(args.input / path.name, path, tag, kind, width, lanes)
                    subprocess.run(["aeneas", "-backend", "lean", "-split-files",
                                    "-namespace", tag, "-subdir", str(sub),
                                    "-dest", work, str(path)], check=True)
                    src = Path(work) / sub
                    expected = {"Types.lean", "Funs.lean"}
                    (out / sub).mkdir(parents=True, exist_ok=True)
                    for file in expected:
                        shutil.copyfile(src / file, out / sub / file)
                    if kind == "Crc":
                        template = "FunsExternal_Template.lean"
                        expected.add(template)
                        (out / sub / "FunsExternal.lean").write_text(
                            model_array(src / template, tag, width, lanes))
                    require({f.name for f in src.iterdir()} == expected, tag)
                imports.append(f"import CloneProofs.{tag}.Funs")
                ty = f"{tag}.crc.{kind}U{width}Table{lanes}"
                for method, function, inputs in [
                    ("clone", f"{ty}.Insts.CoreCloneClone.clone", "src"),
                    ("clone_from", f"{tag}.core.clone.Clone.clone_from.default", "dst src"),
                ]:
                    name = f"{tag.lower()}_{method}"
                    if method == "clone":
                        if kind == "Crc":
                            shared = f"AlgorithmU{width}"
                            copy = f"ArrayArrayU{width}256{lanes}.Insts.CoreCloneClone.clone"
                        else:
                            shared = f"CrcU{width}Table{lanes}"
                            copy = "Aeneas.Std.lift"
                        proof = (f"simp [{function},\n"
                                 f"    {tag}.SharedStatic{shared}.Insts.CoreCloneClone.clone,\n"
                                 f"    {copy}]")
                    else:
                        proof = f"exact {tag.lower()}_clone src"
                    statements.append(f"theorem {name} ({inputs} : {ty}) :\n"
                                      f"    {function} {inputs} = .ok src := by\n  {proof}\n")
                    mappings.append(dict(theorem=f"CloneProofs.{name}", method=method,
                                         type=kind, width=width, lanes=lanes, function=function))
    (out / "CloneProofs.lean").write_text("\n".join(
        imports + ["", "namespace CloneProofs", ""] + statements + ["end CloneProofs", ""]))
    (out / "mappings.json").write_text(json.dumps(mappings, indent=2) + "\n")


if __name__ == "__main__":
    main()
