"""Compare a single-target standalone publication with its managed default profile."""
import argparse
import json
from pathlib import Path
import sys
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from aeneas_management import source


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check(root):
    profile = root / "aeneas/profiles/default"
    package = root / "publication"
    proof = package / "proofs"
    model = profile / "proofs"
    source.check(package / "release", json.loads((root / "source.lock.json").read_text()))
    # The optional local boundary regression test is not part of the registry crate.
    cargo = (root / "Cargo.toml").read_text().replace(".work/source/", "release/")
    cargo = tomllib.loads(cargo)
    if cargo.get("test") and cargo["test"][-1]["name"] == "boundary":
        test = cargo["test"].pop()
        require(test["name"] == "boundary" and test["path"].startswith("verification/"),
                "Unexpected local test layout")
        if not cargo["test"]:
            del cargo["test"]
    require(cargo == tomllib.loads((package / "Cargo.toml").read_text()),
            "Cargo manifest differs from the verified workspace")
    require((root / "Cargo.lock").read_bytes() == (package / "Cargo.lock").read_bytes(),
            "Cargo dependency lock differs")
    config = tomllib.loads((package / "proofs.toml").read_text())
    tool = tomllib.loads((profile / "proofs.toml").read_text())["tool"]
    tool.update(lean_dir="proofs", expand_api=True)
    prefix = cargo["lib"]["name"] + "::"
    for entry in tool["proofs"]:
        entry["api"] = entry["api"].removeprefix(prefix)
    require(config["tool"] == tool, "Tool settings, theorem mappings or premises differ")
    for field in ("title", "explanation", "environment", "trusted_assumptions", "limitations"):
        require(config["report"][field].strip(), f"Missing report field {field}")
    verification = json.loads((profile / "verification.json").read_text())
    target, = verification["supported_targets"]
    files = list(model.glob("*.lean")) + list((model / "Generated" / target).glob("*.lean"))
    require(len(files) == len({f.name for f in files}) and
            {f.name for f in files} == {f.name for f in proof.glob("*.lean")},
            "Lean module inventory differs")
    for original in files + [model / "lean-toolchain", model / "lake-manifest.json"]:
        require(original.read_bytes() == (proof / original.name).read_bytes(),
                f"Different input {original.name}")
    dep, = [p for p in json.loads((model / "lake-manifest.json").read_text())["packages"]
            if p["name"] == "aeneas"]
    require(dep["rev"] == tool["version"], "Aeneas revision mismatch")
    lake = tomllib.loads((model / "lakefile.toml").read_text())
    lake["require"] = [dict(name="aeneas", git=dict(url=dep["url"], subDir=dep["subDir"]),
                            rev=dep["rev"])]
    for lib in lake["lean_lib"]:
        if lib.get("srcDir") == "Generated/@TARGET@":
            del lib["srcDir"]
    require(lake == tomllib.loads((proof / "lakefile.toml").read_text()), "Different Lake build")
    print(f"{root}: {len(tool['proofs'])} mappings and package inputs match")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("versions", type=Path, nargs="+")
    for version in parser.parse_args().versions:
        check(version)
