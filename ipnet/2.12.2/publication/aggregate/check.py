"""Check the three explicit API mappings and audit their compiled root theorems."""
import argparse
from pathlib import Path
import subprocess
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXPECTED = [
    ("Ipv4Net::aggregate", "Optimal", "Aggregate.aggregate_optimal"),
    ("Ipv6Net::aggregate", "Optimal6", "Aggregate6.aggregate_optimal"),
    ("IpNet::aggregate", "Combine", "Tagged.aggregate_optimal"),
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, default=HERE / "proofs",
                        help="built copy of the Lake project")
    build = parser.parse_args().build.resolve()
    tool = tomllib.loads((HERE / "proofs.toml").read_text())["tool"]
    baseline = tomllib.loads((ROOT / "aeneas/profiles/default/proofs.toml").read_text())["tool"]
    if any(tool[k] != baseline[k] for k in ("name", "version", "patch", "charon_patch", "expand_api")):
        raise SystemExit("Tool settings differ from the managed profile")
    if tool["lean_dir"] != "publication/aggregate/proofs":
        raise SystemExit("Unexpected Lean directory")
    if [(p["api"], p["module"], p["theorem"]) for p in tool["proofs"]] != EXPECTED:
        raise SystemExit("Unexpected API mapping")
    source = HERE / "proofs"
    for file in source.rglob("*"):
        path = file.relative_to(source)
        if file.is_file() and not any(part.startswith(".") for part in path.parts):
            if file.read_bytes() != (build / path).read_bytes():
                raise SystemExit(f"Build source mismatch: {path}")
    probe = "".join(f"import {mod}\n" for _, mod, _ in EXPECTED)
    probe += "".join(f"#print axioms {name}\n" for _, _, name in EXPECTED)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=build,
                            input=probe, text=True, capture_output=True)
    print(result.stdout + result.stderr, end="")
    result.check_returncode()
    expected = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for _, _, name in EXPECTED]
    if result.stdout.splitlines() != expected:
        raise SystemExit("Unexpected axiom audit")


if __name__ == "__main__":
    main()
