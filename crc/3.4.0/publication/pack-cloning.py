"""Check the published Lean sources against the audited clone replay."""
from pathlib import Path
import hashlib
import json
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
EVIDENCE = ROOT / "aeneas/cloning"
DST = HERE / "cloning"
SUMMARY = json.loads((EVIDENCE / "summary.json").read_text())
BASE = ROOT / "aeneas/profiles/default/proofs"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def main():
    check(sys.argv[1:] in ([], ["--restore"]), "expected --restore or no arguments")
    restore = len(sys.argv) == 2
    source = (ROOT / ".work/runs" / SUMMARY["run"] / "proofs") if restore else DST
    raw = (EVIDENCE / "mappings.json").read_bytes()
    check(sha(raw) == SUMMARY["mappings"], "changed mappings")
    mappings = json.loads(raw)
    for name, digest in SUMMARY["inputs"].items():
        check(sha((ROOT / name).read_bytes()) == digest, name)
    files = {str(f.relative_to(source)): f.read_bytes() for f in source.rglob("*.lean")
             if ".lake" not in f.parts and f.name != "Audit.lean"}
    audit = "import CloneProofs\n" + "".join(
        f'#print axioms {m["theorem"]}\n' for m in mappings)
    hashes = {key: sha(data) for key, data in files.items()}
    hashes["Audit.lean"] = sha(audit.encode())
    encoded = (json.dumps(hashes, sort_keys=True, indent=2) + "\n").encode()
    check(sha(encoded) == SUMMARY["generated"], "changed models or proofs")
    manifest = json.loads((BASE / "lake-manifest.json").read_text())
    manifest["name"] = "CloneChecks"
    files["lake-manifest.json"] = (json.dumps(manifest, indent=2) + "\n").encode()
    files["lean-toolchain"] = (BASE / "lean-toolchain").read_bytes()
    dep = next(p for p in manifest["packages"] if p["name"] == "aeneas")
    check(dep["rev"] == json.loads((ROOT / "aeneas/profiles/stage2/toolchain.lock.json")
                                  .read_text())["repositories"]["aeneas"]["revision"], "pin")
    files["lakefile.toml"] = f"""name = "CloneChecks"
defaultTargets = ["CloneProofs"]
[[lean_lib]]
name = "CloneProofs"
[[require]]
name = "aeneas"
git = "{dep['url']}"
rev = "{dep['rev']}"
subDir = "backends/lean"
""".encode()
    if restore:
        for name, data in files.items():
            (DST / name).parent.mkdir(parents=True, exist_ok=True)
            (DST / name).write_bytes(data)
    for name, data in files.items():
        check((DST / name).read_bytes() == data, name)
    cfg = tomllib.loads((HERE / "cloning.toml").read_text())["tool"]
    check(cfg["version"] == dep["rev"] and cfg["concrete_api"], "recorder")
    check(len(cfg["proofs"]) == len(mappings) == 60, "count")
    for proof, m in zip(cfg["proofs"], mappings, strict=True):
        prefix = "Digest<'static, " if m["type"] == "Digest" else "Crc<"
        api = f"{prefix}u{m['width']}, Table<{m['lanes']}>>::{m['method']}"
        check(proof["api"] == api and proof["theorem"] == m["theorem"]
              and proof["module"] == "CloneProofs", api)
        if m["type"] == "Digest":
            check("'static" in proof["precondition"], api)
    print("Verified all 60 mappings and audited Lean sources")


if __name__ == "__main__":
    main()
