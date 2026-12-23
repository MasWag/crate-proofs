#!/usr/bin/env python3.11
"""Check the draft proofs.rs package of the humantime 2.4.0 Creusot profile.

* proofs.toml names Creusot 0.14.0 (the tool lock's release) and has non-empty report
  fields without placeholders.
* Every claim in claims.json names a variant and generated modules that targets.json
  expects to be proved and that evidence/summary.json records as closed in the summarized
  run. Release claims come only from the `release` variant; adapted claims only from
  `adapted-derive`. No claim uses an `open` target.
* No file here contains an absolute local path.

This checks metadata only; it does not rerun Creusot or the provers.
"""
from pathlib import Path
import json
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LOCAL_PREFIXES = (b"/" + b"Users/", b"/private/" + b"tmp/")
errors = []


def check(condition, message):
    if not condition:
        errors.append(message)


def main():
    config = tomllib.loads((HERE / "proofs.toml").read_text())
    lock = json.loads((ROOT / "toolchain.lock.json").read_text())
    tool = config.get("tool", {})
    check(tool.get("name") == "creusot" and tool.get("version") == lock["creusot_release"],
          "tool must be the locked Creusot release")
    report = config.get("report", {})
    for key in ("title", "explanation", "trusted_assumptions", "limitations", "environment"):
        text = str(report.get(key, ""))
        check(text.strip() != "", f"missing report.{key}")
        check("PLACEHOLDER" not in text, f"report.{key} still has a placeholder")

    targets = json.loads((ROOT / "targets.json").read_text())
    summary = json.loads((ROOT / "evidence/summary.json").read_text())
    check(summary.get("status") == "passed", "summarized run did not pass")
    claims = json.loads((HERE / "claims.json").read_text())
    seen = set()
    for claim in claims:
        api, variant, kind = claim["api"], claim["variant"], claim["kind"]
        check((api, variant) not in seen, f"claim listed twice: {api} ({variant})")
        seen.add((api, variant))
        check(kind in ("release", "adapted"), f"{api}: unknown kind {kind}")
        check((kind == "release") == (variant == "release"), f"{api}: kind and variant disagree")
        check(claim.get("contract", "").strip() != "", f"{api}: missing contract text")
        check(bool(claim.get("modules")), f"{api}: no modules")
        for module in claim.get("modules", []):
            target = targets.get(variant, {}).get(module)
            check(target is not None and target["expect"] == "proved",
                  f"{api}: {variant}/{module} is not an expected-proved target")
            run_target = summary["variants"].get(variant, {}).get("targets", {}).get(module)
            check(run_target is not None and run_target["as_expected"]
                  and run_target["valid_roots"] == run_target["roots"] and run_target["roots"],
                  f"{api}: {variant}/{module} is not closed in the summarized run")

    for path in HERE.rglob("*"):
        if path.is_file() and "__pycache__" not in path.parts and path.name != "check.py":
            data = path.read_bytes()
            check(not any(p in data for p in LOCAL_PREFIXES), f"absolute local path in {path.name}")

    if errors:
        for error in errors:
            print("error:", error, file=sys.stderr)
        return 1
    print(f"publication draft: {len(claims)} claims checked against run {summary.get('run_id')}: ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
