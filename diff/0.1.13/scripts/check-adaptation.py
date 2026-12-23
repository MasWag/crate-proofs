"""Check Vec2 against the locked release at both source and extraction levels."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
release = root / ".work/source"
profile = root / "aeneas/profiles/default"
dp = (root / "verification/adaptation/src/dp.rs").read_text()
original = (release / "src/lib.rs").read_text()
if dp[dp.index("pub struct Vec2"):].replace("pub ", "") != original[original.index("struct Vec2"):]:
    raise ValueError("Vec2 source differs by more than visibility")


def definitions(model):
    result = {}
    for block in re.split(r"(?m)^/--|^end diff", model.read_text()):
        if " -/\n" not in block:
            continue
        body = block.split(" -/\n", 1)[1].replace("dp.Vec2", "Vec2")
        tokens = body.split()
        if len(tokens) > 1 and tokens[1] in ("Vec2", "Vec2.new", "Vec2.get", "Vec2.set"):
            if tokens[1] in result:
                raise ValueError("Duplicate declaration")
            result[tokens[1]] = tokens
    return result


run = Path(os.environ["AENEAS_RUN_DIR"])
with tempfile.TemporaryDirectory(prefix="diff-vec2-", dir="/private/tmp") as directory:
    source = Path(directory) / "source"
    shutil.copytree(release, source)
    subprocess.run(["python3.11", root / "../../scripts/aeneas-extract.py", source,
                    "--config", profile / "release.json", "--output", run / "release-vec2"],
                   check=True, env=dict(os.environ, RUSTUP_TOOLCHAIN="nightly-2026-09-17"))
raw = definitions(run / "release-vec2/Release.lean")
checked = definitions(profile / "proofs/Generated/aarch64-apple-darwin/DpCore.lean")
if len(raw) != 4 or raw != checked:
    raise ValueError(f"Vec2 declaration mismatch {raw.keys()} vs {checked.keys()}")
print("Vec2 structure, new, get and set match after module qualification and whitespace normalization")
