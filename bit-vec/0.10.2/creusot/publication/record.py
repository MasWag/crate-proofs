#!/usr/bin/env python3
"""Record only the proved selection. Run from the Creusot environment."""
from pathlib import Path
import json
import os
import subprocess
import sys

here = Path(__file__).resolve().parent
subprocess.run([sys.executable, here / "check.py"], check=True)
targets = json.loads((here.parent / "targets.json").read_text())["claimed"]
paths = [f"verif/bit_vec_rlib/{name}.coma" for name in targets]
os.chdir(here / "crate")
os.execvp("cargo", ["cargo", "proofs", "run", "--", "cargo", "creusot",
                    "--no-cache", "--why3session", "-j", "4", *paths])
