#!/usr/bin/env python3.11
"""Reproduce the module selection in proofs.rs report 81."""
import os
import subprocess
import sys

import record


def command():
    # The verification copy exposes bit_vec, but the release has no such module.
    args = [arg for arg in record.command()
            if not arg.startswith("verif/bit_set_rlib/bit_vec/")]
    targets = [arg for arg in args if arg.endswith(".coma")]
    if len(targets) != 24 or not all(
        arg.startswith(("verif/bit_set_rlib/set/", "verif/bit_set_rlib/util/"))
        for arg in targets
    ):
        raise ValueError("Review changes to the 24-module release selection")
    return ["cargo", "proofs", "run", "--", *args]


if __name__ == "__main__":
    subprocess.run([sys.executable, record.HERE / "check.py"], check=True)
    os.chdir(record.HERE / "crate")
    os.execvp("cargo", command())
