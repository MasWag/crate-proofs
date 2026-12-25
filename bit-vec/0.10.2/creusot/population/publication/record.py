"""Record only the population count selection, without publishing."""
import os
import check

check.check()
os.chdir(check.CRATE)
os.execvp("cargo", ["cargo", "proofs", "run", "--", "cargo", "creusot",
                    "--no-cache", "--why3session", "-j", "4", *check.selection()])
