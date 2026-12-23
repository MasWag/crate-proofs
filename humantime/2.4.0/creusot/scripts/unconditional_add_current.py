#!/usr/bin/env python3.11
"""Derive the `add-current-unconditional` variant from the annotated release copy.

The only change removes the precondition line of the private `add_current`, so its
contract is the spec's C-D-safe statement for that body (implicit `requires(true)`, same
postcondition). The body is unchanged. The variant exists to make the refutation visible in
Creusot: its `add_current` goal is expected to stay open, with the `Duration::new`
precondition as the only unproved leaf (HUMANTIME-001, witness
`"18446744073709551615s 1000ms"`). Usage: unconditional_add_current.py SRC_DIR OUT_DIR
"""

from pathlib import Path
import shutil
import sys

PRECONDITION = "#[cfg_attr(creusot, requires(add_current_no_panic(out@, sec@, nsec@)))]\n"


def derive(src: Path, out: Path) -> None:
    shutil.copytree(src, out)
    path = out / "duration.rs"
    text = path.read_text()
    if text.count(PRECONDITION) != 1:
        raise ValueError("expected exactly one add_current precondition line")
    path.write_text(text.replace(PRECONDITION, ""))


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: unconditional_add_current.py SRC_DIR OUT_DIR")
    derive(Path(sys.argv[1]), Path(sys.argv[2]))
