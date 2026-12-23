#!/usr/bin/env python3.11
"""Check that the annotated Creusot copy equals the pinned release sources after stripping
only the enumerated, marked additions.

Additions are marked in the annotated files as
  * a single line whose text ends with `// @creusot`, or
  * a block of lines from a line `// @creusot-begin` to a line `// @creusot-end` (inclusive).
A disclosed replacement is a single line `CODE // @creusot-replaces ORIGINAL`; it is restored to
ORIGINAL (with the indentation of CODE). After removing the additions and restoring the
replacements, every mapped file must be byte-identical to the release
file read from the checksum-pinned crate archive. Files that exist only in the annotated copy
must be listed in ADDED_FILES. The inventory of additions is printed as JSON (and compared with
the expected per-file counts below), so a new or removed annotation is reported.

Usage: check-correspondence.py ANNOTATED_SRC ANSTYLE_CRATE UTF8PARSE_CRATE [--json OUT]
"""

import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile

ANSTYLE_SHA256 = "a0571a23d2188b4aae7adc1df454cc81d6232cf37674fa717ac119f6c74d0dc1"
UTF8PARSE_SHA256 = "06abde3611657adf66d383f00b093d7faecc7fa57071cce2578660c9f1010821"

# annotated path -> (archive, member path inside the archive)
MAPPED = {
    "lib.rs": ("anstyle", "anstyle-parse-1.0.1/src/lib.rs"),
    "params.rs": ("anstyle", "anstyle-parse-1.0.1/src/params.rs"),
    "state/mod.rs": ("anstyle", "anstyle-parse-1.0.1/src/state/mod.rs"),
    "state/definitions.rs": ("anstyle", "anstyle-parse-1.0.1/src/state/definitions.rs"),
    "state/table.rs": ("anstyle", "anstyle-parse-1.0.1/src/state/table.rs"),
    "state/codegen.rs": ("anstyle", "anstyle-parse-1.0.1/src/state/codegen.rs"),
    "utf8parse/mod.rs": ("utf8parse", "utf8parse-0.2.2/src/lib.rs"),
    "utf8parse/types.rs": ("utf8parse", "utf8parse-0.2.2/src/types.rs"),
}
# Verification-only files (no runtime code).
ADDED_FILES = {"utf8_spec.rs", "parser_spec.rs", "std_model.rs", "utf8parse/model.rs"}
# Expected number of marked additions (single lines + blocks) per mapped file.
EXPECTED_COUNTS = {
    "lib.rs": 12,
    "params.rs": 16,
    "state/mod.rs": 0,
    "state/definitions.rs": 5,
    "state/table.rs": 0,
    "state/codegen.rs": 0,
    "utf8parse/mod.rs": 28,
    "utf8parse/types.rs": 4,
}


def read_archive(path, expected):
    data = Path(path).read_bytes()
    if hashlib.sha256(data).hexdigest() != expected:
        raise SystemExit(f"archive checksum mismatch: {path}")
    members = {}
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        for member in archive.getmembers():
            if member.isfile():
                members[member.name] = archive.extractfile(member).read()
    return members


REPLACES = " // @creusot-replaces "


def strip(text, name):
    kept, additions, block = [], [], None
    for number, line in enumerate(text.splitlines(keepends=True), 1):
        body = line.rstrip("\r\n")
        if block is not None:
            block["lines"].append(body)
            if body.strip() == "// @creusot-end":
                additions.append(block)
                block = None
            continue
        if body.strip() == "// @creusot-begin":
            block = {"file": name, "line": number, "kind": "block", "lines": [body]}
            continue
        if body.strip() == "// @creusot-end":
            raise SystemExit(f"{name}:{number}: unmatched end marker")
        if body.endswith("// @creusot"):
            additions.append({"file": name, "line": number, "kind": "line", "lines": [body]})
            continue
        if REPLACES in body:
            code, original = body.split(REPLACES, 1)
            indent = code[:len(code) - len(code.lstrip())]
            additions.append({"file": name, "line": number, "kind": "replacement",
                              "lines": [body], "original": indent + original})
            kept.append(indent + original + line[len(body):])
            continue
        kept.append(line)
    if block is not None:
        raise SystemExit(f"{name}: unterminated block from line {block['line']}")
    return "".join(kept), additions


def main(argv):
    if sys.flags.optimize:
        raise SystemExit("run without Python optimization")
    if len(argv) not in (3, 5) or (len(argv) == 5 and argv[3] != "--json"):
        raise SystemExit(__doc__)
    annotated = Path(argv[0])
    archives = {"anstyle": read_archive(argv[1], ANSTYLE_SHA256),
                "utf8parse": read_archive(argv[2], UTF8PARSE_SHA256)}
    present = {p.relative_to(annotated).as_posix() for p in annotated.rglob("*") if p.is_file()}
    if present != set(MAPPED) | ADDED_FILES:
        raise SystemExit(f"unexpected annotated file set: {sorted(present ^ (set(MAPPED) | ADDED_FILES))}")
    inventory, failures = [], []
    for name, (archive, member) in sorted(MAPPED.items()):
        stripped, additions = strip((annotated / name).read_text(), name)
        inventory.extend(additions)
        if stripped.encode() != archives[archive][member]:
            failures.append(f"{name} differs from {member} after stripping additions")
        if len(additions) != EXPECTED_COUNTS[name]:
            failures.append(f"{name}: {len(additions)} additions, expected {EXPECTED_COUNTS[name]}")
    report = {"mapped": {k: v[1] for k, v in MAPPED.items()}, "added_files": sorted(ADDED_FILES),
              "additions": inventory, "failures": failures}
    if len(argv) == 5:
        Path(argv[4]).write_text(json.dumps(report, indent=2) + "\n")
    for item in inventory:
        print(f"{item['file']}:{item['line']}: {item['kind']} ({len(item['lines'])} lines)")
    for failure in failures:
        print("FAIL:", failure)
    print("correspondence", "failed" if failures else "passed")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
