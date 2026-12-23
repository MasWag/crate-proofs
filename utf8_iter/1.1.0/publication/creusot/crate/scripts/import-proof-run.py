#!/usr/bin/env python3.11
"""Restore and re-audit the accepted Creusot run without replaying SMT."""
from pathlib import Path
import sys

PACKAGE = Path(__file__).resolve().parents[1]
PUBLICATION = PACKAGE.parents[1]
VERSION = PUBLICATION.parent
REPOSITORY = VERSION.parents[1]
RUN = "run-7hrri51v"
ARCHIVE_SHA = "b63482a7bacdea4a9ac03496020a27cd273c52ca73a0c218c3512111541f41c7"

sys.path[:0] = [str(REPOSITORY / "scripts"), str(VERSION / "creusot/scripts")]

from aeneas_evidence import restore
from audit import audit, check
from verify import digest, files, read_json


def main():
    evidence = PUBLICATION / "evidence"
    descriptor = read_json(evidence / "creusot-archive.json")
    check(descriptor["sha256"] == ARCHIVE_SHA, "Unrecognized Creusot archive")
    run = PACKAGE / ".work/imported-creusot" / RUN
    restore(descriptor, evidence, run)
    audit(run)
    retained = run / "workspace-inputs"
    check(all(digest(path) == digest(PACKAGE / path.relative_to(retained)) for path in files(retained)),
          "Recording package differs from the compiled workspace")
    result = read_json(run / "result.json")
    targets = read_json(VERSION / "creusot/targets.json")
    methods = sum(entry["kind"] == "concrete adapter method" for entry in targets.values())
    check(len(result["targets"]) == 103 and result["root_count"] == result["closed_root_count"] == 229
          and methods == 54, "Archived target inventory differs")


if __name__ == "__main__":
    main()
