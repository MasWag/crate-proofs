#!/usr/bin/env python3
"""Vendored-release correspondence for the bit-set 0.11.1 Creusot profile.

`vendor.py check` strips enumerated annotation lines (suffix `//@`) and glue
lines (suffix `//~G`), maps adapted lines (suffix `//~A<id>`) back to the
release text recorded in `vendor.json`, and compares the result byte-for-byte
with the release segments listed there.  `vendor.py generate FILE` prints the
release-derived skeleton of FILE (used once when vendoring).
"""
import json, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CFG = json.loads((ROOT / "scripts/vendor.json").read_text())


def release_lines(name):
    base = {"bit-set": ROOT.parent / ".work/source/src",
            "bit-vec": Path(CFG["bit_vec_source"]).expanduser()}
    crate, rel = name.split(":")
    return (base[crate] / rel).read_text().split("\n")


def item(lines, line):
    i = line - 1
    start = i
    while start > 0 and (lines[start - 1].strip().startswith(("///", "#["))):
        start -= 1
    if lines[i].rstrip().endswith("{}") or lines[i].rstrip().endswith(";"):
        return lines[start:i + 1]
    indent = len(lines[i]) - len(lines[i].lstrip())
    end = i
    while lines[end] != " " * indent + "}":
        end += 1
    return lines[start:end + 1]


def expected(target):
    out = []
    for entry in CFG["files"][target]:
        kind = entry[0]
        if kind == "file":
            out.extend(release_lines(entry[1]))
        elif kind == "lines":
            out.extend(release_lines(entry[1])[entry[2] - 1:entry[3]])
        elif kind == "item":
            out.extend(item(release_lines(entry[1]), entry[2]))
        elif kind == "blank":
            out.append("")
        else:
            raise ValueError(entry)
    return out


MARK = re.compile(r"\s*//(@\{|@\}|@|~G|~X|~M|~A[0-9A-Za-z]+)$")


def strip(target):
    text = (ROOT / "src" / target).read_text().split("\n")
    adapt = CFG["adaptations"]
    out, used = [], set()
    block = False
    attr_depth = 0
    for number, line in enumerate(text, 1):
        if line == "//@{":
            if block:
                raise ValueError(f"{target}:{number}: nested annotation block")
            block = True
            continue
        if line == "//@}":
            if not block:
                raise ValueError(f"{target}:{number}: unbalanced annotation block")
            block = False
            continue
        if block:
            continue
        m = MARK.search(line)
        if not m:
            if "//@" in line or "//~" in line:
                raise ValueError(f"{target}:{number}: marker not at end of line")
            out.append(line)
            continue
        tag = m.group(1)
        if tag in ("@", "~G", "~X"):
            code = line[:m.start()].strip()
            if attr_depth > 0:
                attr_depth += depth_delta(code)
            elif code.startswith("#[") or code.startswith("#![") :
                attr_depth = depth_delta(code)
            elif tag == "@" and re.fullmatch(r"let \w+ = snapshot!\(.*\);", code):
                pass
            elif tag == "~G" and re.fullmatch(r"(pub(\(crate\))? )?(use [\w:{}*, ]+;|mod \w+;|extern crate \w+;)", code):
                pass
            elif tag == "@" and re.fullmatch(r"use [\w:{}*, ]+;", code):
                pass
            else:
                raise ValueError(f"{target}:{number}: annotation-tagged line is not an attribute, "
                                 f"snapshot or use declaration: {code!r}")
            if attr_depth < 0:
                raise ValueError(f"{target}:{number}: unbalanced annotation attribute")
            continue
        if attr_depth:
            raise ValueError(f"{target}:{number}: unterminated annotation attribute before code")
        body = line[:m.start()]
        key = "M" if tag == "~M" else tag[2:]
        pairs = adapt[key]["lines"]
        match = [p for p in pairs if p[0] == body]
        if len(match) != 1:
            raise ValueError(f"{target}:{number}: adapted line not in table: {body!r}")
        if match[0][1] is not None:
            out.append(match[0][1])
        used.add((key, body))
    if block:
        raise ValueError(f"{target}: unterminated annotation block")
    return out, used


def depth_delta(code):
    """Bracket balance of one annotation line (attributes may span several lines)."""
    return sum(code.count(c) for c in "([{") - sum(code.count(c) for c in ")]}")


def check():
    ok = True
    used_all = set()
    for target in CFG["files"]:
        got, used = strip(target)
        used_all |= used
        want = expected(target)
        if got != want:
            ok = False
            import difflib
            sys.stdout.writelines(l + "\n" for l in difflib.unified_diff(
                want, got, f"release:{target}", f"vendored:{target}", lineterm="", n=1))
    declared = {(k, p[0]) for k, v in CFG["adaptations"].items() for p in v["lines"]}
    if declared - used_all:
        ok = False
        print("declared but unused adaptation lines:", sorted(declared - used_all))
    print("correspondence", "OK" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    if sys.argv[1:2] == ["generate"]:
        print("\n".join(expected(sys.argv[2])))
    else:
        raise SystemExit(check())
