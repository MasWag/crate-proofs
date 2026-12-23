#!/usr/bin/env python3.11
"""Derive (or check) the recordable publication crate `publication/crate` from the profile.

The publication crate is the profile's annotated copy (`src/`, `Cargo.toml`, `Cargo.lock`,
`why3find.json`) plus the release README, with
  * the package renamed to `anstyle-parse` (manifest and lockfile root entry), and
  * the enumerated publication-only markers below, each marked `// @publication` (inserted
    line) or `// @publication-replaces ORIGINAL` (replaced line).
The markers make Creusot skip excluded, unclaimed items in the publication build.
Use the selected targets in publication/README.md because skipped iterator methods still
generate trait refinement obligations. The additions include a doctest-only scanner gate, `creusot::no_translate` on excluded
hand-written functions (no contract, nothing trusted), `creusot-std`'s `PartialEq` derive
for the anstyle `State`/`Action` enums, and no `PartialEq`/`Eq` for `Params` under
`cfg(creusot)`. Native builds are unaffected (all markers are `cfg(creusot)`-gated).
`publication/crate/proofs.toml` and `publication/README.md` are maintained by hand.

Usage: derive-publication.py [--check]
"""

from pathlib import Path
import sys
import tarfile
import tempfile
import filecmp

ROOT = Path(__file__).resolve().parents[1]
PUBLICATION = ROOT / "publication/crate"
ARCHIVE = ROOT.parent / ".work/cache/a0571a23d2188b4aae7adc1df454cc81d6232cf37674fa717ac119f6c74d0dc1.crate"
NO_TRANSLATE = "#[cfg_attr(creusot, creusot::no_translate)] // @publication"

# (file, exact anchor line, lines inserted before it)
INSERTIONS = [
    ("lib.rs", "#[cfg(doctest)]", ["#[cfg(not(creusot))] // @publication"]),
    ("lib.rs", "    fn intermediates(&self) -> &[u8] {", ["    " + NO_TRANSLATE]),
    ("lib.rs", "    pub fn advance<P: Perform>(&mut self, performer: &mut P, byte: u8) {", ["    " + NO_TRANSLATE]),
    ("lib.rs", "    fn perform_state_change<P>(&mut self, performer: &mut P, state: State, action: Action, byte: u8)", ["    " + NO_TRANSLATE]),
    ("lib.rs", "    fn perform_action<P: Perform>(&mut self, performer: &mut P, action: Action, byte: u8) {", ["    " + NO_TRANSLATE]),
    ("lib.rs", "    fn add(&mut self, _byte: u8) -> Option<char> {", ["    " + NO_TRANSLATE]),
    ("params.rs", "    fn next(&mut self) -> Option<Self::Item> {", ["    " + NO_TRANSLATE]),
    ("params.rs", "    fn size_hint(&self) -> (usize, Option<usize>) {", ["    " + NO_TRANSLATE]),
    ("params.rs", "    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {", ["    " + NO_TRANSLATE]),
    ("state/definitions.rs", "pub(crate) const fn unpack(delta: u8) -> (State, Action) {", [NO_TRANSLATE]),
    ("state/definitions.rs", "use creusot_std::prelude::{ensures, DeepModel, View};",
     ["#[cfg(creusot)] // @publication", "use creusot_std::std::cmp::PartialEq; // @publication"]),
    ("state/mod.rs", "pub const fn state_change(state: State, byte: u8) -> (State, Action) {", [NO_TRANSLATE]),
    ("state/mod.rs", "const fn state_change_(state: State, byte: u8) -> u8 {", [NO_TRANSLATE]),
]
# (file, exact original line, replacement lines; the first carries the replaces marker)
REPLACEMENTS = [
    ("params.rs", "#[derive(Default, Clone, PartialEq, Eq)]",
     ["#[cfg_attr(not(creusot), derive(Default, Clone, PartialEq, Eq))] // @publication-replaces #[derive(Default, Clone, PartialEq, Eq)]",
      "#[cfg_attr(creusot, derive(Default, Clone))] // @publication"]),
]


def edit(name, text):
    lines = text.split("\n")
    for file, anchor, inserted in INSERTIONS:
        if file == name:
            hits = [i for i, line in enumerate(lines) if line == anchor]
            if len(hits) != 1:
                raise SystemExit(f"{file}: anchor found {len(hits)} times: {anchor}")
            lines[hits[0]:hits[0]] = inserted
    for file, original, replacement in REPLACEMENTS:
        if file == name:
            hits = [i for i, line in enumerate(lines) if line == original]
            if len(hits) != 1:
                raise SystemExit(f"{file}: original found {len(hits)} times: {original}")
            lines[hits[0]:hits[0] + 1] = replacement
    return "\n".join(lines)


def derive(out):
    for path in sorted((ROOT / "src").rglob("*.rs")):
        rel = path.relative_to(ROOT / "src").as_posix()
        target = out / "src" / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(edit(rel, path.read_text()))
    manifest = (ROOT / "Cargo.toml").read_text()
    lock = (ROOT / "Cargo.lock").read_text()
    for text, label in ((manifest, "Cargo.toml"), (lock, "Cargo.lock")):
        if text.count('name = "anstyle-parse-creusot"') != 1:
            raise SystemExit(f"unexpected package name entries in {label}")
    (out / "Cargo.toml").write_text(manifest.replace('name = "anstyle-parse-creusot"', 'name = "anstyle-parse"'))
    (out / "Cargo.lock").write_text(lock.replace('name = "anstyle-parse-creusot"', 'name = "anstyle-parse"'))
    (out / "why3find.json").write_bytes((ROOT / "why3find.json").read_bytes())
    with tarfile.open(ARCHIVE, "r:gz") as archive:
        (out / "README.md").write_bytes(archive.extractfile("anstyle-parse-1.0.1/README.md").read())


def generated(root):
    return {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()
            and p.name != "proofs.toml" and "target" not in p.relative_to(root).parts
            and "verif" not in p.relative_to(root).parts}


def main(argv):
    if argv not in ([], ["--check"]):
        raise SystemExit(__doc__)
    if argv == ["--check"]:
        with tempfile.TemporaryDirectory(prefix="anstyle-publication-") as tmp:
            out = Path(tmp)
            derive(out)
            expected, actual = generated(out), generated(PUBLICATION)
            if expected != actual:
                print("publication file set differs:", sorted(expected ^ actual))
                return 1
            bad = [name for name in sorted(expected)
                   if not filecmp.cmp(out / name, PUBLICATION / name, shallow=False)]
            for name in bad:
                print("publication file differs from its derivation:", name)
            print("publication", "check failed" if bad else "matches its derivation")
            return 1 if bad else 0
    for stale in PUBLICATION.joinpath("src").rglob("*.rs"):
        stale.unlink()
    derive(PUBLICATION)
    print("derived", PUBLICATION)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
