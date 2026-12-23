"""Insert proof-only lines in a staged copy. Never rewrite a release line."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OMIT = "#[cfg(any())]"


def contract(expression):
    return f"#[ensures({expression})]"


MODELS = {
    "handler": """
use creusot_std::prelude::logic;
impl<'a, H: Utf16Handler> Utf16CharsWithHandler<'a, H> {
    #[logic]
    pub(crate) fn remaining(self) -> &'a [u16] { pearlite! { self.iter@ } }
    #[logic]
    pub(crate) fn saved(self) -> H { self.handler }
}
""",
    "indices": """
use creusot_std::prelude::logic;
impl<'a, H: Utf16Handler> Utf16CharIndicesWithHandler<'a, H> {
    #[logic]
    pub(crate) fn remaining(self) -> &'a [u16] { self.iter.remaining() }
    #[logic]
    pub(crate) fn saved(self) -> H { self.iter.saved() }
    #[logic]
    pub(crate) fn front(self) -> usize { self.front_offset }
}
""",
}


def additions(module, line, indexed, errors):
    if line.startswith("impl") and "Iterator for" in line:
        return OMIT
    if line.startswith("#[derive(Debug, PartialEq"):
        return "#[derive(creusot_std::prelude::DeepModel)]"
    if line.startswith("const REPLACEMENT_CHARACTER_AS_BMP"):
        return OMIT
    if line.startswith("fn surrogate_next"):
        return OMIT
    if line.startswith("fn error("):
        if not errors:
            return OMIT
        if module == "handler":
            if "H::Output" in line:
                return contract("H::error.postcondition((&self.handler,), result)")
            return OMIT
        return contract("result == Err(Utf16CharsError)")
    if module == "lib" and errors and (line == "mod basic;" or line.startswith("pub use crate::basic::")):
        return OMIT
    if line.startswith("pub(crate) fn new()"):
        return contract("result == Self {}")
    if module in ("handler", "indices") and line.startswith("pub fn new("):
        new = "result.remaining() == code_units && result.saved() == handler"
        if module == "indices":
            new += " && result.front() == 0usize"
        return contract(new)
    if module == "macros" and line.startswith("pub fn new("):
        new = "result.inner.remaining() == code_units"
        if indexed:
            new += " && result.inner.front() == 0usize"
        return contract(new)
    if line.startswith("pub fn as_slice"):
        obj = "self.inner" if module == "macros" else "self"
        return contract(f"result@ == {obj}.remaining()@")
    if line.startswith("pub fn offset"):
        return contract("result == self.inner.front()" if module == "macros" else "result == self.front()")
    if line.startswith("pub fn handler"):
        return contract("*result == self.saved()")
    if line.startswith("fn chars(") and line.endswith("{"):
        return contract("result.inner.remaining() == self")
    if line.startswith("fn char_indices(") and line.endswith("{"):
        return contract("result.inner.remaining() == self && result.inner.front() == 0usize")


def stage(dest, errors=False):
    dest.mkdir()
    files = json.loads((ROOT / "source.lock.json").read_text())["files"]
    for name, info in files.items():
        if not name.startswith("src/") or not name.endswith(".rs"):
            continue
        raw = (ROOT / ".work/source" / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != info["sha256"]:
            raise ValueError(name)
        module = Path(name).stem
        indexed = False
        inserted = set()
        lines = []

        def insert(text):
            additions = text.splitlines(keepends=True)
            inserted.update(range(len(lines), len(lines) + len(additions)))
            lines.extend(additions)

        original = raw.decode().splitlines(keepends=True)
        for i, line in enumerate(original):
            item = line.strip()
            # Keep #[inline(always)] attached to the excluded default body.
            if errors and module == "handler" and item == "#[inline(always)]":
                signature = original[i + 1].strip()
                if signature.startswith("fn error(&self) -> Self::Output"):
                    insert("    " + signature.split(" {")[0] + ";\n")
            indexed |= item.startswith("pub struct $char_indices")
            annotation = additions(module, item, indexed, errors)
            if annotation:
                insert(annotation + "\n")
            lines.append(line)
        if module in ("handler", "indices", "basic", "report"):
            insert("\nuse creusot_std::prelude::ensures;\n")
        if module in MODELS:
            insert(MODELS[module])
        if module == "handler" and errors:
            insert("use creusot_std::std::ops::FnExt;\n")
        target = dest / Path(name).name
        target.write_text("".join(lines))
        staged = target.read_bytes().splitlines(keepends=True)
        if b"".join(row for i, row in enumerate(staged) if i not in inserted) != raw:
            raise ValueError(f"Unapproved release change in {name}")
