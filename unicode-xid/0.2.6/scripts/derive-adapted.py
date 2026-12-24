#!/usr/bin/env python3
"""Derive the add-only numeric extraction input .work/adapted from the locked release.

The restored release in .work/source is checked against source.lock.json and never
modified. A fresh copy receives (1) src/adapted.rs, rendered from
aeneas/profiles/adapted/adapted.rs.in with the release XID tables converted
mechanically from `('\\u{X}', '\\u{Y}')` char pairs to `(0xX, 0xY)` u32 pairs (stored as
64-entry rows, the last padded with (0x0, 0x0), with the entry count), and
(2) one appended line `#[doc(hidden)] pub mod adapted;` in src/lib.rs. The outer
manifest (with `.work/source/` stripped) and Cargo.lock make it a standalone
workspace. Every other release file stays byte-identical. Without --check the
replay replaces .work/adapted; with --check the existing tree must equal it.
This establishes derivation identity only, not semantic equivalence.
"""
import argparse
import json
import re
import shutil
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.parents[1] / 'scripts'))
from aeneas_management import source  # noqa: E402

TEMPLATE = ROOT / 'aeneas/profiles/adapted/adapted.rs.in'
TABLES = {'XID_Continue_table': 800, 'XID_Start_table': 684}
BLOCK = re.compile(r"    static (\w+): &\[\(char, char\)\] = &\[\n(.*?)\n    \];\n", re.S)
ENTRY = re.compile(r"        \('\\u\{([0-9a-f]+)\}', '\\u\{([0-9a-f]+)\}'\),")
MOD_LINE = '\n#[doc(hidden)]\npub mod adapted;\n'


CHUNK = 64


def chunked(name, rows):
    padded = rows + ['    (0x0, 0x0),'] * (-len(rows) % CHUNK)
    chunks = [padded[i:i + CHUNK] for i in range(0, len(padded), CHUNK)]
    if [row for chunk in chunks for row in chunk][:len(rows)] != rows:
        raise ValueError(f'{name}: chunking changed the table')
    parts = [f'static {name}_{k}: [(u32, u32); CHUNK] = [\n' + '\n'.join(chunk) + '\n];\n'
             for k, chunk in enumerate(chunks)]
    names = ', '.join(f'{name}_{k}' for k in range(len(chunks)))
    parts.append(f'pub static {name}: [[(u32, u32); CHUNK]; {len(chunks)}] = [{names}];\n')
    parts.append(f'pub const {name.removesuffix("_table")}_len: usize = {len(rows)};')
    return '\n'.join(parts)


def convert(tables_rs):
    found = {}
    for match in BLOCK.finditer(tables_rs):
        name, body = match.groups()
        if name in found or name not in TABLES:
            raise ValueError(f'unexpected table {name}')
        rows = []
        for line in body.split('\n'):
            entry = ENTRY.fullmatch(line)
            if not entry:
                raise ValueError(f'unexpected table line in {name}: {line!r}')
            lo, hi = (int(x, 16) for x in entry.groups())
            rows.append(f'    (0x{lo:x}, 0x{hi:x}),')
        if len(rows) != TABLES[name]:
            raise ValueError(f'{name}: {len(rows)} entries, expected {TABLES[name]}')
        found[name] = chunked(name, rows)
    if set(found) != set(TABLES):
        raise ValueError(f'missing release tables: {set(TABLES) - set(found)}')
    return found


def render(release):
    tables = convert((release / 'src/tables.rs').read_text())
    text = TEMPLATE.read_text()
    for name, rows in tables.items():
        placeholder = f'@{name}@'
        if text.count(placeholder) != 1:
            raise ValueError(f'template placeholder {placeholder} must occur once')
        text = text.replace(placeholder, rows)
    if '@' in text.replace('#[', ''):
        raise ValueError('unreplaced template placeholder')
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    work = ROOT / '.work'
    release = work / 'source'
    destination = work / 'adapted'
    lock = json.loads((ROOT / 'source.lock.json').read_text())
    source.check(release, lock)
    if destination.is_symlink():
        raise ValueError('the derived input directory must not be a symlink')
    with tempfile.TemporaryDirectory(dir=work) as temporary:
        candidate = Path(temporary) / 'adapted'
        shutil.copytree(release, candidate)
        manifest = (ROOT / 'Cargo.toml').read_text()
        (candidate / 'Cargo.toml').write_text(manifest.replace('.work/source/', ''))
        shutil.copyfile(ROOT / 'Cargo.lock', candidate / 'Cargo.lock')
        (candidate / 'src/adapted.rs').write_text(render(release))
        lib = candidate / 'src/lib.rs'
        lib.write_text(lib.read_text() + MOD_LINE)
        original, derived = source.inventory(release), source.inventory(candidate)
        changed = {p for p in original if original[p] != derived.get(p)}
        added = set(derived) - set(original)
        if changed != {'Cargo.toml', 'src/lib.rs'} or added != {'Cargo.lock', 'src/adapted.rs'}:
            raise ValueError(f'unexpected derivation changes: changed={changed} added={added}')
        if not lib.read_text().startswith((release / 'src/lib.rs').read_text()):
            raise ValueError('src/lib.rs change is not append-only')
        if args.check:
            if not destination.exists() or source.inventory(destination) != derived:
                raise ValueError('.work/adapted differs from the replayed derivation')
        else:
            if destination.exists():
                shutil.rmtree(destination)
            candidate.rename(destination)
    print('Derived .work/adapted = locked release + add-only numeric module (derivation identity, not equivalence).')


if __name__ == '__main__':
    main()
