# Cursor verification on Apple arm64

The unchanged release model covers `RawArgs::cursor`, `RawArgs::seek`,
`RawArgs` cloning and `ArgCursor` cloning, equality and comparison. The
seek theorem assumes a 64-bit pointer width and covers every representable
incoming cursor position. The exact clone theorem preserves the modeled
argument values in order, including non-UTF-8 bytes. The proof uses the
pinned backend's `Vec` clone model and the extracted Unix `OsString` clone.

A second extraction checks release-derived source fragments. On any modeled
slice and cursor, lookup returns the item at the initial position if present.
The advance increments even at end of input and saturates at `usize::MAX`.
The borrowed byte-slice constructor and accessor preserve the entire input.
The preparation script replays the source projection against checked release
text. The fragment theorems leave the `OsString` to `OsStr` conversion and
the complete Rust `next[_os]` and `peek[_os]` bodies outside their coverage.
See [the theorem registry](theorems.json) for the exact claim boundaries.

## Local verification

The final managed run on 2026-12-14, `.work/runs/default-88ns2i5c`, passed both model
comparisons and the audit of ten theorems. Seven refer to unchanged public
methods including the derived clone and comparisons. Three refer to the
adapted fragments. Only propext, Classical.choice and Quot.sound are allowed.
The input inventory was identical before and after the run (SHA-256
`ecfbff14b565f3e84045f0273937b64379a612da7e4eefdaeeb699bd8a4f075d`). The full local run record
is `.work/runs/default-88ns2i5c/result.json`. An earlier run
`.work/runs/default-1hyex2cy` predates the RawArgs clone proof.

The separate `cargo +1.94.1 test --locked` run on the unchanged release
reported zero unit tests, 17 passing doctests and one ignored doctest. The
published crate's lockfile is preserved. For an offline run, point
`CARGO_HOME` to a cache containing the five locked development dependencies.
The local run used `.work/cargo-home`.

## Unchanged release extraction boundaries

- `RawArgs::next_os` and `RawArgs::peek_os` reach a shared-borrow closure that
  the pinned Aeneas interpreter cannot end. The corresponding parsed variants
  also reach an unsupported `FnOnce` adapter. `remaining` reaches the
  shared-borrow problem and an unmapped `Iterator::map` model.
- `RawArgs` default construction requires `Vec::default`. An opaque selection
  emits a declaration without a body. A transparent selection reaches an
  unsupported alignment-to-`NonNull<u8>` transmute in Rust's allocation layer.
- `RawArgs` equality reaches an interpreter error in the raw vector accessor
  via `OsString::deref`. The generated output also declares an opaque
  `core::intrinsics::compare_bytes`.
- For `ParsedArg::{new,to_value_os}`, the extractor can emit complete
  application definitions with the Unix OS-string types included. Lean then
  reports `Function expected at Slice` on `inner : Slice Std.U8` in the
  generated `std.sys.os_str.bytes.Slice` structure. The local structure
  shadows the generic Aeneas slice model at that field. `ParsedArg::is_empty`
  with its original dependency body selected trips an inconsistent
  pointer-metadata projection earlier, during translation.

Reproduce the `ParsedArg` name-resolution failure from the version directory
with Bash after managed setup. The output goes to a fresh ignored directory.

```bash
source scripts/environment.sh
export CARGO_HOME="$PWD/.work/cargo-home"
export PATH="$PWD/.work/selected-tools/aeneas/bin:$PWD/.work/selected-tools/aeneas/charon/bin:$PATH"
trial=$(mktemp -d "$PWD/.work/parsed-arg-slice.XXXXXXXX")
cat > "$trial/config.json" <<'JSON'
{
  "entries": ["crate::ParsedArg::new", "crate::ParsedArg::to_value_os"],
  "remove_unused_clauses": true,
  "dependency_include": ["std::ffi::os_str::OsStr", "std::sys::os_str::bytes::Slice"],
  "models": {"ClapLex.lean": ["ParsedArg.new", "ParsedArg.to_value_os"]},
  "llbc": "ClapLex.llbc",
  "cargo_args": ["--lib", "--locked"]
}
JSON
python3.11 ../../scripts/aeneas-extract.py . --config "$trial/config.json" --output "$trial/generated"
(cd .work/build/default/aarch64-apple-darwin/proofs &&
  lake env lean "$trial/generated/ClapLex.lean")
```

## Archived run

The [summary](evidence/summary.json) and [descriptor](evidence/archive.json)
identify the final run. Verify the local archive from the version root with
`python3.11 ../../scripts/aeneas_evidence.py verify aeneas/profiles/default/evidence/archive.json --store .work/evidence-archives`.
