# Creusot results for mime 0.3.18

Run `.work/runs/run-04dmhsxx` (2026-12-23, Creusot 0.14.0, aarch64-apple-darwin) closed
**38 of 38 root goals in the 11 claimed modules**, with the prover cache disabled, checked
proof trees and Why3 sessions, and identical input and tool fingerprints before and after.
The new local `result.json` SHA-256 is
`bc20851f211b072d52892d1cfcc71f19a8a937d40828add312ddff35dbf57fa8`.
The [archived summary](evidence/summary.json) and [archive descriptor](evidence/archive.json)
refer to the earlier run. See the [publication checks](publication/README.md) for the
independent replay of the renamed package and the recorder's narrower API selection.
Command: `python3.11 scripts/verify.py` (inside the shared heavy-command semaphore).

## Checked on release bodies (claimed modules)

| Function | Contract ([specification](specification.md)) |
| --- | --- |
| `Mime::type_` | under the boundary premise, returns the characters before the slash, case-insensitive |
| `Mime::subtype` | under the boundary premises, returns the characters between the slash and the `+`/`;`/end |
| `Mime::suffix` | `None` without `+`; otherwise the characters after the `+` up to `;`/end |
| `Mime::essence_str` | under the boundary premise, the characters before `;` (or all) |
| `AsRef<str> for Mime` (+ trait refinement) | returns the stored text |
| `From<Name> for &str` | returns the name's text |
| `Name::as_str` | returns the name's text |
| `MimeIter::new` | position 0 over the given string |
| `Source::as_ref`, `Mime::semicolon` (private helpers) | return the stored text / recorded `;` offset |

These are the unchanged release bodies; they rely on the trusted standard-library model of
`str` range indexing in [src/str_model.rs](src/str_model.rs) (character-boundary
precondition, returns the characters between byte offsets) and on creusot-std's models of
`String::deref`, `str::len`, `Option::unwrap_or`/`unwrap_or_else`/`map` and closures. The
premises (ordered offsets on character boundaries, no overflow of `+ 1`) match the release
panic conditions in debug builds. The analogous index-bounds invariant is proved only for
the Aeneas byte-level copy (`parse_valid`); the character-boundary premise for release
values is not proved. The 11 claimed modules are 10 functions plus the `AsRef` trait
refinement. A grep of the claimed Coma modules finds no reference to `deep_model`,
`produces`, the trusted shims, the parser, `is_token`, `TOKEN_MAP` or `eq_ascii`.

## Translated but not claimed (68 modules)

- **Parser, `params_from_str`, `lower_ascii_with_params`, `MimeIter::next`, `is_token`:**
  bodies marked `#[trusted]` without contracts because Creusot 0.14.0 panics (ICE in
  invariant inference) on the parser loops and has no `IteratorSpec` for `Bytes`/`Chars`;
  no claim. `FromStr::from_str` therefore has no checked contract here.
- **Comparisons** (`PartialEq` for `Mime`/`Name`/`&str` in both directions, `PartialOrd`,
  `Ord`): Creusot 0.14.0 specifies these traits as equality/order of a common `DeepModel`;
  mime's case-insensitive and parameter-aware comparisons are not of that form, so the
  trait refinements cannot hold and nothing is claimed (`Mime == &str` is also refuted
  natively, MIME-007). The `DeepModel` impls (text only) make these trait-level
  specifications false; they exist only so the crate type-checks.
- `get_param`, `Params::next`/`size_hint`, `Clone`, `Hash`, `Debug`/`Display`, `Error`
  methods, constants (`#[trusted]`, see [translation probes](verification/translation.md)),
  `IteratorSpec` laws: translated without contracts; not proved or not meaningful.

## Native comparison (separate from proof)

The same run built the release and this copy natively in debug and optimized modes and
compared parse results, accessors, parameter lists, `size_hint`, `get_param`,
`Mime == &str`, `Name == &str` and complete `MimeIter` sequences on 271,462 inputs (1,419
accepted) per build: every string of up to five characters over
`a B / + ; = SP " * é , HTAB` plus nine extra inputs. All observables agreed; the copy's
own 17 unit tests passed. This is finite evidence, not equivalence.
