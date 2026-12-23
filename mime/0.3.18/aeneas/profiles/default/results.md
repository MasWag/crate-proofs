# mime 0.3.18 default profile: results

## Local replay on 2026-12-23

The isolated offline run `default-w7i4swka` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 10 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
The count includes any supporting results in the named audit.
The local receipt is `.work/runs/default-w7i4swka/result.json`
(SHA-256 `751c41f4fb122c1f111a1874e90a9d4567f801c81bce75acd37a392f47dd122a`).

## Earlier evidence

Managed run `.work/runs/default-504mnc0c` passed on `aarch64-apple-darwin`
(2026-12-15, final run after review fixes): exact regeneration of `proofs/Generated/aarch64-apple-darwin/Mime.lean`,
standard Lake build, the named theorem audit of 10 theorems, the release's own native
tests, and identical before/after input fingerprints. Command, from the version root:
`AENEAS_LAKE_CACHE=<prepared packages> PATH=/opt/homebrew/opt/rustup/bin:$PATH bash scripts/verify.sh --offline`.
Evidence: [summary](evidence/summary.json), local archive descriptor [archive.json](evidence/archive.json).

Every theorem here is about the **unchanged release body** and is an equation
`f x = ok y` (total success with the exact result). The audit allows only `propext`,
`Classical.choice` and `Quot.sound`; no `sorry`, custom axiom or native decision.

## Mapped release APIs (`proofs.toml`)

| API | Theorem | Contract (spec) | Premise |
| --- | --- | --- | --- |
| `Name::as_str` | `MimeDefaultProofs.name_as_str_eq` | returns the source (D3) | none |
| `<Name as AsRef<str>>::as_ref` | `MimeDefaultProofs.name_as_ref_eq` | returns the source (D3) | none |
| `<Name as Clone>::clone` | `MimeDefaultProofs.name_clone_eq` | identical copy (D4) | none |
| `<MimeIter as Clone>::clone` | `MimeDefaultProofs.mime_iter_clone_eq` | identical copy (D4) | none |
| `MimeIter::new` | `MimeDefaultProofs.mime_iter_new_eq` | `{ pos: 0, source: s }` (D5) | none |
| `<FromStrError as Error>::description` | `MimeDefaultProofs.from_str_error_description_eq` | `"mime parse error"` (D6) | none |
| `Mime::params` | `MimeDefaultProofs.mime_params_eq` | representation → iterator state (D7) | none; does not establish the yielded parameters |

Supporting private theorems: `token_map_tchar` and `is_token_eq` (`parse::is_token` accepts
exactly RFC 7230 `tchar`, all 256 bytes checked), `is_restricted_quoted_char_eq` (D1, D2).

## Native tests (separate from proof)

`cargo test --locked --offline` on the release (Rust 1.94.1): 17 unit tests, 6 regression
tests and 6 doctests passed in the same run.

## Not proved on release bodies

`str`/`String` operations have no Aeneas model (generated code would contain axioms, which
the extractor rejects), and `parse`/`params_from_str` return from nested loops and continue
outer loops. Therefore `FromStr`, `type_`, `subtype`, `suffix`, `essence_str`, `get_param`,
`AsRef<str> for Mime`, `Mime` `Clone`/`PartialEq`/`Ord`, `Mime == &str`, `Name` comparisons,
`Params::next`/`size_hint`, `MimeIter::next` and the constants are not proved here. The
[adapted profile](../adapted/results.md) covers part of them for a byte-level rewrite;
the full ledger is the [API inventory](../adapted/api-inventory.md).
