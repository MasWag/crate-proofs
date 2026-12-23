# Verification results — default profile

## Local replay on 2026-12-23

The isolated offline run `default-lhcwngeu` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 18 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
The count includes any supporting results in the named audit.
The local receipt is `.work/runs/default-lhcwngeu/result.json`
(SHA-256 `1ee0659cdbbb0aa5b27f8ecd0b22bb0eef877ebcc7eeeb2a36fb22b82da58962`).

## Earlier evidence

Accepted run: `default-drnjde1t` (local, ignored `.work/runs/`), 2026-12-15, host and target
`aarch64-apple-darwin`, command `bash scripts/verify.sh --offline`; `result.json` status `passed`
(SHA-256 `eb4c61d2848305911c631f0077fa199b0efe47a4fa9c392d796f73c327e5880a`). Input fingerprints
before and after the run were identical. Tools: Aeneas `be86ab0f`, Charon `08d7c9d5`, Lean 4.35.0,
extraction Rust `nightly-2026-09-17`, native Rust 1.94.1 (tool store `1637c2ad…`, unpatched
Aeneas/Charon).

## Formal results (release bodies, `--no-default-features`)

- Extraction: the regenerated `DataEncoding.lean` equals the maintained copy byte for byte.
- Audit: 18 named theorems, transitive axioms only `propext`, `Classical.choice`, `Quot.sound`.
  16 are mapped API claims ([proofs.toml](proofs.toml)): `Character::{is_symbol, is_padding,
  is_ignored, is_invalid}`, `Encoding::{bit_width, encode_align}` (18 constants), derived
  `PartialEq::eq`/`Clone::clone` for `DecodeKind`, `DecodeError`, `DecodePartial`, `Character`,
  `Encoding`. Two are supporting: `consts_valid` (C-CONST-PARAMS bridge, kernel evaluation of all
  18 tables against [SpecModel.lean](proofs/SpecModel.lean)) and `consts_params`.
- Proved in Lean but not audited/claimed: `interpret_byte_consts` (C-INTERPRET) depends on the
  Aeneas library axiom `Aeneas.Std.core.fmt.Formatter` through `Result::unwrap`'s `Debug`
  instance in `Encoding::val`.
- Not extractable from release bodies: `encode_len`, `encode_mut`, `decode_len`, `decode_mut`,
  `is_canonical` (see [adapted specification](../adapted/specification.md)). Status of every
  public API: [api-inventory.md](api-inventory.md).

## Native observations (not proof)

- `cargo test --locked --offline` (default features): 42 doctests passed, 1 ignored.
- Reproducer harness `verification/native` in debug and release: all 11 `OBSERVED` checks hold,
  no `UNEXPECTED` (findings DE-001…DE-005).
- `--no-default-features` doctests are not run: they need `alloc`.
