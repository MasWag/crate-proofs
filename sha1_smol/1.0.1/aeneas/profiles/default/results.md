# sha1_smol 1.0.1 — default profile results (unchanged release bodies)

## Local replay on 2026-12-23

The isolated offline run `default-03yjk71v` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 35 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
The count includes any supporting results in the named audit.
The local receipt is `.work/runs/default-03yjk71v/result.json`
(SHA-256 `bf2a598b33141ddd6c56471c3ffb3a7d197878348e9f03fe3d6f8f04d374a9f9`).

## Earlier evidence

Managed run `.work/runs/default-txzn4_b_` passed on `aarch64-apple-darwin`
(2026-12-15): native tests, exact regeneration of the extracted model, standard
Lake build, the named theorem audit of 35 theorems, and identical before/after
input fingerprints. Command, from the version root:
`PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0 bash scripts/verify.sh --offline`.
These are results for that run's inputs only.

Every theorem in this profile is about the **unchanged release body**, extracted
with no optional features (Charon `08d7c9d50144bd84848212c24701253585e90d1f`,
Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`, both unpatched; extraction
Rust `nightly-2026-09-17`; Lean 4.35.0). Each mapped contract states that the
generated function returns an Aeneas success with the specified value, so it
also excludes panics within the model. The audit allows only `propext`,
`Classical.choice` and `Quot.sound`.

## Mapped release-API contracts (12)

| Rust API | Theorem (`Sha1Proofs.Api`) | Contract | Premise |
| --- | --- | --- | --- |
| `Sha1::new` | `new_spec` | C-NEW: the result represents the empty message (`Rep s []`) | none |
| `<Sha1 as Default>::default` | `default_spec` | C-DEFAULT: definitionally `Sha1::new`, hence `Rep s []` | none |
| `Sha1::reset` | `reset_spec` | C-RESET: for every raw hasher, the result represents `[]`; buffer bytes are kept | none |
| `<Sha1 as Clone>::clone` | `clone_sha1_spec` | C-CLONE-SHA1: identical value, so `Rep` is preserved | none |
| `Digest::bytes` | `bytes_spec_total` | C-BYTES: the 20 bytes are the five words big-endian (`digestBytes`) | none |
| `<Digest as PartialEq>::eq` | `digest_eq_spec` | C-DEQ: equality of the five words | none |
| `<Digest as Default>::default` | `digest_default_spec` | C-DDEFAULT: five zero words | none |
| `<Digest as Clone>::clone` | `digest_clone_spec` | C-DCOPY: identity | none |
| `<DigestParseError as PartialEq>::eq` | `parse_error_eq_spec` | always `true` | none |
| `<DigestParseError as Ord>::cmp` | `parse_error_cmp_spec` | always `Equal` | none |
| `<DigestParseError as PartialOrd>::partial_cmp` | `parse_error_partial_cmp_spec` | always `Some(Equal)` | none |
| `<DigestParseError as Clone>::clone` | `parse_error_clone_spec` | identity | none |

`digest_length_spec` (C-LEN, `DIGEST_LENGTH = 20` and every serialized digest
has that length) is audited but not mapped.

`bytes_spec` is the same contract stated for a named hash value `H` and is
audited as support.

## Release-body helper theorems (21, `Sha1Proofs.Rounds`; not API claims)

The SIMD-emulating round helpers are proved on their release bodies: lane-wise
`u32x4` `Add`/`BitXor`; `sha1_first`, `sha1_first_add`, `sha1_first_half`;
`sha1msg1`/`sha1msg2` and the schedule step
(`msg_schedule_step`: `sha1msg2(sha1msg1(v_{k-4}, v_{k-3}) ^ v_{k-2}, v_{k-1}) = v_k`
for the FIPS schedule `W`); `sha1rnds4c/p/m` as four rounds with `Ch`/`Parity`/`Maj`;
`sha1_digest_round_x4` for indices 0–3 and its panic otherwise; and
`round_x4_spec`/`round_x4_fips`: one call equals FIPS rounds `t … t+3` on the
working variables (with `e` afterwards `ROTL 30 a`). Bridge lemmas relate
`u32::rotate_left` to `Sha1Spec.ROTL` and `wrapping_add` to `BitVec` addition.

## Boundaries with the unmodified tools

Diagnostics, commands and digests are recorded in
[verification/extraction-blockers.md](../../../verification/extraction-blockers.md).

- `Sha1State::process` (block compression) extracts, but the generated Lean for
  its `words.iter_mut().enumerate()` loop does not type-check against the pinned
  Aeneas library (`IterMut` model signature mismatch). The adapted profile
  rewrites only that loop and proves the compression.
- `Sha1::update`, `Sha1::digest` and `Sha1::from` do not translate: `as_block`
  dereferences a raw pointer, `update`'s closure captures two `&mut` fields, and
  there is no backend model of `<[T]>::chunks` or `clone_from_slice`. See the
  [adapted profile](../adapted/results.md).
- Derived `PartialEq`/`Ord` for `Sha1` and `Ord`/`PartialOrd` for `Digest` call
  tuple, array and slice comparisons with no backend model.
- `FromStr for Digest` needs `str::len`, `str` range slicing and
  `u32::from_str_radix`, which are not modelled; it is refuted natively
  ([SHA1-002](../../../verification/findings/SHA1-002.md),
  [SHA1-003](../../../verification/findings/SHA1-003.md)).
- Excluded: `Display`/`Debug`, `hexdigest`, `Hash` impls, serde impls,
  `std::error::Error`. See the [API ledger](api-inventory.md).

## Native tests (separate from proof)

The run executed the crate's own tests with no features, `std`, `serde` and all
features (Rust 1.94.1): 5, 6, 7 and 8 unit tests plus 2 doctests each, all
passing. The `spray_and_pray` test compares against OpenSSL on random inputs.
Findings reproducers are separate: [verification/findings](../../../verification/findings/README.md).
