# sha1_smol 1.0.1 public API ledger

Every public item of the release, with its status in the two profiles. "Release
body" means a theorem about the unchanged crates.io body (profile `default`).
"Adapted" means a theorem about an add-only rewrite in
`aeneas/profiles/adapted/adaptation/adapted.rs` (profile `adapted`); it is
evidence about the algorithm, not a proof of the release API. Native tests are
reported separately and are never counted as proofs. Contract IDs refer to
[specification.md](specification.md).

Blocker diagnostics for release bodies: [verification/extraction-blockers.md](../../../verification/extraction-blockers.md).

Status keys: **proved** (audited theorem of the full contract), **refuted**
(native reproducer and/or checked theorem shows the intended contract fails),
**excluded** (outside the tools' model, with reason), **unproved** (in scope,
no theorem).

## Hasher `Sha1`

| API | Contract | Release body (default) | Adapted | Notes |
| --- | --- | --- | --- | --- |
| `Sha1::new` | C-NEW | proved `Sha1Proofs.new_spec` | proved (same body) | |
| `<Sha1 as Default>::default` | C-DEFAULT | proved `Sha1Proofs.default_spec` | proved (same body) | |
| `Sha1::reset` | C-RESET | proved `Sha1Proofs.reset_spec` | proved (same body) | stale buffer bytes kept (allowed) |
| `<Sha1 as Clone>::clone` | C-CLONE-SHA1 | proved `Sha1Proofs.clone_sha1_spec` | proved (same body) | |
| `Sha1::update` | C-UPDATE, C-UPDATE-SEQ | unproved: blocked (closure capturing two `&mut` fields; `as_block` raw-pointer cast; no model for `chunks`/`clone_from_slice`) | proved for `update_adapted` | premise: total message in the FIPS domain (`8·|m| < 2^64`) |
| `Sha1::digest` | C-DIGEST | unproved: blocked (`as_block` raw-pointer cast; `clone_from_slice`; release `process` model does not type-check) | proved for `digest_adapted` | premise: FIPS domain; with `Digest::bytes` gives `sha1 m` |
| `Sha1::from<D: AsRef<[u8]>>` | C-FROM | unproved: blocked (calls `update`) | proved for `from_adapted`, generic over any `AsRef` instance whose `as_ref` succeeds | neither required concrete instance (`&[u8]`, `&str`) is discharged: the pinned backend models `AsRef` only for arrays and not `str::as_bytes` |
| `Sha1::hexdigest` (`alloc`) | — | excluded: `Display`/`Formatter` output and `String` not modelled | — | does not compile with `alloc` alone: [SHA1-001](../../../verification/findings/SHA1-001.md) |
| `<Sha1 as PartialEq>::eq`, `Eq` | L-SHA1-LAWS, E-SHA1-OBS, E-SHA1-RESET | unproved: blocked (no model for tuple/slice comparison) | `sha1_eq_adapted` proved to be structural equality of every field (`Sha1Proofs.Compare.sha1_eq_spec`); E-SHA1-OBS/E-SHA1-RESET refuted (`Sha1Proofs.sha1_eq_not_observational`; reachable via `new`/`update`/`reset`: `Sha1Proofs.reset_not_eq_new`) | [SHA1-004](../../../verification/findings/SHA1-004.md) |
| `<Sha1 as PartialOrd>::partial_cmp`, `Ord::cmp` | L-SHA1-LAWS | unproved: blocked (no model for tuple/array/slice order) | not adapted | compares stale bytes like `eq` (source inspection) |
| `<Sha1 as Hash>::hash` | — | excluded: generic `Hasher` | — | |

## `Digest`

| API | Contract | Release body (default) | Adapted | Notes |
| --- | --- | --- | --- | --- |
| `Digest::bytes` | C-BYTES | proved `Sha1Proofs.bytes_spec_total` | proved (same body) | |
| `<Digest as PartialEq>::eq`, `Eq` | C-DEQ | proved `Sha1Proofs.digest_eq_spec` | proved (same body) | `ne` is the trait default, not extracted |
| `<Digest as Ord>::cmp` | C-DORD | unproved: blocked (no model for `[u32; 5]` order) | proved for `digest_cmp_adapted` (`Sha1Proofs.digest_cmp_spec`) | |
| `<Digest as PartialOrd>::partial_cmp` | C-DORD | unproved: blocked (same) | not adapted | |
| `<Digest as Clone>::clone`, `Copy` | C-DCOPY | proved `Sha1Proofs.digest_clone_spec` | proved (same body) | |
| `<Digest as Default>::default` | C-DDEFAULT | proved `Sha1Proofs.digest_default_spec` | proved (same body) | |
| `<Digest as FromStr>::from_str` | C-PARSE-* | unproved: blocked (no model for `str::len`, `str` range slicing, `u32::from_str_radix`) | not adapted | refuted natively: panics ([SHA1-002](../../../verification/findings/SHA1-002.md)); accepts `+` ([SHA1-003](../../../verification/findings/SHA1-003.md)) |
| `Display`, `Debug` for `Digest` | — | excluded: `Formatter` output not modelled | — | |
| `<Digest as Hash>::hash` | — | excluded: generic `Hasher` | — | |
| `Serialize`/`Deserialize` (`serde`) | — | excluded: generic serde traits | — | `Deserialize` calls `from_str`, so SHA1-002 applies |

## `DigestParseError` and constants

| API | Contract | Release body (default) | Notes |
| --- | --- | --- | --- |
| `<DigestParseError as PartialEq>::eq` | always `true` | proved `Sha1Proofs.parse_error_eq_spec` | |
| `<DigestParseError as Ord>::cmp` | always `Equal` | proved `Sha1Proofs.parse_error_cmp_spec` | |
| `<DigestParseError as PartialOrd>::partial_cmp` | always `Some(Equal)` | proved `Sha1Proofs.parse_error_partial_cmp_spec` | |
| `<DigestParseError as Clone>::clone`, `Copy` | identity | proved `Sha1Proofs.parse_error_clone_spec` | |
| `Display`, `Debug`, `Hash`, `std::error::Error::description` (`std`) | — | excluded: `Formatter`, generic `Hasher`, `std` feature | |
| `DIGEST_LENGTH` | C-LEN | proved `Sha1Proofs.digest_length_spec` | |

## Private core and helpers (not API claims)

| Item | Obligation | Status |
| --- | --- | --- |
| `Sha1State::process` | FIPS 180-4 compression of one block | release body: generated Lean does not type-check (`iter_mut().enumerate()` model mismatch); adapted `process_adapted` (index loop, rest verbatim): proved `Sha1Proofs.process_correct` |
| `sha1_digest_round_x4`, `sha1rnds4c/p/m`, `sha1msg1`, `sha1msg2`, `sha1_first*`, `u32x4` `Add`/`BitXor` | four FIPS rounds; schedule step; lane-wise ops | proved on release bodies (`Sha1Proofs.Rounds`) |
| `Blocks::input`, `as_block` | buffering helper obligation | release blocked; adapted `input_adapted` proved (`Sha1Proofs.Update.input_spec`); for `as_block_adapted` only the success case (length 64) is used inside the audited update/digest proofs; its failure case is not stated |
| `simd` items other than `u32x4` `Add`/`BitXor` | lane-wise ops | dead code for `lib.rs`; not extracted |
