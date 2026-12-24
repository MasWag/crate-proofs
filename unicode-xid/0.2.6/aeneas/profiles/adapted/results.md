# Verification results: unicode-xid 0.2.6, adapted profile

## Local replay on 2026-12-23

The isolated offline run `adapted-tsr5fc8j` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 15 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
This audit covers adapted code and supporting lemmas. Formal equivalence to the release is outside this result.
The local receipt is `.work/runs/adapted-tsr5fc8j/result.json`
(SHA-256 `aa8c889766c512deea21336480754542ce683377af6f60befc87e2994e742a0e`).

## Earlier evidence

Accepted: managed run `adapted-5598d78i` passed on 2026-12-15 JST on `aarch64-apple-darwin` (`scripts/verify.sh --offline --profile adapted`, unmodified runner, all checks enabled, default features). It covered re-derivation of `.work/adapted`, the native census (debug and release, 0 mismatches), the derivation and UCD `--check`s (before and after), byte-identical regeneration of `UnicodeXidAdapted.lean`, `lake clean` + build, and the audit of 15 theorems; the audit allows only `propext`, `Classical.choice` and `Quot.sound`. Input fingerprints were identical before and after. History: earlier preflight runs (e.g. `adapted-xyo10l29`, 2026-12-14) used a relaxed tool-origin URL check while the shared Aeneas checkout's remote URL had been rewritten by another process; they are not acceptance evidence.

## Checked guarantees

| Subject | Theorem (module) | Guarantee |
| --- | --- | --- |
| `adapted.is_xid_start_u32` (transcription of `<char as UnicodeXID>::is_xid_start`) | `unicode_xid.proofs.is_xid_start_u32_spec` (`Proofs.Classify`) | Contract A1: for every `u32` `c`, returns `.ok (UnicodeXidSpec.xidStart c.val)` |
| `adapted.is_xid_continue_u32` (transcription of `<char as UnicodeXID>::is_xid_continue`) | `unicode_xid.proofs.is_xid_continue_u32_spec` (`Proofs.Classify`) | Contract A2: for every `u32` `c`, returns `.ok (UnicodeXidSpec.xidContinue c.val)` |
| Transcribed `derived_property::XID_Start` / `XID_Continue` | `XID_Start_spec`, `XID_Continue_spec` (`Proofs.Tables`) | Exact Unicode 16.0.0 membership for every `u32` |
| Generated tables | `xid_start_table_eq`, `xid_continue_table_eq` (`Proofs.Tables`) | Entries `0..684` / `0..800`, read through `adapted.entry`, equal the independent UCD range lists (kernel computation) |
| Table accessor | `entry_spec` (`Proofs.Tables`) | Row-major read succeeds below `64 * rows` |
| Transcribed `binary_search_by` | `bsearch_range_table_spec`, `binary_search_range_loop_spec` (`Proofs.BinarySearch`) | On sorted disjoint intervals: terminates, stays in bounds, returns `true` iff some interval contains `c` |
| ASCII fast paths | `ascii_xidStart`, `ascii_xidContinue` (`Proofs.Classify`) | Below `0x80` the UCD properties are exactly the fast-path sets |
| Reference | `UnicodeXidSpec.xid*Ranges_sorted`, `xid*_false_of_not_scalar` (`Spec.UnicodeXidSpec`) | Reference ranges sorted/disjoint/non-adjacent; no surrogate or value above `0x10FFFF` is a member |

The contracts are the unweakened Lean propositions in [Spec/Contracts.lean](proofs/Spec/Contracts.lean),
written by the specification designer before the proofs (see the
[specification](specification.md); its change log has no entries after the initial
version). The audit allows only `propext`, `Classical.choice` and `Quot.sound`; no
`sorry`, custom axiom or native decision is used (`decide +kernel` is kernel-checked).
The [theorem inventory](theorems.json) records 15 audited theorems; the
managed [report mapping](proofs.toml) is empty: the release `char` bodies are not extracted, so A1/A2 are not recorder mappings for the release methods (repository precedent). `publication_candidate_mappings` in theorems.json prepares that mapping for the publication package, pending user approval.

## What is and is not established

- The theorems are about the Aeneas-generated model of the add-only transcription in
  [adapted.rs.in](adapted.rs.in), derived from the locked release by
  [derive-adapted.py](../../../scripts/derive-adapted.py). They are not proofs of the
  release `char` bodies, which unmodified Aeneas cannot translate (probe logs:
  `.work/probes/release-1/aeneas.log`, `.work/probes/charprobe/out-*/aeneas.log`):
  `char` ordering ("Invalid inputs for binop"), non-ASCII `char` literals ("Float,
  string, non-ASCII chars and byte string literals are unsupported"), `char as u32`
  ("Unreachable") and `core::slice::binary_search_by` (emitted as an `axiom`).
- Transcription differences: `char` replaced by its scalar value; the comparator closure
  is the named `range_cmp`; `binary_search_by` is transcribed from
  `library/core/src/slice/mod.rs` with checked indexing and a `match` instead of
  `hint::select_unpredictable`; each table is stored as 64-entry rows plus its entry
  count (last row padded with `(0, 0)`, never read), because the unmodified Lean backend
  fails on a single 684/800-element array literal (`maximum recursion depth`, retained in
  `.work/probes/flat-table-build.log` for the flat probe model SHA-256
  `5414907b2f0572c30d03967cdf49788c250f1116a1bc0d51662ce183a83ece14`).
- Trusted, not checked in Lean: `char as u32` is the scalar value and `char` ordering is
  scalar ordering; the transcription is faithful; the release's `binary_search_by` meets
  its documented sorted-slice contract (the tables are proved sorted and disjoint); the
  UCD generator; Charon/Aeneas translation and the Aeneas standard-library models.
- Only Unicode 16.0.0, `aarch64-apple-darwin`, default features.

## Native evidence (separate from proof)

The run's native steps re-derived `.work/adapted` and ran the
[census](../../../verification/native/src/main.rs) in debug and release builds: for all
1,112,064 `char` values the release methods, the transcribed functions and the reference ranges agree (both compiled from
`.work/adapted`, i.e. the release source plus the appended module); the transcribed functions return `false` on all 2,048
surrogates, on `0x110000..=0x11FFFF` and on the top 65,536 `u32` values (133,120
non-scalar values). Mismatches: 0.

## Reproduction

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
bash unicode-xid/0.2.6/scripts/verify.sh --offline --profile adapted
```

Prerequisites: prepared shared tool store, `.work/unicode-reference/DerivedCoreProperties.txt`
(SHA-256 `39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd`) and a Lake
package cache (`AENEAS_LAKE_CACHE`). Run directories stay under the ignored `.work/runs/`.
