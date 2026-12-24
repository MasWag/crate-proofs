# unicode-xid 0.2.6 adapted-profile specification

The specification agent wrote this document and the contracts it names on 2026-12-14,
before any proof and before any adapted Lean existed. It did not read the crate's range
tables in `src/tables.rs`. From that file it read only the `UNICODE_VERSION` line and the
public declarations. The reference is built from the Unicode Character Database alone.

The contracts below are fixed. A prover may not weaken them to fit an implementation
lemma. Any change, including a syntax-only repair, must be recorded with its reason in
the [Change log](#change-log).

## Release API

The release is `unicode-xid` 0.2.6, restored unchanged in `.work/source`. The crate is
`#![no_std]` and `#![forbid(unsafe_code)]`. Module `tables` is private. The public items
are:

| Item | Signature | Documented meaning |
| --- | --- | --- |
| trait `UnicodeXID` | `fn is_xid_start(self) -> bool; fn is_xid_continue(self) -> bool;` | Methods for classifying identifier characters |
| `<char as UnicodeXID>::is_xid_start` | `char -> bool` | The character has the `XID_Start` derived property of UAX #31 |
| `<char as UnicodeXID>::is_xid_continue` | `char -> bool` | The character has the `XID_Continue` derived property of UAX #31 |
| `UNICODE_VERSION` | `(u64, u64, u64)`, re-exported from `tables` | The Unicode version of the data, `(16, 0, 0)` |

`char` is the only implementer of `UnicodeXID`. The full list, with features, is in
[api-inventory.md](api-inventory.md).

## Observables

- The classifiers return one `bool`. They have no other observable effect. A panic, an
  arithmetic failure or an out-of-bounds access is a contract violation.
- `UNICODE_VERSION` is a constant triple of `u64`.

## Reference

The reference is the official Unicode 16.0.0 file
[DerivedCoreProperties.txt](https://www.unicode.org/Public/16.0.0/ucd/DerivedCoreProperties.txt).
Its first line is `# DerivedCoreProperties-16.0.0.txt`. Its SHA-256 is
`39d35161f2954497f69e08bdb9e701493f476a3d30222de20028feda36c1dabd`. The working copy
lives in the ignored `.work/unicode-reference/` directory. The Unicode license is in
[reference/LICENSE-UNICODE](../../../reference/LICENSE-UNICODE).

`scripts/generate-unicode-spec.py` checks the SHA-256 and the header line. It collects
every line whose property field is `XID_Start` or `XID_Continue`. It sorts the closed
intervals and merges overlapping or adjacent ones. It then checks that the merged ranges
are sorted, disjoint, non-adjacent, inside `0..=0x10FFFF` and clear of the surrogate
block. It checks that the code point totals equal the file's `# Total code points` lines,
and that `XID_Start` is contained in `XID_Continue`. It writes two outputs:

- [reference/xid-ranges.json](../../../reference/xid-ranges.json)
- [proofs/Spec/UnicodeXidSpec.lean](proofs/Spec/UnicodeXidSpec.lean)

| Property | Merged closed intervals | Code points |
| --- | --- | --- |
| `XID_Start` | 684 | 141246 |
| `XID_Continue` | 800 | 144522 |

To reproduce both outputs byte for byte, run this command from the version directory.
It fails if either file is stale.

```sh
python3 scripts/generate-unicode-spec.py .work/unicode-reference/DerivedCoreProperties.txt --check
```

The Lean module imports only Lean's `Init`. It defines the following in namespace
`UnicodeXidSpec`:

| Name | Type | Meaning |
| --- | --- | --- |
| `xidStartRanges`, `xidContinueRanges` | `List (Nat × Nat)` | The merged closed intervals from the file |
| `InRanges` | `List (Nat × Nat) → Nat → Prop` | `∃ r ∈ rs, r.1 ≤ n ∧ n ≤ r.2` |
| `XidStart`, `XidContinue` | `Nat → Prop` | `InRanges` of the matching list |
| `xidStart`, `xidContinue` | `Nat → Bool` | `List.any` over the matching list |
| `IsScalar` | `Nat → Prop` | `n < 0x110000 ∧ ¬ (0xD800 ≤ n ∧ n ≤ 0xDFFF)`, the Rust `char` domain |
| `unicodeVersion` | `Nat × Nat × Nat` | `(16, 0, 0)` |

The module proves these facts in the kernel:

- `xidStart_iff (n) : xidStart n = true ↔ XidStart n`, and `xidContinue_iff` likewise.
- `xidStartRanges_sorted` and `xidContinueRanges_sorted`: each list is sorted, disjoint,
  non-adjacent and below `0x110000`.
- `xidStart_isScalar`, `xidContinue_isScalar`: membership implies `IsScalar`.
- `xidStart_false_of_not_scalar`, `xidContinue_false_of_not_scalar`: a value outside
  `IsScalar` is in neither property.

The list form is the meaning of the specification. A prover may build a faster
representation, such as a search tree or the crate's own table. A proof that uses one must
also prove it equal to `xidStart` or `xidContinue` for every `n`.

## Contracts

The contracts are Lean propositions in
[proofs/Spec/Contracts.lean](proofs/Spec/Contracts.lean), namespace `UnicodeXidContracts`.
Their subjects are the functions that Aeneas generates for the adapted source (see
[Adapted source](#adapted-source)):

- `unicode_xid.adapted.is_xid_start_u32 : Aeneas.Std.U32 → Aeneas.Std.Result Bool`
- `unicode_xid.adapted.is_xid_continue_u32 : Aeneas.Std.U32 → Aeneas.Std.Result Bool`

The final generated names may differ slightly. The theorem must be about the generated
definition itself, not about a hand-written copy.

| ID | Required theorem | Proposition |
| --- | --- | --- |
| A1 | `IsXidStartContract unicode_xid.adapted.is_xid_start_u32` | `∀ c : U32, f c = .ok (UnicodeXidSpec.xidStart c.val)` |
| A2 | `IsXidContinueContract unicode_xid.adapted.is_xid_continue_u32` | `∀ c : U32, f c = .ok (UnicodeXidSpec.xidContinue c.val)` |

Both contracts are total-success contracts over every `u32`, including `0`,
`0xD800..=0xDFFF`, `0x110000` and `u32::MAX`. They carry no premise. The reference
property is false on surrogates and above `0x10FFFF`, so on those inputs the contracts
require `.ok false`. This is stronger than the public API needs, because a `char` is never
a surrogate or above `0x10FFFF`.

`IsXidStartScalarContract` and `IsXidContinueScalarContract` restrict the contracts to
`IsScalar c.val`. They state exactly what the public `char` API needs. They follow from
A1 and A2 by `IsXidStartContract.scalar` and `IsXidContinueContract.scalar`. They are
not substitutes for A1 and A2. Proving only a scalar version is a weakening, and the
change log must record it.

The version contract is in the [default specification](../default/specification.md). It
is stated in Lean as `IsUnicodeVersionValue` and `IsUnicodeVersionBody` in the same
contracts file.

## Public API claims

For a Rust `char` `ch` with scalar value `n = ch as u32`, the public claims are as follows:

- `ch.is_xid_start()` returns `true` exactly when `UnicodeXidSpec.XidStart n` holds.
- `ch.is_xid_continue()` returns `true` exactly when `UnicodeXidSpec.XidContinue n` holds.
- Both calls return without panicking.

A1 and A2 establish these claims only together with the trusted boundaries listed below.
Lean does not check those boundaries. Report the public API as verified through the
adapted profile, under those boundaries. Do not report it as a release-body proof.

## Adapted source

Unchanged Aeneas cannot translate ordering comparisons on `char`, `char as u32`,
non-ASCII `char` literals or `core::slice::binary_search_by`. The adapted profile
therefore extracts a separate numeric copy of the classifiers. The adaptation must meet
these rules:

- It is add-only. Release items keep their bodies and signatures.
- `is_xid_start_u32` and `is_xid_continue_u32` keep the release method bodies, with each
  `char` literal replaced by its scalar value: `'a'` = 0x61, `'z'` = 0x7A, `'A'` = 0x41,
  `'Z'` = 0x5A, `'0'` = 0x30, `'9'` = 0x39, `'_'` = 0x5F, `'\x7f'` = 0x7F.
- The table lookup uses the release range tables, with each bound replaced by its scalar
  value. A transcription of `binary_search_by` replaces the library call, with the same
  comparator and the same use of the result.
- The patch, a table-bound conversion check and the correspondence argument are recorded
  in the profile.

## Trusted base

These items are not checked in Lean:

1. The pinned UCD file is the official Unicode 16.0.0 data, and the generator turns it
   into the Lean lists faithfully. The SHA-256, the header check, the total code point
   check and `--check` reproduction reduce, but do not remove, this trust.
2. The Lean 4 kernel and the `Init` library. The pinned Charon and Aeneas faithfully
   translate the adapted Rust, and the Aeneas `Std` library models `u32` arithmetic,
   comparisons and slice indexing correctly.
3. The `char` boundary. For a `char` `ch`, `ch as u32` is its Unicode scalar value. Rust
   `char` ordering and equality are the ordering and equality of scalar values.
4. The adaptation is faithful. The literal and table-bound substitutions preserve every
   value. The transcription of `core::slice::binary_search_by` gives the same `is_ok()`
   result as the library call on the release tables.
   - Recommendation: prove in Lean that the transcribed table is sorted and disjoint under
     the comparator. Then item 4 needs only the documented guarantee of `binary_search_by`
     on a sorted slice. Without that proof, item 4 also trusts the ordering of the tables.
5. Rust standard-library semantics for the operations used: comparisons, `&&` and `||`,
   slice access and `binary_search_by`.

Native tests support items 3 and 4. They run every `char` through the release method and
the adapted function and compare the results. They also compare both against
`reference/xid-ranges.json`, and check that every non-scalar `u32` gives `false` in the
adapted functions. The release ships `tests/exhaustive_tests.rs`. Native tests are
evidence about executions. They are not formal proof, and results must list them
separately from the Lean theorems.

## Not claimed

- No claim about any Unicode version other than 16.0.0. The proofs fix the data to the
  pinned file.
- No claim that `XID_Start` and `XID_Continue` from the UCD agree with the prose of
  UAX #31. The UCD file is the definition used.
- No claim about performance, inlining or the ASCII fast path, beyond its contribution to
  the result.
- No claim about the release `char` bodies as extracted Lean. They do not extract with
  unchanged Aeneas. Release correspondence rests on the adaptation rules and the
  boundaries above.
- No claim about the crate's benchmarks or test code.

## Features and targets

| Feature | Effect in 0.2.6 | Treatment |
| --- | --- | --- |
| `default = []` | None | The verified configuration |
| `no_std = []` | The README says it "eliminates dependence on std". In 0.2.6 the crate is unconditionally `#![no_std]`, and the library source has no `cfg(feature = "no_std")`. The feature therefore changes no code. | Covered by the default configuration. No separate obligation. |
| `bench = []` | Enables `#![feature(test, unicode_internals)]` and `extern crate test`. It needs a nightly compiler and adds no public API. | Excluded from formal scope. Nightly-only benchmark support with no API of its own. |

The classifier results do not depend on the target. `u32` and `u64` have the same widths
on every target.

## Change log

| Date | Change | Reason | Approved by |
| --- | --- | --- | --- |
| 2026-12-14 | Initial contracts A1, A2 and the reference generator | First version, written before proofs | Specification designer |
