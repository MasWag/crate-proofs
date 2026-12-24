# unicode-xid 0.2.6 default-profile specification

This profile extracts the unchanged release source in `.work/source` with the default
feature set. The specification agent wrote this document on 2026-12-14, before any proof.

## Contract D1: `UNICODE_VERSION`

The release declares `pub const UNICODE_VERSION: (u64, u64, u64) = (16, 0, 0)` in the
private module `tables`, and the crate root re-exports it.

Required theorem: the constant that Aeneas generates for `tables::UNICODE_VERSION` equals
the triple `(16, 0, 0)`. Its three components, read as natural numbers, equal
`UnicodeXidSpec.unicodeVersion`. In Lean this is `UnicodeXidContracts.IsUnicodeVersionValue`
for the generated value. If Aeneas emits a `Result`-valued body, the body must also
satisfy `UnicodeXidContracts.IsUnicodeVersionBody`. Both are defined in
[../adapted/proofs/Spec/Contracts.lean](../adapted/proofs/Spec/Contracts.lean). A local
restatement with the same meaning is acceptable here.

The reference data must have the same version. The generator checks that the pinned UCD
file is `DerivedCoreProperties-16.0.0.txt`. See the
[adapted specification](../adapted/specification.md#reference).

## Classifiers

`<char as UnicodeXID>::is_xid_start` and `<char as UnicodeXID>::is_xid_continue` compare
`char` values, use `char` literals and call `core::slice::binary_search_by` over `char`
range tables. The prover reports that unchanged Aeneas cannot translate these release
bodies. This profile therefore makes no classifier claim. The classifier contracts, the
reference and the trust boundaries are in the
[adapted specification](../adapted/specification.md). Results for this profile must not
map either classifier as verified.

## Trusted base and exclusions

The trusted base is the Lean kernel and the pinned Charon and Aeneas, with the Aeneas
model of `u64` literals. The features `no_std` (no code effect in 0.2.6) and `bench`
(nightly only) are treated as in the adapted specification.
