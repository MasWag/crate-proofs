# unicode-xid 0.2.6 scalar model results

The 2026-12-24 managed verification `scalar-fbfc0zn1` passed on macOS arm64.
The source is the locked release. Both tables remain immutable Rust statics.
See the [specification](specification.md) for the LLBC adaptation and
standard-library observation model.

## Formal results

All 16 [named roots](theorems.json) passed the transitive Lean axiom audit.
The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
The original Charon extraction and its scalar-normalized copy passed structural
comparison. Aeneas regenerated both maintained model files byte for byte.

| Classifier | Character contract | UCD table equality | Agreement with earlier transcription |
| --- | --- | --- | --- |
| `<char as UnicodeXID>::is_xid_start` | `UnicodeRelease.startChar` | `tableStart` | `agreeStart` |
| `<char as UnicodeXID>::is_xid_continue` | `UnicodeRelease.continueChar` | `tableContinue` | `agreeContinue` |

Each character contract proves success and exact Unicode 16.0.0 membership.
The classifier proofs require a representation-preserving translation of
character values and the standard `binary_search_by` success contract. Lean
checks the comparison embedding, state preservation and the search ordering
premise. No unnormalized extraction, search index or standard-library body
proof is claimed. There are no recorder mappings.

## Native and diagnostic checks

Four release unit tests passed. The independent bitmap census agreed for
all 1,112,064 Rust characters in both debug and optimized builds of the
original release library. Separate in-memory negative controls on the
earlier `scalar-nfgp_0xk` extraction changed static mutability, a comparison
operator and a literal. The structural checker rejected each mutation.

## Local receipts

Run `bash scripts/verify.sh --profile scalar --offline` from the version
root after [setup](specification.md#reproduction). The matched input
fingerprints and all saved run file hashes were checked. SHA-256 digests
below are relative to `.work/runs/scalar-fbfc0zn1/`.

| File | SHA-256 |
| --- | --- |
| `result.json` | `d0e1400797cccbd554d67c8a14bef89fe4f0048932362bbc053b4d319c877a5b` |
| `inputs-before.json` and `inputs-after.json` | `0be4f445b31919ef0ac0256a07627f96bf512b92bfbe0f2dc490a17f73d28dfe` |
| `audit/result.json` | `80cf47a4c5234bbf92d7f56258997138ed62cde23b264eb2fe542b21f2fcc97f` |
| `scalar/receipt.json` | `2c4d593fed6635d137d9c786264b4710b8d5f570fc8708811dfa6d9d83890cd5` |
