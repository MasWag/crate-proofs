# Creusot fallback results

The fresh Creusot 0.14.0 run on macOS arm64 closed 229 root goals across 103
generated Coma files. All staged inputs, package sources, tool and model
fingerprints match before and after the run. Proof search ran with the cache
disabled, and compilation and proving both exited successfully.

The checked byte adapters return exact Unicode scalars and distinguish malformed
maximal subparts from an encoded U+FFFD in reporting mode. Forward and
backward steps each remove the corresponding endpoint of the same canonical
partition. The indexed adapters link the remaining interval to the original
input and return original byte offsets. Constructors, accessors, clones,
count, last, size hints and the slice extension implementation have concrete
contracts. The valid-string scalar specialization establishes the analogous
steps and byte indices. Minimum-lead search returns the first scalar whose
UTF-8 lead byte reaches the requested bound, or exhausts the string.

The profile verifies an adapted decoder, concrete scalar adapters,
and the checked grammar and partition lemmas. The standard-library
character conversion and string-view contracts are listed in the
[assumptions](assumptions.md). The original typed generic callbacks,
the standard iterator refinements, formatting and equivalence to the
distributed bodies remain open. [Coverage](coverage.md) ·
[Runtime correspondence](correspondence.md)

## Native comparisons

All four differential tests passed against the pinned release under Rust
1.94.1. They compared all 1,112,064 Unicode scalars in each direction,
1,661,732 byte inputs across four schedules, and five valid-string corpora
across four schedules and all 51 legal lead bounds. They also compared
pending-state counts after mixed calls, original offsets, remaining data,
last, size hints, clones, and the byte-slice extension methods.

## Evidence

The [manifest](.work/runs/run-7hrri51v/result.json),
[proof log](.work/runs/run-7hrri51v/proof.log),
[audit log](.work/runs/run-7hrri51v/audit.log),
and [native log](.work/runs/run-7hrri51v/native-tests.log) are retained locally.
The [evidence summary](evidence/summary.json) records their digests.

On the unchanged runtime bodies, translation failed at the
`IteratorSpec`, `DoubleEndedIteratorSpec`, and error `DeepModel` boundaries.
The associated constant `char::REPLACEMENT_CHARACTER` separately produced a
Creusot compiler panic in a one-function probe. The adapted code uses an
equivalent literal. These diagnostics concern the verifier and its models.
[Unchanged translation](evidence/diagnostics/unchanged-translation.log) ·
[Associated constant probe](evidence/diagnostics/char-replacement-ice.log)
