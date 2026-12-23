# Creusot follow-up for diff 0.1.13

The [Aeneas profile](../aeneas/profiles/default/results.md) establishes
the alignment theorem by composing extracted helpers in Lean. The main
gap was translation of the release's Rust orchestration. [DIFF-001](../verification/findings/DIFF-001.md)
separately prevents a general claim of successful return on arbitrarily
large inputs.

## Front-end diagnostics

In [isolated probes](scripts/probe.sh) Creusot 0.14.0 rejected the original
Result equality derive without DeepModel. After omitting that derive,
the compiler needed IteratorSpec for std::str::Lines and, on removing
the line wrapper, for std::str::Chars. In the slice-only probe it required
DeepModel for generic equality and flagged impossible preconditions on
take_while, count and reverse. No conclusions about release correctness
are drawn from these failed builds.

## Contract scope

Let a and b count input elements for slice and Unicode scalar values
for both string APIs. The fork requires a + b ≤ isize::MAX and
(a + 1)(b + 1) ≤ usize::MAX. In addition, allocation layouts and memory
must be available. The size requirement applies before trimming and is
stronger than the release's actual table-size requirement. Generic equality
must reflect equality of deep models.

- [slice](src/api.rs) identifies maximal equal runs at both ends without
  overlap. Each Both in those runs uses the corresponding input elements.
  The middle is the reverse of the specified backward walk, with Right
  before Left on score ties. The [reversal](src/reverse.rs) preserves
  the initial prefix and the suffix append preserves the entire earlier
  output.
- [Table construction](src/dp.rs) computes the full row-major array for
  the middle rectangle. The top and left borders are zero. Each interior
  score is the northwest score plus one for equal inputs or the maximum
  of north and west otherwise. Every score is bounded by both coordinates.
- [chars and lines](src/text.rs) preserve the sequence of fragment variants
  and copy the corresponding payloads from the slice diff. Lines appends
  the exact extra empty fragment selected by the two terminal LF flags.
  The ordinary token diff precedes this append.

These are partial correctness contracts on the adapted Rust bodies. The
Creusot specification fixes the result through the table recurrence and
traceback order. The separate Lean proof proves optimality and ordered
projections in its own model. No formal bridge equates the two models.
The [assumption ledger](correspondence.md) describes the two trusted
standard-library token collections, additional string contracts and
changes in storage, comparison bounds and control flow. Neither release
equivalence, pointer identity nor termination of every call is claimed.

## Evidence

The fresh [integrated run](evidence/summary.json) on 2026-12-14
(`run-auciyqi8`, aarch64-apple-darwin, Creusot 0.14.0) closed all
91 [root obligations](targets.json) in 23 Coma modules, including the
three public bodies, helper proofs, derived code and call-site goals.
Both the uncached proof trees and Why3 sessions passed validation.
Input fingerprints were unchanged. The two trusted token collections
are assumptions even though calls to them occur in the inventory.
Astra supplied the specification, Sol implemented the proof bodies,
and the primary agent reviewed the contracts and ran the integrated checks.

Separately, Rust 1.94.1 [native comparisons](native/comparison.rs)
passed in debug and optimized builds. Each build compared the release
and fork on 16,129 ordered slice pairs and 26,569 ordered text pairs per
string API. Slice checks also enumerated subsequences to test the optimal
score. Text checks reconstructed both inputs from characters and compared
joined line projections with CRLF-normalized inputs. No additional finding
was observed.
