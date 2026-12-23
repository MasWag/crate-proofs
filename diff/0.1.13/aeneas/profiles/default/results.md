# diff 0.1.13 on aarch64-apple-darwin

The [specification](specification.md) defines an alignment by ordered
single and paired moves. Its score counts matching pairs. The proof uses
arbitrary fixed Boolean comparison results. With equality this score is
the common subsequence length.

## Checked implementation properties

- [Table](proofs/Proofs/DP.lean) — Vec2::new preserves the dimensions and
  fills the vector with the supplied value if cloning preserves it and
  the element count fits in usize. When the product exceeds usize,
  the extracted checked multiplication fails with integerOverflow.
  For a correctly shaped table and in-bounds coordinates, get reads
  the specified entry and set replaces exactly that entry.
- [Table updates](proofs/Proofs/DP.lean) — Each extracted fill_cell updates
  the destination using its actual neighbors. A row-major sequence of
  successful calls starting with the zero constructor realizes an optimal
  score at every position in the rectangle.
- [Traceback](proofs/Proofs/Trace.lean) — The step moves west before north
  when both preserve the score, otherwise diagonally in the interior.
  It stops precisely at the origin and strictly reduces the cursor sum
  on every other call. The last-byte helper selects the exact trailing
  LF marker, including the case where both inputs end in LF.
- [Composition](proofs/Proofs/Compose.lean) — For middle lengths m and n,
  the dimensions m+1 and n+1 and their product must fit in usize. At least
  one middle length must fit in u32. Under these bounds there is a chain
  of successful extracted constructor, cell and traceback calls whose
  forward fragments project to the two index ranges in order. Each paired
  position matches and the number of pairs is maximal. Given matching
  disjoint ends, restoring their scores preserves global optimality.
  The [common-run scan](proofs/Proofs/Prefix.lean) returns the number of
  initial true entries for any supplied comparison slice.

## Relationship to the release

The [release probe](../../../scripts/probe.sh) observed non-endable
borrow abstractions in slice and lines. The chars and do_diff probes
reported an unreachable translation path and a Result name collision.
Iterator, reference ordering and string operations also remained opaque.
These diagnostics were collected separately from the accepted run.

The [Vec2 check](../../../scripts/check-adaptation.py) compares the Rust
definition after removing visibility changes and separately extracts the
three methods from the locked release. Their generated definitions and
structure match the maintained versions after normalizing module qualification
and whitespace and dropping source comments.

The [adaptation](../../../verification/adaptation/src) supplies comparisons
and neighbor scores as inputs, uses max on copied u32 values, factors the
loop bodies into helpers, and replaces the final byte pattern match with
equivalent LF tests. Lean defines the order of repeated calls and the
forward order of fragments. No proof connects the release iterator pipeline,
actual comparisons, table traversal, mapper, vector reversal and assembly
to this orchestration. String splitting, character iteration and final
empty-slice construction remain outside the proof. No end-to-end contract
is claimed for slice, lines or chars. The public API mapping is empty.

## Separate native evidence

Rust 1.94.1 passed the 20 release integration tests. At each of optimization
levels 0 and 3, [comparison tests](../../../verification/native/comparison.rs)
checked 16,129 ordered binary slice pairs, including input element identity
by address comparison and a brute-force subsequence score, and 24,336 text
pairs each for chars and lines, including CR, LF and Unicode. Output agreed
with a test driver using the adapted helpers. The string comparisons share
the standard splitting primitives. These finite tests provide no general
equivalence proof.

[DIFF-001](../../../verification/findings/DIFF-001.md) reproduces an
oversized table with zero-sized input elements. The checked overflow
theorem concerns the constructor. The optimized release's subsequent
bounds panic was observed natively.

## Acceptance

On 2026-12-14 the default run `default-hjar3bim` passed with Lean 4.35.0
and the [pinned tools](toolchain.lock.json), including unmodified Aeneas
`be86ab0f1989d04944292b345b24c435be3ad10a` and Charon
`08d7c9d50144bd84848212c24701253585e90d1f`. Astra supplied the independent
model and its laws. Sol implemented the extracted helpers and implementation
proofs. The primary agent checked correspondence, native behavior, the
contracts and the integrated evidence.

All three maintained extractions matched regeneration. All 36
[inventory entries](theorems.json) passed the theorem and transitive axiom
audit, permitting only propext, Classical.choice and Quot.sound. Inputs
matched before and after verification. The trust boundary includes Charon,
Aeneas, its Rust and standard library models and the Lean kernel. Heap
availability and layout limits beyond the modeled length are excluded.

The [summary](evidence/summary.json) references the [local-only archive](evidence/archive.json)
with SHA-256 `136124099f1d3b0626e05d63b938f2c3a9079f1494a8c2d01902a1e1ba73dbc8`.
The native and source comparison records are `payload/native-0.log` and
`payload/checks-0.log`. The audited result is `payload/audit/result.json`.
