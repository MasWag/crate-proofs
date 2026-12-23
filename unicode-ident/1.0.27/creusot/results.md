# Creusot verification results for unicode-ident 1.0.27

The fresh profile run `run-mlfvyk5s` passed on 2026-11-30 JST on
`aarch64-apple-darwin`. The runner rebuilt the neutral workspace with
unmodified Creusot 0.14.0, proved all 856 generated targets
and audited 1,280 closed root goals with Why3find's proof cache
disabled. The source and tool fingerprints matched before and after.

## Checked contracts

For every Rust `char` on the selected 64-bit target, both **adapted**
public predicates terminate and return the corresponding Unicode 18.0.0
membership result, with no caller precondition. The proofs cover the
ASCII mask, trie selection and fallback, integer arithmetic, checked
table reads, leaf offsets and shifted result bit. A Creusot-only
certificate proves equality with the independently generated Unicode
predicates from the concrete table bytes. There is no Lean-to-Creusot
assumption in these proofs. See the [specification](specification.md)
and [standard-library assumptions](assumptions.md).

## Unchanged release and access probes

The unchanged release bodies still cannot be proved by the pinned
Creusot. The termination check reports four unclassified standard-library
calls, and the partial-correctness probe rejects immutable statics.
After switching the three declarations to constants and providing the
missing standard-library contracts, Creusot rejects the original
character-to-integer cast. A standalone `ch as u128` function reproduces
the cast error. The [release-probe archive](probe-evidence/release-probes.archive.json)
retains these four diagnostics with the probe sources.

The [source correspondence record](correspondence.md) identifies the
runtime changes. The proof does not establish all-input semantic
equivalence to the entire unchanged release. A separate
[read-expression probe](probe-evidence/original-reads.archive.json) checked
the original trie `get(...).unwrap_or(...)` expressions and verified
that the unchecked leaf expression reads the correct byte when its
offset is less than 8,064, using constant storage with the original
bytes. Those three partial-correctness contracts and their constant
obligations closed 14 roots. They do not establish termination or a
full original-classifier proof.

## Native observations and retained evidence

Separate native checks with Rust 1.94.1 observed no mismatches against
the independent Unicode data for either predicate, on all 1,112,064
Rust scalar values in both the release and adapted code. The existing
[MSP430 finding](../verification/findings/UNICODE-IDENT-001.md) remains
a 16-bit code-generation observation outside this proof's target scope.

The [summary](evidence/summary.json) identifies the original manifest,
input fingerprints and locally verified [archive](evidence/archive.json).
The archive contains the actual staged sources, all generated Coma and
saved proof sessions, and separate native logs. It is stored under
`.work/evidence-archives` and is available only locally.
