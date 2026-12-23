# Creusot results for fastrand 2.5.0

Creusot 0.14.0 closed **310 of 310 root goals in 110 modules** for the
adapted consumers on aarch64-apple-darwin. These are results about what
operations do with supplied random words and indices. The [Aeneas
proofs](../aeneas/profiles/default/results.md) cover how the generator
produces words and, under the stated conditions, bounded indices. There
is no mechanically checked link between the two sets of proofs.

## Why the release APIs remained open

Most exclusions in the [Aeneas inventory](../verification/coverage.md)
were translation failures. The mathematical issue left in gen_mod_u128
is different. For arbitrary positive bounds outside the proved classes,
existence of an accepting word in each relevant state orbit remains open.
The Creusot results below take an accepted index as input for such draws.

[FASTRAND-001](../verification/findings/FASTRAND-001.md) contradicts
the claim that fork always produces a different stream. The exact fork
transition and counterexample were already proved in Lean.
[FASTRAND-002](../verification/findings/FASTRAND-002.md) records a real
capacity panic outside the reservoir success domain. Neither explains
the translation failures. The release probes also isolated
[a compiler panic](verification/findings/FASTRAND-003.md) in Creusot.

## What was checked

| Adaptation | Modules | Roots | Checked behavior |
| --- | ---: | ---: | --- |
| [Ranges](src/ranges.rs) | 82 | 170 | Bound normalization and decoding for all 12 integer types, bool parity, base validation, digit and ASCII mapping, Unicode scalar ranks and decoding |
| [Generic consumers](src/consumer.rs) | 14 | 106 | Reading modeled range endpoints and combining the selection steps for the 12 integer types and char, including empty bounds and invalid indices |
| [Sequences](src/sequence.rs) | 7 | 19 | Every byte of fill, choice from a slice, exact shuffle permutation, reservoir length and the distinct source positions selected in slot order |
| [Float arithmetic](src/floats.rs) | 7 | 15 | Exact nearest-even numerator over 2^63 for both precisions, the cutoffs for rounding to one, and the first accepted value and number consumed for an accepting finite input |

These counts include helpers and caller obligations. The formal claims
are the contracts in the linked code. See the [specification](specification.md)
and [correspondence notes](correspondence.md) for how they relate to the
public methods. In particular the adapters require valid input traces,
RangeBoundsSpec for generic bound readers, two standard character conversion
contracts, and successful allocations. An empty range returns None in the
adapters. The release can panic and can invoke the accessors again to
format diagnostics.

The original floating-point casts and scaling, arbitrary iterators and
their side effects, the complete seed transitions through consumers, TLS,
system seeding, Default, Debug, unwinding, allocation failure and statistical
properties remain outside this proof. No general equivalence of the
adaptations to the release is claimed.

## Evidence

On 2026-12-14 run `run-vea29wqx` regenerated the Coma modules in a fresh
workspace with the [locked tools](toolchain.lock.json). It compared the
[expected roots](targets.json) with Why3's enumeration, used Why3Find with
the prover cache disabled, and checked the proof trees and saved Why3
sessions. The input and tool fingerprints matched before and after.
The [summary](evidence/summary.json) identifies the original records. The
[local archive](evidence/archive.json) under `.work/archives` includes
`payload/result.json`, `payload/proof.log`, `payload/verif/` and
`payload/native-tests.log`. See [reproduction](README.md).

Native debug and optimized comparisons with the authenticated release
passed separately on Rust 1.94.1. They covered signed and unsigned extrema,
empty ranges, Unicode surrogate boundaries, all four floating-point methods
over 4,100 seeds plus synthetic rounding and retry cases, partial byte blocks,
permutations and reservoir sizes including zero. They compared the release
state with a separately seeded generator supplying the trace where applicable.
These finite comparisons support the correspondence argument only.

Astra specified the consumer behavior. Sol implemented the Rust adaptations,
contracts and differential tests. The primary reviewed the contracts, ran
the release probes and combined verification, and checked the saved evidence.
