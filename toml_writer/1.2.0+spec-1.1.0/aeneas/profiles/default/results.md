# Managed verification results

The 2026-12-13 offline run `default-o2vwyueo` passed for the default features on
`aarch64-apple-darwin`. The runner regenerated WriterCore.lean byte for byte,
rebuilt the proof modules from a clean package and checked all 49 named theorems.
The only permitted axioms were propext, Classical.choice and Quot.sound. The
before and after input inventories matched. The [summary](evidence/summary.json)
records the audit. The [archive](evidence/archive.json) was verified locally.

## Coverage

| Checked contracts | Count | What follows |
| --- | ---: | --- |
| Public string and key style methods | 12 | Seven value and five key choices preserve the input on success and use the specified acceptance conditions and default priorities on stored metrics. |
| Public integer methods | 9 | Construction, default, five radix selectors and format follow the specified choice rule. Nondecimal format requires a successful comparison against zero. |
| Byte processing and composition | 7 | Both metric scans, both default choices from computed metrics, escape classification, maximal chunk scanning and short escape bytes match the specification. |
| Integer helpers | 2 | Signed i32 selection and forwarding to the selected renderer are checked. |
| Token helpers | 14 | Each helper equals a write of its fixed token to the supplied sink, including errors and state. |
| Model lemmas | 5 | Fold relations, two fast paths and maximality of chunk scanning hold in the specification. |

See the [inventory](theorems.json) and [contracts](specification.md).
Astra designed the specification, Sol implemented the Rust adaptations and
Lean proofs, and the primary agent reviewed the scope and ran the managed audit.

## Release correspondence and outstanding work

The [patch](../../../verification/adaptation/extraction.patch) replaces iterator
scans with indexed loops and isolates branches and callbacks. The fast-path
lemmas justify the metrics on bare keys and subset values. The correspondence
of the complete patched Rust program with the release remains unproved.
Neither Aeneas nor Charon was modified.

The [translation probes](../../../verification/probes/boundaries.md) record
the blockers for the original functions. The constructor bridge from str to
bytes, UTF-8 slicing, the outer string loop, Unicode escapes, integer digits,
float and collection formatting, trait dispatch and concrete sinks remain
outside the proof. Validity of a complete document and parser round trips
also remain unproved.

## Native observations

Rust 1.94.1 passed all four release doctests. There were no unit tests.
The [comparison suite](../../../verification/native/README.md) matched all
four output streams for 11,256 inputs across release and adapted code with
debug and optimized builds. Python tomllib checked 63,554 successful readbacks.
These finite checks are separate from the 49 theorems.

[Duplicate decoded keys](../../../verification/findings/TW-001.md) can produce
invalid TOML. The [integer type restriction](../../../verification/findings/TW-002.md)
is an API scope question. The [quote literal failure](../../../verification/findings/TW-003.md)
was isolated to Aeneas with a standalone reproducer.
