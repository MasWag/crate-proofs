# clap_lex 1.1.2 encoded-byte results

The bytes profile passed on aarch64-apple-darwin on 2026-12-14. The managed
run reproduced the [generated Lean model](proofs/Generated/aarch64-apple-darwin/Bytes.lean)
byte for byte from the [patch-derived Rust input](adaptation.md). A clean
Lean build and transitive axiom audit passed for all nine [inventory
theorems](theorems.json), with only `propext`, `Classical.choice` and
`Quot.sound`. Verification input fingerprints matched before and after.

[Classification and decomposition](proofs/LexProof.lean) give total-success
contracts for empty, stdio, escape, short and long classification. The short
result exposes the suffix after the initial hyphen. Long decomposition
returns the whole name when no separator occurs. Otherwise the name and value
reconstruct the suffix around its first `=`, including empty names and values.
The byte contracts include non-UTF-8 inputs.

[Numeric recognition](proofs/NumberProof.lean) checks total success and
equivalence to the release grammar for the number recognizer and its
leading-hyphen wrapper. The grammar accepts the empty numeric payload,
or ASCII digits followed by an optional fraction and an optional exponent
with at least one digit. This accounts for the bare-dash behavior documented
in [CLAP-LEX-002](../../../verification/findings/CLAP-LEX-002.md).

The checked bodies are derived from the release. The [adaptation record](adaptation.md)
describes source correspondence, the unproved OS-string and UTF-8 boundaries,
and the role of standard library models. There are no public API recorder
mappings in this profile. General delimiter search and UTF-8 short-flag iteration
are outside these contracts.

## Native results

The unchanged release passed 17 doctests with one ignored. The differential
comparison passed on 271,461 inputs in each of the debug and optimized builds.
It compares release and adapted Rust behavior on a finite input set.

## Reproduction

The accepted run was `bytes-pvfsbwz5`. After [workspace setup](../../../README.md),
run `bash scripts/verify.sh --profile bytes` from the version root. For offline
verification, use the prepared Cargo cache containing the pinned dependencies.
The [summary](evidence/summary.json) and [archive descriptor](evidence/archive.json)
identify the local-only archive under `.work/evidence-archives`.
