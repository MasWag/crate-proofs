# Indexed adaptation verification

The managed `core_adapted` run passed on 2026-11-29 UTC for `aarch64-apple-darwin` with default Cargo features. It checked exact reconstruction of the indexed workspace, reproduced the generated Lean model byte for byte, rebuilt the local Lake package, and audited all 27 named theorems. The before and after input fingerprints matched. [Run summary](evidence/summary.json) · [Local archive descriptor](evidence/archive.json)

| Adapted operation | Checked guarantee |
| --- | --- |
| `encode_bytes` | On the ordinary UTF-8 bytes of any Unicode scalar sequence, returns the exact canonical encoding for the selected variant. Twice the input length must be at most `Usize.max`, which covers the capacity arithmetic. |
| `decode_from_iter` | On any byte slice, returns a verdict and output vector when the initial vector length plus input length is at most `Usize.max`. It accepts exactly the canonical encodings for the selected variant and appends the matching ordinary UTF-8 bytes to the initial output. The partial vector on rejection is unspecified. |
| `valid_cesu8_bytes`, `valid_java_cesu8_bytes` | The standard scanner accepts exactly when no byte is in F0–F4. The Java scanner additionally rejects byte 00. On ordinary UTF-8 these conditions hold exactly when every scalar lies below U+10000 and, for Java, no scalar is U+0000. |
| Adapted encoder–fallback round trip | The encoder's output passes to the matching fallback decoder, which appends the original UTF-8 bytes. The encoder length bound and the decoder bound using the encoded length both apply. |

The audit covers 20 translated-body contracts or steps and seven mathematical theorems. The mathematical results include both directions of correspondence between the canonical byte grammar and scalar text, and equivalence between byte compatibility, scalar compatibility, and equality of the variant encoding with ordinary UTF-8. A separate managed check audited twelve comparisons between the release and adapted mathematical specifications. Both audits permit only `propext`, `Classical.choice` and `Quot.sound`. [Theorem inventory](theorems.json) · [Mathematical comparison](../../../verification/SpecEquivalence.lean)

The native test run passed separately under Rust 1.94.1 with 2 unit, 6 integration, and 5 documentation tests, including the exhaustive scalar oracle, string cases, and decoder findings. The runner recorded stable Cargo configuration identities and checked the complete derived input again after the proofs. The inherited `creusot-std` patch remained unused. The translation used unpatched Aeneas and Charon, and total success uses the backend's modeled allocation semantics.

The adapted encoder theorem covers valid UTF-8. The public `&str`, UTF-8 validation, unchecked String construction and `Cow` ownership paths remain outside the proof. Correspondence to released Rust is a reviewed source argument. Public unchanged release coverage is **0 of 6** conversion and compatibility functions. [Adaptation and correspondence](correspondence.md) · [Investigated boundaries](../../../verification/boundaries.md)

Local run directory `../../../.work/runs/core_adapted-bpq2zze9`. Its pipeline result SHA-256 is `f08bdc6153d402644f19069f60bb9352538750fb900d79a6fea29960857a7702`.
