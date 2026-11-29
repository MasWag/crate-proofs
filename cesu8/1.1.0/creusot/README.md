# cesu8 1.1.0 — Creusot results

Creusot 0.14.0 checks the functional contracts of all six public conversion and compatibility functions in the adapted verification copy. The proof covers owned conversion, malformed-input rejection and both encode–decode round trips.

## Established guarantees

| Functions | Checked behavior |
| --- | --- |
| `is_valid_cesu8` | For every Rust string, true exactly when all scalars are at most U+FFFF. |
| `is_valid_java_cesu8` | The same condition, additionally excluding U+0000. |
| `to_cesu8`, `to_java_cesu8` | For every Rust string, exact canonical bytes in order; borrowed exactly for compatible text, owned otherwise. |
| `from_cesu8`, `from_java_cesu8` | For arbitrary bytes, first accept whole-input ordinary UTF-8 with an exact borrowed result. Otherwise accept exactly canonical input for the selected variant with the corresponding owned text, and reject when no canonical witness exists. |

The decoder contract preserves the whole-input UTF-8 fast path. Java decoding accepts raw NUL alone and rejects raw NUL followed by C0 80. See the [CESU8-001 finding](../verification/findings/CESU8-001.md).

Both checked consumers call the actual public encoder and decoder. They prove recovery of the original scalar sequence and the decoded Cow variant. Checked token and whole-input inverse lemmas connect the parser to the independent canonical encoding specification. The owned decoder establishes a UTF-8 encoding witness before unchecked string construction.

The original runtime bodies of `enc_surrogate`, `dec_surrogate` and `dec_surrogates` are checked using proof annotations and bitwise lemmas. `dec_surrogate` has an all-octet exact payload contract; the others have appropriate surrogate-domain premises established at checked callers. The concrete `Variant` equality body and its generated refinement are closed.

## Accepted evidence

The fresh Creusot 0.14.0 run closed 130 roots across 65 selected targets.
The total covers 114 body, helper and refinement roots, three scalar
compatibility roots and 13 consumer roots. The eight roots for six excluded
diagnostic or marker-trait targets are outside this result.
See the [run manifest](evidence/run-mjetw79p/manifest.json), SHA-256
`d950898e1c2974b47bc74a030265409bee51d21023723fcb32e652c02ea8eb96`.

The runner disabled proof-cache reuse, compiled a fresh workspace, reconstructed
the roots independently through Why3, and checked the JSON proof trees and
XML sessions. Input and tool fingerprints matched before and after verification.
Astra independently reviewed the fresh evidence.

The separate native run passed all ten tests on the same adapted source.
It compares the copy with the release and checks individual Unicode scalar
encodings against an independent oracle. The tested inputs include every
Unicode scalar in both variants, all byte strings through length two,
mixed strings and deterministic longer inputs. See the
[native log](evidence/native-creusot014.log).

The earlier Creusot 0.15.0-dev proof remains historical. See its
[run manifest](evidence/run-momljkjl/manifest.json) and
[independent review](evidence/independent-review-expanded.md).

## Source and model boundaries

The width table uses a constant, compatibility tests use indexed scans, and the decoder extracts the original token operations into checked helpers while retaining iterator reads, bitwise continuation tests and vector writes. The [exact release diff](evidence/release-to-creusot014.diff) shows these source adaptations and the proof annotations. Its public UTF-8-first dispatch and unchecked construction remain.

The encoder still needs an adaptation because the release's `str::Chars::next` lacks the required iterator model. The verified byte loop reconstructs supplementary scalars from UTF-8 bytes. A checked arithmetic lemma relates its capacity expression to the release expression for lengths through `isize::MAX`. The development-toolchain history is available in the [proof investigation](proof-investigation.md) and [decoder investigation](decoder-investigation.md).

The [assumptions ledger](assumptions.md) records standard-library and Unicode representation dependencies, including the existing character-constructor and UTF-8 injectivity models. Guarantees concern scalar/byte contents and Cow tags. They do not establish pointer identity, allocation behavior, unconditional termination, or whole-crate memory safety. Formal equivalence between the verification copy and the complete release remains separate and unproved. Formatting and error-text behavior have concrete model limitations recorded in the investigation; other excluded diagnostic traits are outside the six conversion/compatibility contracts.

The generated sessions and verbose solver logs are retained in the local evidence workspace. See the [publication procedure](publication/README.md) for recording the audited Git snapshot.

## Reproduce locally

From this directory, activate the [pinned Creusot 0.14.0 environment](publication/creusot014-environment.md)
and run the audit.

```sh
bash scripts/verify.sh
```
