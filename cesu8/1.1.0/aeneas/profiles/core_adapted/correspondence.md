# Indexed byte-slice adaptation

The profile checks the restored `cesu8` 1.1.0 archive against `source.lock.json`. It reconstructs a separate Cargo workspace from the release and [source.patch](source.patch), then compares the complete derived input inventory before extraction and after checking.

| Input | SHA-256 |
| --- | --- |
| Released `src/lib.rs` | `402f647c80ccaa86f43a5571cc081aa66777d2a538ce9d9dc52a7e588ef137c9` |
| Adapted `src/lib.rs` | `81d238b6335d6a88f69eac14e257a064a57d7ac4a40a909af95d85929f18deb4` |
| `source.patch` | `5c1d131c57358c4d42576ee781370ea479d06ad2f6d8e1f96f0c9c4d6c8b890c` |

The derived manifest points to the derived `src/lib.rs`. Its workspace uses the version's Cargo lock and native regression tests. Aeneas and Charon have empty patch lists.

The managed profile separately checks twelve mathematical comparisons between the two profile specifications. They compare byte widths, UTF-16 unit and surrogate formulas, the scalar and text encodings for both variants, compatibility, and whole-input fallback observations. These are specification equalities. The claims about the relation between Rust implementations remain a source review. [Checked mathematical comparison](../../../verification/SpecEquivalence.lean)

The release decoder passes `bytes.iter()` at its initial position. The patched decoder maintains an index into that same slice, reading one additional byte at each former `next()` site on the path, with an end check before reading. The release caller uses the vector upon successful decoding. Under the modeled combined length bound, the checked adapted fallback terminates for arbitrary byte slices. It accepts exactly the canonical encodings of the selected variant and appends the matching ordinary UTF-8 bytes to the initial vector. A grammar equivalence theorem expresses acceptance and rejection in terms of Unicode scalar text. The original iterator's post-state and rejected partial vector remain outside those observations.

The patched encoder passes `text.as_bytes()` from the wrapper. It consumes the same width for short sequences and copies them in byte order. In the width-four branch, it reconstructs the UTF-8 scalar with the three lead bits and six bits from each continuation octet, then uses the release surrogate construction and `enc_surrogate`. This correspondence argument requires valid UTF-8 input and loop positions at scalar boundaries. The checked complete-loop encoder contract covers canonical UTF-8 of every Unicode scalar list under the modeled length bound, including Java expansion of NUL and six-byte supplementary output. The patched scans traverse all byte indexes, with a separate Java NUL scan before the common width scan. Their checked contracts describe the tested byte predicates for all byte slices and connect the returned Booleans to scalar compatibility on valid UTF-8.

The arguments for shared behavior are source review supplemented by native tests against independent oracles on both subjects. Formal correspondence between the release and adapted Rust implementation remains open. Replacing bulk `Vec::extend` by repeated `push` may alter allocation behavior and spare capacity. The Aeneas vector model observes contents and length and uses abstract allocation with representability bounds. The public `&str`, UTF-8-validation, unchecked String-construction and `Cow` ownership paths remain outside the adapted proofs. Native tests check selected observations of those paths separately.

