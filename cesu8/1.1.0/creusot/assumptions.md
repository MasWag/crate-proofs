# Creusot model boundaries

The proof uses standard-library models for Rust strings, characters, slices,
iterators, vectors and Cow. The maintained crate algorithms are checked against
those models. The [specification](specification.md) defines the selected
functional behavior and the current run records its proof obligations.

| Boundary | Assumed observation | Scope |
| --- | --- | --- |
| Local `str::as_bytes` specification in `decoder_specs.rs` | The byte slice equals the concatenated UTF-8 encodings of the string's scalar view. | The proof compares contents and Cow variants. It leaves pointer addresses and provenance outside the model. |
| Local `core::str::from_utf8` specification in `decoder_specs.rs` | Success preserves all input bytes in the returned string. Error excludes every scalar sequence whose ordinary UTF-8 encoding equals the input. | The contract decides validity of the whole input and leaves the validator implementation and error position outside the model. |
| Installed `String::from_utf8_unchecked` | Given a scalar sequence whose ordinary UTF-8 encoding equals the input vector, the resulting string has those bytes. | The owned fallback proves the existence premise before invoking this operation. |
| Local `standard_utf8_layout` in `encode_model.rs` | An opaque modeled Rust `char` encoding has the conventional shortest UTF-8 byte values and length for that scalar. | The assumption is per scalar and covers ordinary UTF-8 only. Each CESU-8 token equation and sequence relation is checked separately. |
| Installed scalar constructor and string injectivity | The Why3 character constructor recovers its input integer on the valid scalar domain. The installed sequence encoding model equates scalar sequences with identical UTF-8 bytes. | The checked scalar constructor bridge verifies the required valid-domain fact. The standard-library injectivity fact is an imported model boundary. |
| Installed slice, iterator, vector, and Cow models | Contents, mutability and extensional equality follow the selected Creusot standard-library contracts. | The proof observes successful value transitions and leaves physical aliasing, capacity, allocation counts and allocator failure outside the model. |

The per-scalar byte equations cover 0 through 127, 128 through 2047, 2048
through 65535 excluding surrogates, and 65536 through 1114111. The installed
character model supplies the scalar bounds and surrogate exclusion. The
proof composes these equations through finite sequences to justify the
compatibility tests, encoding cursor and output tokens, and decoded UTF-8
validity. It also checks the exact correspondence of the fallback step
relation with canonical CESU-8 and Java CESU-8 encoding.

The two public decoder contracts preserve the release's first whole-input
ordinary UTF-8 decision, including its acceptance of raw NUL where applicable
and ordinary supplementary scalars. Canonical fallback inputs that need
transformation return their decoded scalar sequence through the owned branch.
The unchecked conversion proof uses the selected standard-library contracts
and does not establish independent Rust compiler, pointer or allocator
correctness.

`decoder_specs::scalar_char` is a proof-only binding to the installed
`creusot.prelude.Char.of_int` symbol, not an assumed CESU-8 decoding operation.
Its value lemma is checked on the legal Unicode scalar domain. The owned
decoder and round-trip proofs invoke the installed
`creusot_std::std::string::injective_to_bytes` fact to transfer byte equality
to scalar-sequence equality. Both are explicit dependencies on the pinned
standard model; no application parser or encoder is marked trusted.

The encoder and decoder contracts give functional behavior and checked
obligations under the modeled operations. Separate unconditional termination,
allocation success, and formal equivalence between the verification workspace
and the released crate remain outside the claim. The exact release diff and
native correspondence tests document source adaptations and observed behavior
on tested inputs.
