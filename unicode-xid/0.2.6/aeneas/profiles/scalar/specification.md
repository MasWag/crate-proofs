# Unicode 16.0 classifiers after scalar normalization

## Contract and input

For every Lean `Char`, `UnicodeRelease.startChar` and
`UnicodeRelease.continueChar` require the corresponding generated classifier on
the character's scalar value to return `.ok` of the Unicode 16.0.0 property at
that value. The stronger `classifyStart` and `classifyContinue` statements use
the existing [contracts](../adapted/proofs/Spec/Contracts.lean) over every
`u32`. The reference is generated from the SHA-256-pinned Unicode data file.
Neither property is inferred from the crate tables. The
[proofs](proofs/ReleaseProof.lean) also require pointwise equality with the
prior add-only numeric transcription. The specification and reference data
are unchanged.

The Rust input is the locked release under `.work/source`, with default
features on `aarch64-apple-darwin`. The public methods are selected directly
by their Charon implementation names. No table is rewritten, chunked,
redeclared or changed to a Rust constant. The adapted profile is a Lean
dependency for the independent specification, sortedness and ASCII lemmas,
and the two agreement theorems. Its Rust transcription is not the source
of the scalar classifier extraction.

## Translation boundary

Unmodified Aeneas rejects character comparisons and non-ASCII character
literals. The [extractor](extract.py) runs the pinned Charon with the Aeneas
preset and keeps its original LLBC. Before running the pinned Aeneas on
a **separate copy**, it replaces the scalar type `Char` by unsigned `U32`
and each character literal by its Unicode scalar number. This is an
intermediate representation adaptation. It is not direct translation of
unnormalized LLBC.

A structural check compares the entire original and serialized transformed
trees. The only permitted mismatches are these type and literal replacements.
The check also pins counts for literal and type nodes and the four operations,
requires the two original immutable statics, checks source paths, rejects
preexisting `U32` declarations and requires all eleven local bodies. The
host's primitive layout data is unchanged. Both generated Lean files must
match the maintained and staged models byte for byte. The standard-library
template is pinned by hash and excluded from the Lean build.

`encode_val` and `preserve_comparisons` establish the numeric embedding,
equality, and all three order comparisons used by these methods for any
Lean characters. The generated Rust implementation names consequently
refer to `u32` in the scalar model. The structural checker, Rust-to-Charon
translation, interpretation of the character values, and Aeneas translation
remain trusted. Lean does not prove a general LLBC transformation theorem,
binary equivalence or memory layout equivalence.

## Standard library and composition

The sole external declaration is `slice::binary_search_by`. The
[authored model](proofs/Generated/aarch64-apple-darwin/Scalar/FunsExternal.lean)
models only the discriminant observed immediately by `Result::is_ok`.
An index is represented by the dummy value zero. This abstraction is
unsuitable for callers that inspect an index. Its contract assumes that
search with a total, state-preserving comparator in nondecreasing comparison
order terminates and succeeds exactly when some element compares equal.
No claim is made about probe order, insertion position, duplicate selection
or the implementation of the standard library.

The model fails if the comparator's domain condition is false. The
`compare_eq` theorem proves the actual extracted closure returns its input
state and the range comparison. The `domain` theorem uses disjoint, ordered
ranges to prove nondecreasing order with `Less < Equal < Greater`.
`match_iff` and `lookup` connect successful search to interval membership.
Kernel reduction checks the complete 684- and 800-entry tables against
the independent Unicode ranges. The two derived property functions then
satisfy membership. The public methods use the ASCII lemmas on their fast
paths and the derived properties elsewhere.
`agreeStart` and `agreeContinue` prove extensional agreement of the
scalar model with the previous transcription on every `u32`. That
agreement depends on the same translation and library boundaries.

## Reproduction

Use the standard version wrappers from the version directory. The Lake
cache must contain the locked dependencies. A prepared adapted build's
`.lake/packages` directory can supply it.

```sh
export PATH=/opt/homebrew/opt/rustup/bin:$PATH RUSTUP_AUTO_INSTALL=0
bash scripts/setup.sh --profile scalar --offline
bash scripts/verify.sh --profile scalar --offline
```

The managed runner requires the pinned tool store, crate archive and
`.work/unicode-reference/DerivedCoreProperties.txt`. It audits all named
roots and checks stable inputs. The native harness independently compiles
the untouched library and compares both return values on every Rust
character against the UCD bitmap in debug and optimized modes.
Scope is limited to the selected methods, target and features. No
release report mappings are registered. See [results](results.md).
