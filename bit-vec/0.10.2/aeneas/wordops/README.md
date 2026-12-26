# Whole-vector bit operations on the release loops

From the bit-vec 0.10.2 directory prepare the managed default profile, then run
`bash aeneas/wordops/verify.sh`. This local supplement uses default features on
`aarch64-apple-darwin`. Its extraction checks every restored file against
the source lock and verifies the [generated hashes](generated.sha256).

## Public contracts

Given a [valid vector over a lawful block type](../profiles/default/proofs/Specs.lean),
each method succeeds and preserves validity and logical length. The
[theorems](Words.lean) describe the resulting sequence.

| Method | Theorem | Logical bits afterwards |
| --- | --- | --- |
| `clear` | `clear_spec` | All false, with the same length |
| `set_all` | `set_all_spec` | All true |
| `fill(bit)` | `fill_spec` | Every bit equals the requested value |
| `negate` | `negate_spec` | The complement of each input bit |

This includes empty vectors and partially occupied final blocks. Validity
requires an exact block count and zero padding. The generic unsigned block
operations remain trusted through `LawfulBlock`.

## Iteration and writeback

The [external model](FunsExternal.lean) models `IntoIterator for &mut Vec`
using Aeneas's existing mutable dereference and mutable slice iterator.
The pinned [standard library](library.sha256) calls `self.iter_mut()`.
Correspondence to Rust's library implementation and the Aeneas borrowing
translation remains trusted.

[Loops.lean](Loops.lean) proves that the pending writebacks transform
the visited prefix once the remaining suffix has been mapped. Each
successful step advances the cursor by one, and exhaustion writes back
the complete transformed vector. [Bodies.lean](Bodies.lean) checks this
relation separately for the four generated Rust loop bodies.
[Logic.lean](Logic.lean) reuses the mathematical mapping lemmas from
the adapted profile's `Proofs/Fill.lean`, imported here against default
profile definitions. No rewritten Rust body is used. The release
`fix_last_block` proof handles the final padding where needed.

## Evidence

On 2026-12-26 replay `wordops.YilCe9nb` matched all generated hashes and
before and after input fingerprints. The [audit](Audit.lean) checked four
generated functions, four public theorem roots and the writeback lemma.
They use only `propext`, `Classical.choice` and `Quot.sound`. Aeneas warns
about missing range step methods for overflowing arithmetic, which are
unused on these paths. No generated external template is imported.

Separate native checks passed 61 default-feature tests and 64 all-feature
tests with `cargo +1.91.1 test --locked --offline --lib` and the same
command with `--all-features`. Only default features are proved.
