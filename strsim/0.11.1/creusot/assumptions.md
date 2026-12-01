# Assumptions of the Creusot profile

The compiled bodies are Rust adaptations. Their input strings use Creusot's scalar-sequence view of valid Rust `str`. Elements remain in order and retain their exact scalar values. The proof relies on the Rust-to-Coma translation, the selected Creusot and Why3 models, and the solvers recorded in the evidence.

## Three external Rust standard-library contracts

The workspace adds three specifications in [scalars.rs](src/scalars.rs). They apply to calls on valid Rust inputs. Creusot assumes these specifications and their declared ghost-checkable effects when verifying callers.

| Operation | Assumed guarantee used in this workspace |
| --- | --- |
| `str::as_bytes` | Returns the byte view of the string. The scalar count is at most the byte count, and the two views are empty together. For a nonempty string the initial bytes satisfy the UTF-8 equations and width bounds for the first scalar in the string view. |
| `str::split_at_checked` | On a nonempty string, splitting at the first scalar's UTF-8 width succeeds. The first substring consists solely of that scalar and the second contains the remaining scalar sequence. Other offsets carry no added postcondition. |
| `core::char::from_u32` | When the argument equals the code point of a Rust `char`, conversion succeeds and returns that character. The proof uses this direction only. |

The first contract supplies the correspondence between bytes and scalar values at the head of each suffix. The checked `split_scalar` body must select the correct width, index within bounds, calculate that code point without overflowing, and unwrap both successful standard-library results. The checked `scalars` body connects successive tails to the full ordered input. This boundary assumes the listed properties of the standard library. Verification of Rust's UTF-8 implementation and malformed raw byte input is outside the profile.

## Collections, target arithmetic and effects

The pinned target is 64-bit Darwin. Standard models supply operations on slices, vectors, comparisons, `Option`, and `mem::swap`. The vector contracts abstract allocation failure and capacity-overflow panics, including those possible in Rust when requesting or growing an oversized vector. They supply modeled vector operations under their stated contracts. The proofs establish arithmetic, index and unwrap checks in the selected bodies under that model. They give no guarantee of host allocation success or absence of real Rust capacity-overflow panics across the modeled length domain. Each API's own length precondition and return observation appear in [correspondence.md](correspondence.md).

The scalar kernels compare concrete Rust characters. They do not invoke a caller-supplied iterator, comparator, hash function or clone implementation. The [version specification](../specification.md) gives the stability and success conditions that would be needed to lift these results to generic callers. The profile uses no application-level trusted declarations to supply those conditions or an edit distance or score.

A total-success claim requires a checked termination annotation on the actual runtime path and a complete proof of its return and panic obligations under its premises. Recursive ghost-model termination is a distinct obligation. The floating-score specification requires binary64 conversion, rounding and observation. The accepted standard assumptions above supply none of these missing score results.
