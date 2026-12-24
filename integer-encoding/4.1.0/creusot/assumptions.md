# Decoder model and assumptions

The specification is the [independent permissive slice contract](../aeneas/aeneas/profiles/default/specification.md#permissive-slice-decoder).
The formalization in [spec.rs](src/spec.rs) uses the following equivalent bit representation.

- A valid prefix length is between one and ten and fits the slice. Every earlier byte has its high bit set, so two different lengths cannot both be valid. The last byte is below 128, or below 2 in position ten. This permits zero padding and excludes unsigned overflow. Bytes after the terminator are unconstrained.
- Bit `7*i+t` of the unsigned value is bit `t` of byte `i` for every result bit in the prefix and is zero above it. Here `0 ≤ t < 7`. These disjoint seven-bit groups have weights `128^i`. The tenth group contributes only bit 63. Rejection means no valid length exists.
- An even code gives its unsigned upper 63 bits as a signed integer. An odd code gives the two's-complement bit complement of that half, equal to minus the half minus one. Narrower and pointer results preserve value and consumed length exactly when the value fits their integer range. A conversion failure or invalid prefix returns None.

The correspondence between these definitions and the arithmetic formulas is mathematical reasoning in this document. The Rust proofs use the bit definitions directly. The independent native oracle uses arithmetic instead.

## Trusted boundary

Creusot's Rust translation, integer and bitwise models, the locked creusot-std library, Why3 transformations and the SMT solvers are trusted. Standard models include slice iteration and indexing, conversion from u8 to u64, Option control flow, Result::ok and machine casts. The eight additional external contracts in `spec.rs` cover only standard integer TryFrom conversions. The reviewed Rust source is `core/src/convert/num.rs` from nightly-2026-08-03, fingerprinted by the runner. The unsigned conversions to u8, u16 and u32 check the upper bound. The signed conversions to i8, i16 and i32 check both bounds. On this 64-bit target usize and isize accept the full respective range. The contracts expose the exact successful value or out-of-range failure without specifying error details. They do not model any application code.

The verification workspace contains the pinned 2018-edition release VarInt module plus annotations and proof-only definitions. Other modules, features and I/O are outside the profile. The unrelated methods annotated no_translate are not called by the decoder. No claim is made for arbitrary external VarInt implementations. The trait declares no decoder postcondition. The ten checked bodies have concrete contracts.
