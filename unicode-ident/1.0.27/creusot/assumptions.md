# Verification assumptions

The verified program uses Creusot 0.14.0, the matching released registry
model packages, and the Why3 and prover binaries pinned in
[toolchain.lock.json](toolchain.lock.json). The host is
`aarch64-apple-darwin`; `usize` arithmetic is modeled with 64 bits.
The compiler and its model supply scalar validity, checked integer
arithmetic, bitvector operations and array indexing. Creusot's `char`
prelude restricts the integer view to Unicode scalar values.

The [local standard-library contracts](src/std_model.rs) add the following
models for Rust operations. The pinned std source shows their definitions.

| Operation | Assumed semantics and termination | Pinned source |
| --- | --- | --- |
| `char::is_ascii(&self)` | Terminates and returns whether the scalar value is below 128. | `core/src/char/methods.rs`, `is_ascii` |
| `u32::from(char)` | Terminates and returns the exact scalar value as `u32`. | `core/src/char/convert.rs`, `From<char> for u32` |
| `u8::wrapping_shr` | Terminates and returns the unsigned value divided by two to the shift power under the verified premise that the shift is below 8. | `core/src/num/uint_macros.rs`, `wrapping_shr` |

The latter source masks the shift by `BITS - 1`; the model premises
make that mask an identity. These contracts are about the Rust standard
library. The crate does not assert a trusted classifier or table
contents. The proof checks the executable reads against the actual
declared byte constants. The generated certificate obligations are
included in the same target inventory as the public bodies.

The Unicode range literals depend on the provenance and faithful parsing
of the checksummed official `DerivedCoreProperties.txt`. The proof uses
the independently generated property predicates and checks the table
certificate against them. It does not verify the Unicode Consortium's
data or Rust's standard library implementation.
