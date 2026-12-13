# Correspondence and assumptions

The [release](../source.lock.json) is the reference implementation. The
proof workspace contains a separately maintained Rust adaptation. The
[front-end probe](../verification/creusot-probe.md) explains why the original
crate was split. This table gives the mapping used in the review.

| Release code | Creusot code and boundary |
| --- | --- |
| `Parser::{parse,parse_bytes,finish}`, `ObjectIdentifier::new` | [parser.rs](src/parser.rs) passes the byte slice, offset, decimal accumulator and encoder explicitly. Indexing replaces suffix matching. The last submission includes the final encoder call. The recursive `dotted` relation specifies the first observable failure or the result, including every byte of the successful encoding. |
| `ObjectIdentifier::new_unwrap` | Requires that no error satisfies the parsing relation. The verified branch proves the panic path unreachable on that domain. No statement about panic messages or compile-time evaluation. |
| `ObjectIdentifier::from_arcs` | `from_arc_slice` traverses a finite slice recursively. This omits the arbitrary iterator implementation, its side effects and its termination behavior. |
| `Encoder`, `ObjectIdentifier::push_arc` | [encoder.rs](src/encoder.rs) uses division by powers of 128, remainder and addition in place of shifts, masks and bitwise OR. The contracts describe the written interval and the untouched bytes. Append requires a positive capacity and an in-bounds stored length. |
| `Arcs::try_next`, `ObjectIdentifierRef::from_bytes` | [decoder.rs](src/decoder.rs) checks the shared root byte once. A single cursor and widened u64 multiply-add with explicit u32 bounds implement the tail scan. `ValidatedBytes` retains a slice and avoids the unsized pointer cast. |
| `ObjectIdentifierRef::{len,arc}` | Direct consumers of the checked tail step replace `Iterator::count` and `nth`. Both require a validated input. Counting also requires length below usize::MAX. |
| Owned byte constructors and conversion from a borrowed identifier | The validator and a scalar copy loop replace the cast, trait dispatch and slice copy. The contract covers the entire zero-padded storage and the length field. Both the copy and the encoder make the low byte explicit with remainder by 256 before conversion to u8. |
| `ObjectIdentifier::as_bytes` | A slice split returns the prefix when the stored length is in bounds. |
| `FromStr`, both `TryFrom<&[u8]>` paths and byte-slice `AsRef` | The trait bodies forward to the respective checked constructors and views. The borrowed adapters use the sized slice wrapper. The owned adapter has an invariant requiring that the stored length fit the array. It does not require the prefix to be well formed. |
| `ObjectIdentifier::parent` | Requires a well-formed occupied prefix. The method counts decoded arcs and re-encodes the root and all but the last tail using a second scan. The bound on canonical encoded width links the decoder and encoder. This omits the iterator combinators and the borrowed pointer cast. |

## Trust boundary

The external contract in parser.rs assumes that Rust's `str::as_bytes`
returns the UTF-8 encoding of the input without side effects. Its right-hand
side is the Creusot standard model's `Seq<char>::to_bytes`. This assumption
connects string values to bytes. It does not parse decimal fields or validate
OIDs. The byte parser has its own checked body and contract.

As usual the proofs rely on the compiler, Creusot translation, standard models,
Why3 transformations and the configured SMT solvers. No proof of Rust's standard
library, raw pointer validity, finite stack space or translation correctness
is implied. In particular logical termination does not bound stack use for
long decimal inputs. Creusot checks the Pearlite relations. Their correspondence
to the [mathematical description](specification.md) is by review. Agreement
with the published implementation is tested on finite inputs. An all-input
equivalence proof remains open.
