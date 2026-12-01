# Runtime correspondence

The independent Creusot workspace is an adaptation of the scalar-producing
surface of the pinned registry release. The native reference uses
`utf8_iter = 1.1.0` and `utf_types = 1.0.0` from Cargo.lock. The runner checks
the maintained release inventory and the selected registry archives and package
sources before accepting evidence.

| Release source | Adapted body | Runtime change |
| --- | --- | --- |
| `handler.rs`, four decoder steps and fallbacks | `edge::{front,back,accept,prefix}` | Tries complete words of length 1 through 4, then legal proper prefixes of length 3 and 2 or one error byte. Replaces the fast path plus fallback and `utf_types` prepared classifiers with explicit byte-range checks. A step returns a scalar or an error tag and the retained slice. |
| `utf_types::utf8` scalar conversions | `scalar::{ascii,two,three,four}` | Uses subtraction and multiplication to extract and combine payload digits in place of the release's masks and shifts. Retains `char::from_u32_unchecked` under a proved Unicode-scalar precondition. |
| `basic.rs`, `report.rs`, `macros.rs` | `iter.rs` concrete byte iterators | Replaces the generic handler object in the two built-in cases with a fixed conversion from the step token. Valid U+FFFD stays a successful reporting result. Malformed input yields a reporting error or the literal U+FFFD in lossy mode. Byte count performs the same checked front steps and ignores the token value. |
| `indices.rs` byte indices | `iter.rs` two concrete indices adapters | Retains the original difference-based front offset update and end index based on the remaining length. The ghost snapshot tracks subsequence provenance; it adds no runtime byte state. |
| `str.rs`, `indices.rs` valid-string traversal and indices | `valid::{StrChars,StrCharIndices}` | Specializes to the release's default scalar handler. Uses a remaining `&str` with checked byte decoding and a character-boundary split. Minimum-lead scans whole scalar words rather than bytes and counts by traversing scalars rather than calling `str::chars().count()`. |
| `macros.rs`, `basic.rs` concrete constructors, clones and extension functions | `iter.rs` constructors, clones and `Utf8CharsEx` implementation | Initializes or copies the same remaining bytes and front offset on the selected concrete representations. |

Native byte `Iterator`, `DoubleEndedIterator`, and `FusedIterator`
implementations forward to the adapted inherent bodies. Those standard-trait
implementations are compiled for the differential tests. Their Creusot
`IteratorSpec` and `DoubleEndedIteratorSpec` refinements remain open.

The new boundary tests exercise built-in outputs from both ends, exact reporting
variants, original byte positions, remaining bytes or string, count, last,
and hints. They compare both the trait and inherent entry points where present.
The native str reference instantiates the original generic traversal with
`DefaultHandler`. This establishes agreement on the tested inputs and schedules.
Formal equivalence to the distributed Rust bodies, original application-level
typed constructors, formatter traits and generic handler behavior remain
separate work. The [Aeneas proof](../aeneas/profiles/default/results.md) is a
separate profile and supplies no assumptions to this one.

The `probes/unchanged.sh` translation probe adds only a verifier import and
build dependency to the original bodies. Its [diagnostic](evidence/diagnostics/unchanged-translation.log)
records missing iterator-spec and error deep-model instances. An earlier
adapted trial also exposed an internal compiler error while translating the
associated constant `char::REPLACEMENT_CHARACTER`. The adapted lossy mapping
uses the corresponding Rust character literal.
