# Correspondence and standard library assumptions

The [locked source](../source.lock.json) is restored without edits. The Creusot
fork uses the default release configuration with no optional features. It is a
separate workspace from the Aeneas profile. Its sequence specifications follow
the same byte rules. No mechanical translation or proof of equivalence between
the two specifications or between the release and fork is claimed.

## Source review

- In enc.rs the release selects runs with take_while and sends them to a
  closure. The string path in [encode.rs](src/encode.rs) first checks for
  unmodified bytes and then appends safe ASCII characters or three-character
  escapes in order. It defers creating the String until it is needed. This
  changes the allocation behavior in [URL-001](../verification/findings/URL-001.md).
  Owned text and borrowing are observed separately from allocation.
  Explicit case analysis on the Cow replaces into_owned. Encoding a slice
  for append preserves any existing string prefix.
- The [decoder](src/decode.rs) uses the indexed algorithm also used for
  Aeneas. The no-percent scan precedes an owned pass from the beginning.
  A malformed escape advances by one byte. If the release copies the first
  valid digit too, the next adapted iteration copies it unchanged since a
  hex digit is never a percent sign. A successful escape consumes three bytes
  and emits one. The vector grows at most as fast as the input cursor. This
  check does not reason about the original NeverRealloc implementation.
- The [streaming loop](src/writer.rs) uses a cursor and a callback interface
  in place of the closure. The observable state is an ordered history of
  attempted chunks, positions and results. The concrete [I/O adapters](src/lib.rs)
  use write_all and Formatter::write_str in native builds. The proofs do
  not establish the effects of arbitrary implementations of these interfaces.
- Native builds retain the Encoded derives. The proof excludes the derived
  trait implementations. Equality of views does not assert pointer identity.

## Trust boundary

The runner pins Creusot, the Why3 prelude and solver configurations. The
contracts use creusot-std's models of sequences, slices, character encodings,
mutable borrows and vectors. Heap availability and process resource limits
are outside these results. Preconditions for generic AsRef calls are retained.
The generic postconditions relate results to permitted AsRef views, so their
precision depends on the chosen implementation's contract.

The additional external specifications concern only standard library calls.

- str::as_bytes and the byte AsRef implementation for str expose the UTF-8 encoding of the character sequence.
- String::new has empty bytes. String::push on ASCII appends one byte.
  The restricted
  from_utf8_unchecked model requires every input byte to be ASCII and
  preserves its bytes. The caller must prove this condition.
- String::from_utf8 distinguishes UTF-8 validity by the existence of a
  character sequence with the input encoding. It preserves the bytes on
  success and retains them in FromUtf8Error on failure. The abstract
  error_bytes is an uninterpreted observer of a standard type. The external
  as_bytes contract supplies its relation to Rust. The observe_error witness
  checks use of the observer. It does not verify the validator or the error
  offsets inside the standard library.

Two concrete &str clients check the generic to_str and to_string contracts.
The byte conversion in the logical specification uses the pinned Why3
prelude's UInt8.of_int. Runtime code uses division and remainder by 16
in place of the release's shift and mask on unsigned bytes.
