# untrusted 0.9.0 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Byte sequence and cursor

Input::from represents exactly its slice X, including an empty slice. as_slice_less_safe returns X, len returns its length N and is_empty tests N = 0. Reader::new starts at position i = 0. A valid reader has 0 ≤ i ≤ N. Every operation preserves the byte sequence.

- at_end tests i = N. peek(b) tests i < N and X[i] = b. Both leave i unchanged.
- read_byte returns Ok(X[i]) and advances by one if i < N. At the end it returns Err(EndOfInput) and leaves i unchanged.
- For any usize k, read_bytes(k) succeeds exactly when k ≤ N−i, returning Ok of the half-open slice X[i,i+k) and advancing by k. Otherwise it returns Err(EndOfInput) with the original position, even when i+k exceeds usize. A zero-length read succeeds at the end.
- skip has the same transition and returns unit on success. read_bytes_to_end consumes the entire suffix X[i,N), and skip_to_end discards it.

## Composition

For a terminating reader callback preserving the cursor invariant, read_all starts at zero, propagates a callback error, and returns a successful callback value only at final position N. A successful short read produces the supplied incomplete-read error. A single-byte proof leaves bulk reads and callback composition as separate goals.
