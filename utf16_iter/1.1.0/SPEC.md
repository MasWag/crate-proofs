# utf16_iter 1.1.0 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Remaining code units

Describe the original u16 sequence as P ++ X ++ Q. P was consumed from the front, Q from the back, and X remains. A new iterator starts with empty P and Q. For handler-based constructors the supplied handler is retained and handler returns it. as_slice yields X in order, including any malformed units. For the indexed variants offset returns the number of code units in P. A raw observation of offset therefore returns the stored front offset, irrespective of the remaining length.

For n = length(X), size_hint returns (ceil(n/2), Some(n)), including (0, Some(0)) for an empty slice. A backward step leaves the front offset unchanged. For example consuming a singleton from the back leaves offset zero even though X is empty. The documented original-length interpretation at exhaustion requires separate scrutiny for mixed directions.

## Decoding target

Partition X into adjacent high-low pairs and singleton units. A high unit h is in 0xD800 through 0xDBFF and a low unit l in 0xDC00 through 0xDFFF. The pair denotes 0x10000 + 1024·(h−0xD800) + (l−0xDC00). A nonsurrogate singleton denotes itself. Each isolated surrogate produces one error, represented by U+FFFD for the default iterator and Err(Utf16CharsError) for the reporting iterator. The custom handler receives the corresponding pair, BMP or error event.

With terminating handlers next and next_back consume the first and last such group respectively, returning None without change on empty X. Indexed results use the group's original starting code unit index. Proving projections alone leaves group selection, error recovery and consistency of mixed traversal open.
