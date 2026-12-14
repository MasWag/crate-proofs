# Percent encoding and decoding in urlencoding 2.1.3

The reference model in [Specs.Codec](proofs/Specs/Codec.lean) uses lists of
natural numbers in input order. A byte has value 0 through 255. The empty list,
NUL, non-ASCII bytes and invalid UTF-8 are all in scope. The specification does
not import generated definitions or use Rust iterators, buffers or offsets.

## Encoding

`Codec.encode` concatenates one codeword per byte. Only ASCII letters, digits,
`-`, `.`, `_` and `~` pass through unchanged. Every other byte produces a literal
`%` and two uppercase hexadecimal digits, high nibble first, with a leading zero
when needed. For example, the bytes 0, 32, 43 and 255 produce `%00%20%2B%FF`.

The target contract for `enc::encode_bytes` requires successful return, exactly
these bytes and a Boolean equal to `Codec.encodeBorrow`. This flag is true
precisely when every input byte passes through unchanged, including on empty
input. The output must fit the modeled vector length bound. The mathematical
length is at most three times the input length (`encode_length`), and every
output byte is ASCII (`encode_ascii`). When the flag is true, `encode_of_borrow`
shows that the original slice has the required content.

## Decoding

At each remaining suffix, `Codec.decode` consumes a leading `%xy` as one byte
only if both digits are hexadecimal. `Codec.unhex` accepts 0–9, A–F and a–f.
The byte value is 16 times the first digit value plus the second. Otherwise
the decoder copies one byte and retries on the remaining suffix. This rule
preserves a literal `+`, handles incomplete escapes, and never rescans emitted
bytes. In particular, `%2%26` gives `%2&`, `%%4a+` gives `%J+`, and `%2520`
gives `%20`.

The target contract for `dec::decode_owned` requires successful return with
exactly the specified bytes, even for malformed inputs. The separate scan
`dec::needs_decoding` should succeed and return the negation of
`Codec.decodeBorrow`. Borrowing requires absence of any `%`. Thus a lone `%`
requires owned output even though its value is unchanged. `decode_of_borrow`
establishes content equality on the borrowed path.

`decode_length` bounds the result by the input length. Each consumed group
contributes exactly one byte, so a buffer of input length suffices. Exact
content equality also rules out a dropped output byte in the modeled result.
The release decoder sometimes copies two bytes after a malformed escape.
`decode_bad_second` proves that when only the first digit is valid, copying
`%` and that digit and retrying at the second digit gives the same model result.

## Round trip and proof boundary

`Codec.decode_encode` proves that decoding the canonical encoding recovers
every finite byte list. The reverse equality fails in general. For instance,
decoding `%41` and encoding the result gives `A`.

These are mathematical laws. Implementation coverage additionally requires
proofs about the extracted Rust functions returning `Result.ok` with the stated
observables. The selected adaptation uses indexed byte loops and vector pushes.
Correspondence to the release's batched writes, split iterators and
`NeverRealloc` guards is a separate source review obligation. The byte model
does not establish allocator success, pointer identity, the actual `Cow`
constructors, UTF-8 conversions or error objects, formatting, or writer effects.
