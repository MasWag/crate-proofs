# Intended Creusot contracts for urlencoding 2.1.3

The [Aeneas byte specification](../aeneas/profiles/default/specification.md)
defines the content used below. Inputs are arbitrary finite byte sequences,
including empty and invalid UTF-8. String inputs denote their UTF-8 bytes.
Assume representable buffer sizes and successful allocation where needed.

## Values and ownership

Let E copy each ASCII letter, digit or member of `-._~` unchanged and replace
each other byte by `%` followed by two uppercase hex digits, high nibble first.
Call the copied bytes safe. E is ASCII. Each unchecked string conversion must
receive valid UTF-8, including conversions of individual chunks.

* `encode_binary` and `encode` return E of the input. They borrow the input
  exactly when every byte is safe and return owned text otherwise.
* `Encoded::new` and `Encoded::str` wrap the supplied value unchanged.
  For each operation let x be the bytes returned by that call to `AsRef`.
  `to_str` has the `encode_binary(x)` contract. Inherent `to_string` returns
  owned E(x). `append_to` preserves the destination prefix and appends E(x).

Let D scan left to right. Consume a complete `%xy` with two case-insensitive
hex digits as one byte of value 16x + y using their digit values. Otherwise
copy one byte and advance one. Preserve literal plus signs and never rescan
output. For example, `%2%26` yields `%2&`.

* `decode_binary` returns D, borrowing the input exactly when it contains
  no percent byte. Even a lone percent requires owned output. D fits in the
  input length. No capacity guard in the release may drop a decoded byte.
* `decode` returns `Ok` exactly when D is valid UTF-8, with the same content
  and borrowing rule. Otherwise propagate the `String::from_utf8` error
  for D, retaining all decoded bytes, including those after the invalid part.

## Callback order and state

Partition x into maximal nonempty safe runs and individual unsafe bytes.
Encode each part as one chunk. Thus `ab +c` gives `["ab", "%20", "%2B", "c"]`.
For `encode_into`, skip exactly when skipping is enabled and x is entirely
safe. Skipping returns `Ok(true)` without calls. Otherwise visit these chunks
in order, returning `Ok(false)` on full success, even for empty x.

For a returning callback, relate each invocation's incoming state, exact
chunk, result and outgoing state by its own contract. Start at the supplied
state and thread every outgoing state into the next call. Success requires
all scheduled calls to succeed. On the first `Err(e)`, return that same error
immediately. The trace includes the failed call and ends in its outgoing
state, which may reflect partial effects. Zero calls preserve initial state.

`append_string` uses infallible string append and returns the skip flag.
`Encoded::write` and `Display::fmt` disable skipping, invoke respectively
`write_all` on chunk bytes and `write_str` on chunk text, and map success to
`Ok(())`. The trace counts these calls. Lower-level writes and retries are
internal to the sink. Only faithful appending sinks yield the original
prefix followed by E(x) on success.

## Evidence boundary

These are targets. A proof over byte views, an ownership tag or an abstract
callback covers only its stated observations. Concrete Cow construction,
UTF-8 validation and error objects, generic dispatch, formatter and IO
integration each require a checked connection or explicit external model.
Callback panics, divergence, allocation failures and pointer identity are
outside scope. Track agreement with the Lean definitions, correspondence
to release bodies, native comparisons and closed Creusot goals separately.
