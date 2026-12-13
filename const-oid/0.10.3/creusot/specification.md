# Release behavior of the OID core

These are reference specifications for the no-optional-features core of
`const-oid` 0.10.3. The version's [release pin](../source.lock.json) identifies
the source. These definitions describe observable values and errors. The
Creusot evidence must separately identify which relations it checks, for which
functions, with what preconditions, and how those functions correspond to the
release.

## Base-128 and root encoding

For a u32 value x, let w be the least positive integer with x < 128ʷ. Its
canonical encoding has w bytes. At zero-based position i, let
d = floor(x / 128^(w−1−i)) mod 128. The byte is d + 128 if i+1 < w,
and d otherwise. In particular zero occupies one zero byte.

For root arcs f, s the implementation accepts 0 ≤ f ≤ 2 and 0 ≤ s ≤ 39.
The output byte is 40f+s. The byte decoder accepts exactly 0 through 119,
returning the quotient and remainder by 40. A larger byte b gives
`ArcInvalid { arc: floor(b/40) }`. These root bounds describe the release's
restricted grammar, including the bound on s when f = 2.

On a stream of u32 arcs, reject an invalid first or second arc at its own
position, carrying that arc in `ArcInvalid`. A valid first arc alone and the
empty stream finish with `Empty`. The default encoder has 39 bytes available.
Once both root arcs have been consumed, append each tail's canonical encoding
in order. The first append which exceeds capacity returns `Length`. For an
owned append starting from stored length p, success writes exactly slots
[p,p+w), leaves all other slots unchanged, and stores (p+w) mod 256. For a
private encoder with zero capacity the release's second-root write indexes
slot zero and can panic. The public default root-construction paths use positive
capacity.

## Dotted decimal parsing

The accepted text consists of at least two nonempty ASCII decimal fields,
separated by single dots. Leading zeros are permitted. Field values must fit
u32, satisfy the root bounds and have a combined encoded size at most 39.
The result's occupied bytes are the packed root followed by the canonical
encodings of the remaining field values.

Errors follow the prefix already consumed. Empty input gives `Empty`. A
nondigit at the first byte gives `DigitExpected { actual }`, including a
leading dot. While reading a field, the first decimal update exceeding
4294967295 gives `ArcTooBig`. An unexpected byte other than a dot gives
`DigitExpected` carrying that input byte (the first offending UTF-8 octet for
a non-ASCII character). At a dot with no pending field the error is
`RepeatedDot`. At a final dot with a pending field the error is `TrailingDot`
before checking that field's root value or encoded capacity. At other
separators, or at end of input with a pending field, submit the field to the
encoder and propagate its first error. Finish the encoder after the final
field. Thus `3.` yields `TrailingDot`, `3.x` yields `ArcInvalid { arc: 3 }`,
and `1` yields `Empty`.

## Decoding and whole-input validation

A complete tail consists of zero or more continuation bytes (≥128) followed
by a terminator (<128). Its mathematical value is the big-endian base-128
number whose digits are the bytes modulo 128. The decoder accepts it exactly
when the value fits u32. Arbitrarily many leading zero continuation digits
are allowed. This differs from the shortest representation emitted by the
encoder.

At the beginning of a tail, exhaustion returns no further arc. After any
continuation byte, exhaustion gives `Base128`, provided overflow has not
already occurred. The first prefix value greater than 4294967295 gives
`ArcTooBig` immediately, even if that prefix ends with a continuation and
there are no remaining bytes. A successful tail advances past the first
terminator. Exhaustion and errors leave the cursor unchanged.

Whole-input borrowed validation accepts exactly a supported root byte followed
by a concatenation of complete, in-range tails. The empty slice gives
`Empty`. The first failing root or tail determines the error. The release
returns a reference over the original bytes, retaining nonminimal groups.
This mathematical acceptance relation does not establish the safety of its
transparent unsized pointer cast.

Owned construction first performs borrowed validation and propagates its
error even when the input exceeds the destination capacity. For accepted
input of length n, return `Length` if n exceeds capacity. Otherwise backing
storage contains the exact input followed by zeros. The stored length is
n mod 256, so the occupied prefix may be shorter than the validated input.
A capacity check alone cannot justify claiming all input bytes are observable.

## Arc lookup, count, and parent

For a validated occupied byte sequence, let A be its ordered arc list. Its
first two elements are the quotient and remainder of the root byte by 40.
Each following element is the folded value at the successive tail terminator.
The arc count is 2 plus the number of tail terminators. Index k gives
`Some(A[k])` for 0 ≤ k < |A|, and `None` otherwise. The machine-size
count contract assumes the input byte length is less than `usize::MAX`.

On an owned object whose occupied bytes pass validation, `parent` drops the
last arc and re-encodes the remaining arcs in order. With only the root pair
there is one arc left, which cannot form an OID, so the result is `None`.
Otherwise the parent has the same root and canonical encodings of every
retained tail, with the cursor narrowed to the stored length as above. For
example, `2A 80 00 01` has parent `2A 00`. This differs from taking the
prefix `2A 80 00` of the input bytes. An owned length wrap may produce an
empty or malformed occupied prefix. Those states fall outside this parent
specification.
