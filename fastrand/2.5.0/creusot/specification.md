# Creusot consumer contracts for fastrand 2.5.0

Astra specifies the deterministic behavior below for the default release on
little-endian aarch64-apple-darwin. The [release specification](../aeneas/profiles/default/specification.md)
defines the seed transition and word stream. These are targets for the
[blocked consumers](../verification/coverage.md). A checked computation over
supplied inputs covers only its own postconditions. Release correspondence,
generic dispatch, panic behavior and composition with the generator each
require separate evidence. Native comparisons check individual executions.

## Trace and state

Use mathematical integers and zero-based sequence positions. Start at word
cursor c = 0 with seed s. After c words the seed must be
S(c) = (s + c × 0x2d358dccaa6c78a5) mod 2^64. The next word is W(c+1)
as defined in the release specification. A raw draw of width 32 takes the
low 32 bits of one word, width 64 takes one word and width 128 concatenates
two words with the first in the high half. Advance c by one, one or two,
respectively.

For a bounded request (w,n), 0 < n < M = 2^w, take consecutive raw draws
r of width w through the first with (r × n) mod M ≥ M mod n. The supplied
index must then equal floor(r × n / M). Count every rejected draw against
c. Each consumer starts its next request at the resulting cursor. A single
index thus records one completed request and may represent many words.
Even n = 1 consumes one raw draw.

A local consumer contract quantifies over arbitrary supplied traces with
enough entries and each index in [0,n) for its request. Compute the exact
output below using only the required prefix. If the interface exposes a
cursor, it advances by exactly that prefix length in its own units. Invalid
or exhausted traces are outside this domain. To infer a release result and
seed S(c), one must also prove the request widths, bounds, order, retries
and realization of the trace by the actual calls. No application axiom joins
Creusot and Lean. The [Lean results](../aeneas/profiles/default/results.md)
give the private sampler's separate termination domains. The trace contract
alone implies neither existence of an accepting draw nor total termination.

## Ranges and discrete outputs

Assume stable, terminating, nonpanicking access to both ends of
`RangeBounds<T>`, including repeated accesses for diagnostics. In the
ordered domain [a,b], replace an unbounded start or end by a or b, keep
included endpoints, add one to an excluded start and subtract one from
an excluded end. Use mathematical arithmetic even at the extrema. Call the
results l and h. If l > h the release must panic before any draw. A returned
error flag or empty option can establish classification only. Valid-only
preconditions leave the failure case open. Bound observations alone do
not check arbitrary trait implementations, formatting, drops or unwinding.

* For `u8`, `u16`, `u32`, `u64`, `u128`, `usize`, `i8`, `i16`, `i32`,
  `i64`, `i128` and `isize` use the type extrema and width d, with 64 for
  pointers. Let w = max(32,d). When l = a and h = b, return the low d bits
  of a raw w-bit draw, interpreted in two's complement for signed types.
  Otherwise request (w,h−l+1) and return l plus its index. Lengths can
  exceed the signed maximum. Machine wrapping and casts must preserve this
  mathematical result.
* `bool` uses the full u8 path and returns true exactly for an even draw.
* For `char`, rank a valid scalar x by its code point below U+D800 and by
  its code point minus 0x800 above U+DFFF. Normalize the bounds on ranks
  [0,0x10F7FF]. Request (32,h−l+1), even for the whole domain. For rank
  t = l + index, return code point t below 0xD800 and t + 0x800 otherwise.
  Excluding both U+D7FF and U+E000 gives an empty interval. Including both
  gives two adjacent choices. Numeric code point proofs still require a
  bridge to Rust char conversions.
* `digit(base)` panics before drawing unless 1 ≤ base ≤ 36. Request
  (32,base) and index `0123456789abcdefghijklmnopqrstuvwxyz`.
* `uppercase`, `lowercase`, `alphabetic` and `alphanumeric` request (64,n)
  with n respectively 26, 26, 52 and 62. Index ascending ASCII capitals,
  ascending small letters, capitals followed by small letters, or that
  combined list followed by decimal digits in ascending order.

## Floating point

For `f32_inclusive` and `f64_inclusive` use precision p = 24 and 53
respectively. Consume one word W. Put q = floor(W/2). Return q / 2^63
rounded to the nearest representable value, ties to even, with positive
zero for q = 0. For q > 0 choose e with 2^e ≤ q < 2^(e+1). Put
D = 2^max(0,e+1−p), a = floor(q/D), b = q mod D. Increment a exactly when
2b > D or when 2b = D and a is odd. The result is the updated a × D / 2^63.
Scaling by this power of two stays in the normal range for nonzero outputs.

The result equals 1 exactly when q ≥ 2^63 − 2^(62−p), including the
midpoint. `f32` and `f64` consume through the first word strictly below
that threshold after halving and return its rounded result in [0,1).
A threshold or retry proof alone leaves conversion, scaling and exact
rounding open. A finite prefix with a successful word suffices for the
trace contract. The odd increment reaches state zero within 2^64 steps,
where the word is zero, giving a separate route to a termination proof.

## Slices and iterators

Let L be the slice length or the number of items in the input sequence X.
For iterators require faithful `IntoIterator` conversion and finite iteration
through the first None, with terminating, nonpanicking calls and drops.
All counts and intermediate sums must fit usize. Model positions separately
from values so duplicate items remain distinguishable.

* `fill` consumes ceil(L/8) words. Byte j of the destination becomes
  floor(words[floor(j/8)] / 2^(8 × (j mod 8))) mod 256. Discard unused
  bytes in the last word. An empty destination consumes nothing.
* `choice` requires an accurate `ExactSizeIterator::len` and lawful `nth`.
  For L = 0 return None without drawing or calling nth. Otherwise request
  (64,L) once and return Some(X[index]) via nth(index).
* `shuffle<T>` starts with the identity list of source positions. For i
  from 1 through L−1 request (64,i+1) and swap entries i and index in
  that order of iterations. The final slice at each position must contain
  the original item at the resulting source position. L ≤ 1 is unchanged.
* `choose_multiple` with alloc and amount A starts with positions
  0 through min(A,L)−1. For each j from A through L−1 request (64,j+1).
  Replace entry k with j if the supplied index k < A, preserving all other
  entries. If k ≥ A preserve every entry. Return the corresponding items
  in slot order, from min(A,L) distinct source positions. A = 0 still
  consumes L requests. L < A consumes none and requires representable
  3 × L for the shrink test. Assume successful capacity reservation before
  iteration and successful subsequent allocation operations. The
  [capacity panic](../verification/findings/FASTRAND-002.md) on an empty
  byte iterator with A = usize::MAX lies outside this success domain.

The slice adaptations supply exact-length traces of words for fill and
indices for the others. The respective lengths are ceil(L/8), 1 if L > 0
else 0, max(0,L−1) and max(0,L−A). Slice choice observes a reference to
the selected element. The reservoir adaptation uses a slice of Copy items.
Equivalently, trace a final shuffle position back through the swaps in
reverse order. For reservoir slot t use the greatest j ≥ A with
indices[j−A] = t, or t if no such j exists.

A single swap or replacement contract needs induction over the complete
trace for the final sequence claim. A concrete element type, preallocated
storage or a slice representation leaves the corresponding generic, Vec
or iterator behavior open.

## Remaining boundaries

For accessible, nonreentrant thread-local storage, free functions must
act on the thread's generator with the same results and mutations.
`Rng::new` and `Default::default` fork it, using 0x4d595df4d0f33173 as
the returned seed on access failure. Initialization, thread-local access,
temporary replacement and restoration, reentrancy and unwind paths need
separate models. Derived Debug, other platforms and feature combinations
are outside these consumer contracts. No distributional, independence,
distinct-stream or cryptographic property follows from them.
