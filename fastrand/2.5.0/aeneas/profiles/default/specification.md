# fastrand 2.5.0 functional specification

The initial proof target is the deterministic core of `Rng` on
`aarch64-apple-darwin` (64-bit pointers, little endian). The core is available
without features. The default Rust feature `std` includes `alloc`. The sections
below also describe the obligations for consumers and feature-dependent code.
Only audited theorem mappings establish coverage. A helper theorem alone
leaves its public callers open.

## State and stream

Every 64-bit pattern is a valid seed, including zero. For a valid input require
that the generated function returns `Result.ok` with exactly the specified value,
updated generator and other observable mutations. Shared borrows preserve state.
A panic contract requires separate evidence of failure on the stated domain.
All formulas use mathematical integers, Euclidean remainder and bitwise XOR on
nonnegative integers. Let B = 2^64. For initial seed s define

    S(i) = (s + i * 0x2d358dccaa6c78a5) mod B
    P(i) = S(i) * (S(i) XOR 0x8bb84b93962eacc9)
    W(i) = (P(i) mod B) XOR floor(P(i) / B)     for i >= 1

Both factors are below B, so P(i) fits in 128 bits. In `CoreSpec.lean`,
`advance s` is S(1) and `word s` is W(1). A sequence of calls resumes at the
last poststate, including draws discarded by consumers.

| Operation | Result | Final seed |
| --- | --- | --- |
| `with_seed(x)` | generator with seed x | x in new generator |
| `seed(x)` | unit | x |
| `get_seed()` | s | s |
| `Clone::clone` | independent generator with seed s | s |
| `fork()` | independent generator with seed W(1) | S(1) |
| private `gen_u32` | W(1) mod 2^32 | S(1) |
| private `gen_u64` | W(1) | S(1) |
| private `gen_u128` | B * W(1) + W(2) | S(2) |
| `bool()` | true exactly when W(1) is even | S(1) |

Derived `PartialEq` and `Eq` compare seeds. Derived `Debug` formatting and
inherited trait defaults are outside the core.

## Bounded sampling and integer APIs

For w in {32, 64, 128}, write M = 2^w. For any w-bit a and b,
`mul_high_u{w}` must return floor(a*b/M), including the full 256-bit
mathematical product at w = 128. For `gen_mod_u{w}(n)` with 0 < n < M,
form consecutive w-bit draws r from the table above. Choose the first draw
with (r*n mod M) >= (M mod n). Return floor(r*n/M), in [0,n), and advance
through that draw. The private n = 0 case consumes one draw and returns zero.
A total proof must establish existence of an accepted draw. A conditional
proof given a finite accepting trace leaves termination open.

For `u8`, `u16`, `u32`, `u64`, `u128`, `usize` and their signed counterparts
`i8`, `i16`, `i32`, `i64`, `i128`, `isize`, take the ordered list of all
representable values satisfying the two bounds. Unbounded ends impose no
constraint. Included ends admit equality and excluded ends forbid it.
Assume stable, terminating, nonpanicking bound access. An empty list must
panic before drawing, including exclusion past a type extremum.

For type width d let w = max(32,d). For a full list, take one w-bit draw,
keep its low d bits and interpret them in the destination type (two's
complement for signed types). Otherwise select the zero-based index from
the bounded sampler of width w with n equal to the mathematical list length.
Even a singleton consumes a draw. Signed lengths can exceed the signed maximum.

## Further consumer obligations

* `char` indexes the sorted Unicode scalar values satisfying the bounds,
  excluding U+D800 through U+DFFF. Use width 32 and the list length.
  Empty ranges panic before drawing. U+D7FF and U+E000 are adjacent.
* `digit(base)` indexes the first base characters of
  `0123456789abcdefghijklmnopqrstuvwxyz` at width 32. Bases outside 1 through
  36 panic before drawing. `uppercase`, `lowercase`, `alphabetic` and
  `alphanumeric` use pointer-width indices into ascending ASCII capitals,
  small letters, capitals followed by small letters, and that combined list
  followed by 0 through 9, respectively.
* `f32_inclusive` and `f64_inclusive` take one word and round
  floor(W(1)/2) / 2^63 to binary32 or binary64 with nearest-even rounding.
  The result lies in [0,1]. `f32` and `f64` consume through the first result
  below 1. An existence argument can use the odd state increment, which
  visits zero in at most B steps and then gives a zero word.
* `fill` overwrites exactly the requested L bytes with the first L bytes of
  the concatenated native-endian W(i) encodings and ends at S(ceil(L/8)).
  Empty buffers consume nothing. Unused bytes of a partial block are lost.
* `choice` returns None without drawing on an empty iterator. Otherwise
  it returns Some of the element at a pointer-width bounded index below
  the length. Require an accurate remaining length and lawful `nth`.
* `shuffle` permutes the original slice by swapping each position i from
  1 through L-1 in increasing order with a pointer-width draw in [0,i].
  Lengths zero and one leave both slice and generator unchanged.
* With `alloc`, `choose_multiple` takes the first min(amount,L) elements
  of a finite input through its first None. For each subsequent zero-based
  position j, draw a pointer-width index k below j+1. Replace slot k with
  element j if k < amount. Even amount zero processes all L draws of bounded
  indices. Output has min(amount,L) distinct source positions, allowing equal
  values. Require representable counts, successful allocation for the requested
  capacity and any resizing, and representable 3*L when L < amount for the
  release's shrink check. Assume terminating, nonpanicking iteration and drops.

## Global API and trust boundary

With `std`, each free function corresponding to a sampler, slice or iterator
operation above, plus `seed` and `get_seed`, has the same contract on the
current thread's state for accessible, nonreentrant thread-local storage.
`Rng::new` and `Default::default` fork that state, falling back to seed
0x4d595df4d0f33173 on thread-local access failure. The initial native seed
depends on time and thread identity. During a call the cell temporarily
holds zero. Reentrant effects and restoration on unwinding need separate
models. Thread-local storage, entropy, WebAssembly including `js`, other
pointer widths and target-specific builds are excluded from the core.

The proof boundary includes release selection, rustc, Charon, unmodified
Aeneas translation, its Lean library and Lean's kernel. Scalar models must
interpret unsigned words as bounded naturals, wrapping addition and narrowing
as reduction modulo the destination width, widening as value preservation,
and shifts and XOR as operations on the corresponding bits. Checked products
must fit. Mutable-borrow results must carry the updated state. Iterator,
allocation, Unicode, float and thread-local obligations above require their
own bridges before claiming consumer coverage. No statistical independence,
uniformity, entropy strength or cryptographic security follows from these
deterministic contracts.

## Regression cases

The `fork` documentation promises different sequences. At
s = 0xd2ca72335593875b, S(1) = 0 and W(1) = 0. Compare both seeds after
forking and the next full-width draws under identical calls. This tests a
counterexample to that promise while preserving the release transition.

Probe `choose_multiple` on an empty byte iterator with amount = usize::MAX.
The requested byte capacity exceeds isize::MAX even though the documented
output length is zero. Check for a capacity panic separately from ordinary
short inputs. For `char`, excluding both U+D7FF and U+E000 as endpoints
must panic, while including both permits exactly those two values.
