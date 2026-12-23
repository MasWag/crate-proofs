# Specification: bit-vec 0.10.2, `adapted` profile

Specification-design artefact. The contracts below are written against the **release**
behaviour and documentation of bit-vec 0.10.2 (`.work/source`, default features,
`aarch64-apple-darwin`, debug build). They are not written against the adapted
rewrites. The adapted profile holds add-only Rust rewrites (`<name>_adapted`) of release
bodies whose standard-library calls have no Aeneas model. The rewrites' correspondence to
release is argued and differentially tested, never assumed formally.

The Lean statements are written later against the generated adapted function names. This
document fixes their intended shape in pseudo-Lean. They reuse, verbatim, the definitions
of `../default/proofs/Specs.lean`: `popcount`, `LawfulBlock`, `blockVal`, `bitAt`,
`model`, `blocksFor` and `Valid`.

Conventions:
- Every contract is quantified over `∀ {B} (inst : BitBlock B) (L : LawfulBlock inst)`.
- `m = model L v` and `n = v.nbits`.
- A `&mut self` method returns the updated `self` (Aeneas style); `v'` denotes it.
- "panic" means `= fail Error.panic`. Where only "some failure" is certain, the shape is
  `∃ e, … = fail e`.
- Each mutator's post-condition includes `Valid L v'`.

## 1. Constructors

**`from_bytes_general(bytes: &[u8])`.** The docs say: "Each byte becomes eight bits, with
the most significant bits of each byte coming first. Each bit becomes `true` if equal to
1 or `false` if equal to 0."

Define `byteBits (b : Nat) : List Bool := [b.testBit 7, b.testBit 6, …, b.testBit 0]`.

- If `8 · bytes.length ≤ usize::MAX`: `∃ v', f bytes = ok v' ∧ Valid L v' ∧ model L v' =
  bytes.val.flatMap (byteBits ∘ val)`. This includes `bytes = []`, which gives the empty
  vector.
- If `8 · bytes.length > usize::MAX`: panic ("capacity overflow").

`with_capacity` inside the body is capacity-only and not observed.

## 2. Whole-vector mutators

**`truncate(len)`.** The docs say "Shortens a `BitVec`, dropping excess elements. If `len`
is greater than the vector's current length, this has no effect." Under `Valid v`, it
returns `ok v'` with `Valid v'` and `model v' = m.take len`. It never panics.

**`remove_all()`.** The docs say "Removes all bits in this vector." For any `v`, with no
premise, it returns `ok v'` with `Valid v'` and `model v' = []`.

**`clear()`** (deprecated; the note says to use `.fill(false)`). The docs say "Clears all
bits in this vector."

- Implemented behaviour, which the contract states: under `Valid v`, `ok v'` with
  `Valid v'` and `model v' = replicate n false`. **The length is kept.**
- The doc text is ambiguous, but the deprecation note and the body agree on
  `fill(false)`. See default spec section 7, item 2.

**`fill(bit)`.** The docs say "Assigns all bits in this vector to the given boolean value;
after `.fill(true)` `all()` is true, after `.fill(false)` `none()` is true." Under
`Valid v`, it returns `ok v'` with `Valid v'` and `model v' = replicate n bit`.

**`set_all()`** (deprecated). The docs say "Sets all bits to 1." Under `Valid v`, it
returns `ok v'` with `Valid v'` and `model v' = replicate n true`.

**`negate()`.** The docs say "Flips all bits." Under `Valid v`, it returns `ok v'` with
`Valid v'` and `model v' = m.map not`.

**`grow(k, value)`.** The docs say "Grows the `BitVec` in-place, adding `n` copies of
`value`. Panics if the new len overflows a `usize`."

- Under `Valid v` and `n + k ≤ usize::MAX`: `ok v'` with `Valid v'` and
  `model v' = m ++ replicate k value`.
- If `n + k > usize::MAX`: panic ("capacity overflow"). `Valid` is not needed; the
  `checked_add` comes first.

## 3. Element insertion and removal

**`pop()`.** The docs say "Removes the last bit … and returns it. Returns `None` if the
`BitVec` is empty." Under `Valid v`:

- if `m = []`: `ok (none, v')` with `model v' = []` and `Valid v'`;
- otherwise: `ok (some m.getLast, v')` with `model v' = m.dropLast` and `Valid v'`.

Equivalently, the result is `m.getLast?` and the new model is `m.dropLast`.

**`insert(at, bit)`.** The docs say "Inserts a given bit at index `at`, shifting all bits
after by one. Panics if `at > len`."

- Under `Valid v`, `at ≤ n` and `n + 1 ≤ usize::MAX`: `ok v'` with `Valid v'` and
  `model v' = m.insertIdx at bit`.
- If `at > n`: panic. `Valid` is not needed; the assert is the first statement.
- If `at ≤ n = usize::MAX` (undocumented): `∃ e, fail e`, an integer overflow in the
  debug model. Default spec section 7, item 3.

**`remove(at)`.** The docs say "Remove a bit at index `at`, shifting all bits after by
one. Panics if `at >= len`."

- Under `Valid v` and `at < n`: `ok (b, v')` with `m[at]? = some b`, `Valid v'` and
  `model v' = m.eraseIdx at`.
- If `at ≥ n`: panic.

**`append(other)`.** The docs say "Moves all bits from `other` into `Self`, leaving `other`
empty."

- Under `Valid v`, `Valid o` and `n + o.nbits ≤ usize::MAX`: `ok (v', o')` with
  `Valid v'`, `Valid o'`, `model v' = m ++ model o` and `model o' = []`.
- If `n + o.nbits > usize::MAX` (undocumented): `∃ e, fail e` in the debug model. Release
  builds wrap instead. Default spec section 7, item 3.

**`split_off(at)`.** The docs say "Splits the `BitVec` into two at the given bit,
retaining the first half in-place and returning the second one. Panics if `at` is out of
bounds."

- Under `Valid v` and `at ≤ n`: `ok (r, v')` with `Valid v'`, `Valid r`,
  `model v' = m.take at` and `model r = m.drop at`. This includes `at = 0` (all bits
  move) and `at = n` (empty result).
- If `at > n`: panic.

## 4. Queries

**`all()`.** The docs say "Returns `true` if all bits are 1." Under `Valid v`, the result
is `ok (m.all id)`. An empty vector gives `true`, consistent with the `fill(true)` doc
invariant.

**`none()`.** The docs say "Returns `true` if all bits are 0." Under `Valid v`, the result
is `ok (!m.any id)`. An empty vector gives `true`.

**`any()`.** The docs say "Returns `true` if any bit is 1." Under `Valid v`, the result is
`ok (m.any id)`.

**`count_ones()`.** The docs say "Returns the number of ones" (Hamming weight). Under
`Valid v`, it returns `ok c` with `c : U64` and `c.val = m.count true`. No overflow is
possible, because `n < 2^64`.

**`count_zeros()`.** The docs say "Returns the number of zeros." Under `Valid v`, it
returns `ok c` with `c.val = m.count false`. The trailing padding zeros are not counted.

**`eq_vec(bools: &[bool])`.** The docs say "Compares a `BitVec` to a slice of `bool`s. …
Panics if the `BitVec` and slice are of different length."

- Under `Valid v` and `bools.length = n`: the result is `ok (decide (m = bools.val))`.
- If `bools.length ≠ n`: panic.

**`to_bytes()`.** The docs say "the first bit in the `BitVec` becomes the high-order bit
of the first byte. If the size of the `BitVec` is not a multiple of eight then trailing
bits will be filled-in with `false`." Under `Valid v`, it returns `ok bs` (a `Vec<u8>`)
with these properties:

- `bs.length = ⌈n / 8⌉`, and
- `bs.val.flatMap (byteBits ∘ val) = m ++ replicate ((8 − n % 8) % 8) false`.

Equivalently, bit `7 − j` of byte `k` is `m[8k + j]?.getD false`. As a consequence,
`from_bytes_general (to_bytes v)` has model `m` padded with `false` to a multiple of 8.

## 5. Binary block operations

The binary operations are `or`, `and`, `difference`, `xor`, `nand`, `nor` and `xnor`,
plus the deprecated `union` (= `or`) and `intersect` (= `and`). The docs say: "Sets
`self` to the [op] of `self` and `other`. Both bitvectors must be the same length.
Returns `true` if `self` changed. Panics if the bitvectors are of different lengths."

The pointwise operations `op : Bool → Bool → Bool` are:

| API | `op a b` |
|---|---|
| `or`, `union` | `a ∨ b` |
| `and`, `intersect` | `a ∧ b` |
| `difference` | `a ∧ ¬b` |
| `xor` | `a ≠ b` |
| `nand` | `¬(a ∧ b)` |
| `nor` | `¬(a ∨ b)` |
| `xnor` | `a = b` |

Contract:

- Under `Valid v`, `Valid o` and `n = o.nbits`: `ok (changed, v')` with `Valid v'`,
  `model v' = List.zipWith op m (model o)` and `changed = decide (model v' ≠ m)`.
- If `Valid o` and `n ≠ o.nbits`: panic, from the `assert_eq!` in `process`.
  `Valid o` is needed because `debug_assert!(other.is_last_block_fixed())` runs before
  that assert. On an invalid `other`, that `debug_assert` may itself fail first (with an
  assertion failure or an out-of-bounds index), so the panic case is stated under
  `Valid o`. No premise on `self` is needed for the panic case.
- `other` is borrowed immutably, so it is unchanged.

## 6. Clone, equality and ordering

**`Clone::clone_from(source)`.** The std contract is "Performs copy-assignment from
`source`". Under `Valid s`, it returns `ok v'` with `Valid v'` and
`model v' = model s`. There is no premise on the old `self`. If the adapted body uses an
element-wise `clone_from` of `B`, `LawfulBlock` may need an additional
`clone_from_ok : ∀ x y, cloneInst.clone_from x y = ok y`, recorded as a spec change.

**`PartialEq::eq(other)`.** The std contract is equality. Under `Valid v` and `Valid o`,
the result is `ok (decide (m = model o))`. Lengths are compared first; under `Valid`,
equal lengths imply equal block counts.

**`Ord::cmp(other)`.** Not documented. The specified order is lexicographic on bits with
`false < true`, a proper prefix being smaller (the `Vec<bool>` order). Define the
spec-side function `lexCmp : List Bool → List Bool → Ordering` recursively:

```
lexCmp []       []       = .Equal
lexCmp []       (_ :: _) = .Less
lexCmp (_ :: _) []       = .Greater
lexCmp (a :: s) (b :: t) = if a = b then lexCmp s t else (if a then .Greater else .Less)
```

Under `Valid v` and `Valid o`, the result is `ok (lexCmp m (model o))`, expressed in the
Aeneas `Ordering` type.

**`PartialOrd::partial_cmp(other)`.** Under `Valid v` and `Valid o`, the result is
`ok (some (lexCmp m (model o)))`.

## 7. Iterators

**`Blocks::next`, `Blocks::next_back`, `Blocks::size_hint`.** Let `rb` be the list of
blocks not yet yielded. For a `Blocks` freshly obtained from `blocks()` (default
`blocks_contract`), `rb = v.storage.val`.

| Call | Result | New `rb` |
|---|---|---|
| `next` | `rb.head?` | `rb.tail` |
| `next_back` | `rb.getLast?` | `rb.dropLast` |
| `size_hint` | `(rb.length, some rb.length)` | unchanged |

The Lean `rb` is whatever the adapted iterator representation keeps: `slice.drop i` for
an index-only front iterator, or `slice[front, back)`. Inventory gap: the adapted
`extraction.json` currently lists only `Blocks::next_adapted`. `next_back` and
`size_hint` must be added or marked unproved.

**`Iter::nth(k)`.** The docs say "used by the compiler to optimize `Iterator::skip`"; the
std contract returns the `k`-th remaining element. Let `rem = iterRemaining L it`, as in
`../iter/proofs/Specs.lean`. Under `IterValid it`, it returns `ok (rem[k]?, it')` with
`IterValid it'` and `iterRemaining it' = rem.drop (k + 1)`. This includes `k ≥ rem.length`,
which gives `None` and an exhausted iterator, matching `Range::nth`.

**`Iter::size_hint`.** Under `IterValid it`, it returns
`ok (rem.length, some rem.length)`. Because the range is not modified, `start > end`
gives `(0, some 0)`.

The adapted `Iter` contracts need the iter-profile `Iter` type and model. If the adapted
package has its own copy of `Iter`, it duplicates `IterValid` and `iterRemaining`
verbatim.

## 8. Not in this profile

All other APIs are inventoried in `../default/specification.md`, section 4. That includes
the `IntoIter` `ExactSizeIterator`/`size_hint` finding, which no profile proves.

## Addendum 1 (2026-12-15): Lean statements and new adapted bodies

**Lean statements.** `proofs/Specs.lean` now states the contracts of sections 1–7 over
the generated model `BitVecAdapted.lean` (namespace `bit_vec.adapted`), as
`def <api>_adapted_contract : Prop`. The shared definitions are byte-identical copies:
`popcount`, `LawfulBlock`, `blockVal`, `bitAt`, `model`, `blocksFor` and `Valid` come
from the default `Specs.lean`; `IterValid` and `iterRemaining` from the iter
`Specs.lean`; `threadCalls` from the default `Specs.lean`.

New helper definitions:

| Helper | Meaning |
|---|---|
| `byteBits` | the 8 bits of a byte, most significant first |
| `lexCmp` | lexicographic order (section 6), returning Lean `Ordering`, which is what the model uses |
| `blocksRemaining it` | `it.iter.slice.val.drop it.iter.i`, the Aeneas slice iterator's remaining blocks |
| `BinopContract f op` | the shared shape of section 5 |

Panic contracts use `∃ e, … = fail e`, because adapted `assert!` extracts to
`massert` (`fail assertionFailure`) where the release raises a plain panic. The one
exception is `push_overflow_adapted_contract`, which keeps `fail Error.panic` from
`expect`.

**New adapted bodies (reason: formatted panic messages).** The pinned Aeneas backend
models `core::fmt::Formatter` with an axiom. Every release body containing a formatted
panic message therefore fails the axiom audit: `set`, and through it `push`,
`from_fn_general` and `pop`, as well as `insert` and `remove`.

The proof implementer added `set_adapted`, `push_adapted` and
`from_fn_general_adapted`. They repeat the release bodies with only the message removed
(`assert!(i < self.nbits)`); the panic conditions are unchanged. `pop_adapted` now calls
`set_adapted`, and `insert_adapted` and `remove_adapted` use message-free asserts. The
contracts below mirror the default-profile `set_contract`, `set_panic_contract`,
`push_contract`, `push_overflow_contract` and `from_fn_general_contract`.

| Contract | Statement |
|---|---|
| `set_adapted_contract` | under `Valid v` and `i < n`: `ok v'`, `Valid v'`, `model v' = m.set i x` |
| `set_panic_adapted_contract` | if `i ≥ n`: `∃ e, fail e` (no `Valid` premise) |
| `push_adapted_contract` | under `Valid v` and `n + 1 ≤ usize::MAX`: `model v' = m ++ [b]`, `Valid v'` |
| `push_overflow_adapted_contract` | if `n = usize::MAX`: `fail Error.panic` |
| `from_fn_general_adapted_contract` | the three-way `threadCalls` statement (success, failure, divergence) |

Consequence for the default profile: the default-profile `set`, `push` and
`from_fn_general` proofs (release bodies) will show the `Formatter` axiom in
`#print axioms`. The release-body claims must either disclose that axiom, or be
reported as proved only via the adapted bodies together with the release-correspondence
argument. This record does not change any contract text.

**Adapted-body review (designer).** The designer read every `*_adapted` body against
the release body. Apart from capacity, the bodies preserve release behaviour on `Valid`
inputs:

- `resize` replaces `pop`/`truncate`/`clear`. Removing `reserve` changes only capacity.
- Index loops replace iterator adaptors and visit the same elements in the same order.
- `Range::nth` and `size_hint` are reproduced exactly, including the `start > end` case,
  which ends with `start := end`.
- The `all` short-circuit is identical.
- `clone_from` assigns `source.storage.clone()`, which yields the same values as
  `Vec::clone_from`.
- `<u8>::bits()` becomes the literal `8`.

Differences that remain, none of them observable for `Valid` inputs:

1. Panic kinds differ. Release `assert!(cond, "…")` and slice-range panics become
   `massert`, giving `fail assertionFailure`.
2. The added `assert!`s are redundant guards:
   - `process_adapted`: `full_blocks ≤ that.storage.len()`, which mirrors the
     `split_at` panic;
   - `split_off_adapted`: `w ≤ storage.len()`;
   - `insert_adapted` and `remove_adapted`: `block_at < storage.len()`.

   Under `Valid` they always hold. On invalid inputs they fail at a different point
   than release, but release also fails in those cases.
3. `reverse_bits_adapted` computes the bit reversal with a loop, where release uses a
   table lookup. It is specified by `reverse_bits_adapted_contract`, and the
   differential tests compare all 256 inputs.

No contract weakening was needed.

**Addendum 2 (2026-12-15).** `iter_clone_adapted_contract`: the adapted copy of the derived `Clone for Iter` (`adapted.Iter.clone_adapted`) returns `ok it`, an exact copy with the same borrowed vector and range. It needs no premise.

**Addendum 3 (2026-12-15, spec change requested by the coordinator; made by the proof role and reviewed independently).** Two contracts are weakened by a size premise. Their conclusions are unchanged.

- `count_zeros_adapted_contract` adds `len + w ≤ 2^64`. The body adds up zero counts over all `ceil(len/w) * w ≤ len + w - 1` storage bits in a `u64` before subtracting the padding. This overflows only when `len > 2^64 - w` and the vector is almost all zeros.
- `to_bytes_adapted_contract` adds `len + 7 ≤ usize::MAX`. The body computes the bit offset `byte_idx * 8 + bit_idx` up to `len + 6`. The premise is one stricter than the minimal `len + 6 ≤ usize::MAX`; the extra unit keeps the loop bound `bytes * 8 ≤ usize::MAX + 1` simple.

Both regions need about 2 EiB of storage. That is below Rust's `isize::MAX` allocation limit, so the language allows it, but no real machine can allocate it. The release code has the same arithmetic. In a debug build it panics at these sizes. In a release build the `to_bytes` offset wraps and could read wrong bits. This is the same unreachable class as §7 item 3.

The proofs for `all`, `grow`, `insert`, `remove`, `append`, `split_off` and `from_bytes_general` use their contracts as stated in `Specs.lean`, without new premises. Their failure halves are proved as `∃ e, … = fail e`, not as a specific panic message. (Addendum 4 below closes the `insert` gap that this addendum originally recorded.) `reverse_bits_adapted_contract`, for the private helper `util::reverse_bits`, is also proved. That helper replaces the release table lookup with a bit loop; the contract fixes all 8 output bits, and the differential test compares all 256 inputs.

**Addendum 4 (2026-12-15, coordinator request; reviewed independently).** `insert_overflow_adapted_contract` states the §3 case that `insert_adapted_contract`'s premise excluded: if `at ≤ len = usize::MAX`, the call fails. This adds a contract and does not weaken any existing one. It needs no `Valid` premise. The proof does not depend on the vector's contents. Because `w` divides `2^32` and `2^64`, `usize::MAX % w ≠ 0`, so no block is pushed. The `len + 1` increment then overflows. `api_insert_adapted` now proves both contracts.
