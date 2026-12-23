# Pearlite contracts of the Creusot profile (bit-set 0.11.1)

Role: proof implementer. The source of truth for intended behaviour is the
frozen independent specification
`../aeneas/profiles/default/specification.md` (C1–C36, premises T1–T5). This
file lists how each contract is expressed in Pearlite in `src/`, and every
place where the Creusot statement differs from the frozen text, with the
reason. No contract is weakened silently; the differences are listed in §4.
Which contracts are proved is decided by the run manifest and `results.md`,
not by this file.

## 1. Model (Pearlite, `src/bit_vec/mod.rs`, `src/set.rs`)

| Frozen notion | Pearlite |
| --- | --- |
| block width `w` | `B::bits_l()` (trait logic item); `u32::bits_l() = 32`, law `8 <= bits_l() <= 64` |
| `bit(s, i)` | `seq_bit(storage, i) := 0 <= i < 32·len && storage[i / 32].nth_bit(i % 32)` (`nth_bit` = Why3 `BV32.nth`, LSB = bit 0) |
| `nbits`, `L` | `BitVec::nbits_l()`, `BitVec::blocks_l().len()`; `BitSet::nbits_l()`, `BitSet::nblocks_l()` |
| I (I1, I2) | `BitVec::valid() := blocks_l().len() == ceil_div(nbits_l(), 32) && forall i. nbits_l() <= i < 32·len ==> !bit_l(i)` |
| `Valid(s)` | `BitSet::valid() := bit_vec.valid()`; T1 is an explicit precondition (no Creusot type invariant, see §4.2) |
| `i ∈ elems(s)` | `elem(i) := 0 <= i < nbits_l() && bit_l(i)` |
| `ceil(a / w)` | `ceil_div(a, w) := if a % w == 0 { a / w } else { a / w + 1 }` |
| from_bytes bit order | `bytes@[k].nth_bit(7 - j)` for element `8k + j` (MSB first) |
| `popcount` | `pop_prefix(x, n)` = number of `k < n` with `x.nth_bit(k)` |

The block type is fixed to `u32` (adaptation A1 in `correspondence.md`); every
generic row of the frozen ledger is therefore "B = u32 only".

## 2. Contracts on bit-set APIs (`src/set.rs`)

T1 is an explicit precondition `requires self.valid()` / `requires
other.valid()` wherever the body relies on I, and output validity (frozen §2) is
an explicit `ensures … valid()` on every constructor and mutator. (A Creusot
type invariant on `BitSet` was tried and rejected: it makes `get_mut`
unprovable, see `results.md` K9.)

| C | API | Pearlite contract |
| --- | --- | --- |
| C1 | `new`, `new_general`, `Default::default` | `ensures result.valid() && result.nbits_l() == 0 && result.nblocks_l() == 0` (hence no element) |
| C2 | `with_capacity(k)`, `with_capacity_general(k)` | `ensures result.valid() && result.nbits_l() == k@`; `forall i. !result.elem(i)`; `L = ceil(k/32)` follows from `valid()` |
| C3 | `from_bit_vec(bv)`, `from_bit_vec_general(bv)` | `ensures result.bit_vec == bv` for every `bv` (validity of the result then follows exactly when I(bv)) |
| C4 | `from_bytes(b)`, `from_bytes_general(b)` | `requires 8·b.len() <= usize::MAX`; `ensures valid && nbits_l() == 8·b.len()`; `forall k < m, j < 8. result.elem(8k + j) == b[k].nth_bit(7 - j)`; `forall i. result.elem(i) ==> i < 8·m` |
| C5 | `into_bit_vec` | `ensures result == self.bit_vec` |
| C6 | `get_ref` | `ensures *result == self.bit_vec` |
| C7 | `get_mut` | `ensures *result == self.bit_vec && ^result == (^self).bit_vec` (validity of the final set is the caller's obligation, T1 on `bv'`) |
| C8 | `capacity` | `ensures result@ >= self.nbits_l()` (stronger than the frozen "unconstrained": follows from creusot-std `Vec::capacity >= len` and `saturating_mul`) |
| C9 | `reserve_len`, `reserve_len_exact` | `ensures (^self).bit_vec.nbits_l() == self.bit_vec.nbits_l() && (^self).bit_vec.blocks_l() == self.bit_vec.blocks_l()` for every `len` (capacity growth not claimed, T2) |
| C17 | `make_empty`, `clear` | `ensures valid && nbits_l, nblocks_l unchanged && forall i. !(^self).elem(i)` |
| C18 | `reset` | `ensures valid && nbits_l() == 0 && nblocks_l() == 0` |
| C19 | `contains(v)` | `ensures result == self.elem(v@)` for every `v` |
| C23 | `insert(v)` | `requires v@ < usize::MAX@` (see §4); `ensures result == !self.elem(v@)`; `self.elem(v@) ==> ^self == *self`; `forall j. (^self).elem(j) == (self.elem(j) || j == v@)`; `(^self).nbits_l() == max(n, v + 1)` |
| C24 | `remove(v)` | `ensures result == self.elem(v@)`; `nbits_l`, `nblocks_l` unchanged; `!self.elem(v@) ==> ^self == *self`; `forall j. (^self).elem(j) == (self.elem(j) && j != v@)` |
| C25 | `truncate(e)` | `ensures (^self).nbits_l() == min(n, e)`; `forall j. (^self).elem(j) == (self.elem(j) && j < e)`; `e >= n ==> ^self == *self`; `L' = ceil(nbits'/32)` follows from `valid()` |
| C31 | `Clone::clone` | `ensures result.bit_vec.nbits_l() == self.bit_vec.nbits_l() && result.bit_vec.blocks_l() == self.bit_vec.blocks_l()` |
| C32 | `Clone::clone_from` | `requires other.valid()` (T1); `ensures (^self).bit_vec.nbits_l() == other.bit_vec.nbits_l() && (^self).bit_vec.blocks_l() == other.bit_vec.blocks_l()` |

Not compiled by Creusot in this profile (`#[cfg(not(creusot))]`, see
`results.md` for the reason of each): C10 `shrink_to_fit`, C11–C14 (`*_with`,
`other_op`), C15 `count`/`len`, C16 `is_empty`, C20–C22, C26–C30 (iterators),
C33 (`FromIterator`/`Extend`), C34–C36 (`PartialEq`/`Ord`/`PartialOrd`).

## 3. Contracts on vendored bit-vec items (`src/bit_vec/mod.rs`)

These are the D items of the frozen §1.1, derived from the vendored bodies.

| Item | Contract |
| --- | --- |
| `BitBlock` (trait) | `bits: result@ == bits_l()`; `bytes: result@ == bits_l() / 8` (default body proved); `count_ones: result@ <= bits_l()`; `count_zeros` default body proved |
| `impl BitBlock for u32` / `u8` | `bits = $size`, `from_byte: result@ == byte@`, `count_ones: result@ == pop_prefix(self, $size)`, `count_zeros: result@ == $size - pop_prefix`, `one = 1`, `zero = 0`, law `bits_l` range; trait refinements proved |
| `blocks_for_bits::<B>` (both crates) | `result@ == ceil_div(bits@, B::bits_l())`, generic in `B` |
| `mask_for_bits` | `forall k < 32. result.nth_bit(k) == (bits % 32 == 0 || k < bits % 32)` |
| `from_elem(_general)` | `valid && nbits == len && forall i. elem(i) == (bit && i < len)` |
| `from_bytes(_general)` | as C4 |
| `new_general`, `with_capacity_general`, `Default` | `valid && nbits == 0 && L == 0` |
| `get` | `requires valid`; `result == if i < nbits { Some(bit_l(i)) } else { None }` |
| `set` | `requires valid && i < nbits`; `valid' && nbits' == nbits && forall j. bit'(j) == if j == i { x } else { bit(j) }` |
| `Index::index` | `requires valid && i < nbits`; `*result == bit_l(i)` |
| `truncate`, `fill`, `grow` (value = false part), `reserve(_exact)`, `capacity`, `remove_all`, `shrink_to_fit`, `len`, `set_len`, `storage`, `storage_mut`, `blocks`, `Clone` | see `src/bit_vec/mod.rs` |
| `fix_last_block`, `last_block(_mut)_with_mask`, `is_last_block_fixed`, `storage_len_matches_nbits` | private helpers, stated relative to I1 |
| `Blocks` | `IteratorSpec` with `produces` = remaining-block sequence split pointwise; `next` and `size_hint` refine the `Iterator` trait contracts |

`grow(n, value)`: the contract states validity and `nbits' = nbits + n` for both
values of `value`, and element preservation only for `value == false` (the only
value bit-set passes). The `value == true` element contract of bit-vec is not
claimed.

## 4. Changes relative to the frozen specification

1. **Panic contracts become domain preconditions (C4 ¬P-BYTES, C23c).** Creusot
   proves absence of panics; a `fail` outcome cannot be a postcondition. The
   Creusot contracts therefore carry `requires 8·len <= usize::MAX` (C4) and
   `requires value < usize::MAX` (C23), which exclude exactly the panicking
   domain. The panics themselves are not proved here (they are covered by the
   Aeneas profile / native observation). C23 cases (a) and (b) are unaffected:
   every `v ∈ E` satisfies `v < nbits <= usize::MAX`.
2. **T1 as explicit preconditions.** Frozen T1 ("every caller-supplied value
   satisfies I") is an explicit `requires valid()` where the body needs it, and
   output validity is an explicit postcondition. Consequence: the
   `Clone::clone_from` trait refinements (`BitVec`, `BitSet`) cannot be
   discharged, because the creusot-std trait contract has no precondition; they
   are recorded as open. A `BitSet` type invariant was tried; it does not close
   the `BitSet` refinement in this setting and breaks `get_mut`.
3. **C8 strengthened**: `capacity() >= nbits` instead of "unconstrained".
4. **B = u32 only** for every generic row (A1).
5. **T5 narrowed**: the u32 `BitBlock` impl is proved; only `u32::count_ones` /
   `count_zeros` values (S1/S2) and `u8::reverse_bits` (S5, for the adapted
   `from_bytes` path) remain std models (`assumptions.md`).
6. **Partial correctness for loops.** The frozen statement form is total
   success. No function in this profile carries `#[check(terminates)]`, and the
   loops in the vendored `BitVec::grow` and `BitVec::fill` have no variant. The
   Creusot results are therefore partial correctness: if the method returns, it
   returns normally and satisfies its postcondition, and it does not panic. The
   affected claims are C17 (`make_empty`/`clear`, via `fill`) and C23
   (`insert`, via `grow`). Loop-free bodies (for example `contains`, `remove`,
   `truncate`, `with_capacity`) terminate trivially, but no termination
   obligation was checked for them either. The Aeneas profile proves total
   success for its contracts.
7. **T4 is replaced by trusted std contracts.** The frozen T4 (core/alloc
   models are Lean definitions, never axioms) has no Creusot counterpart.
   Standard-library behaviour here comes from trusted `extern_spec!` contracts:
   those shipped in creusot-std 0.14.0, plus S1–S5 written in this profile
   (`assumptions.md`).
