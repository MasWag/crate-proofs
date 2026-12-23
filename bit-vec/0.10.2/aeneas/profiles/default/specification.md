# Specification: bit-vec 0.10.2

Specification-design artefact. It was written from the crate documentation, the public
API and ordinary bit-vector mathematics. The release bodies were read only to pin down
exact panics and the representation. No proof existed when it was written. Proof
implementation (`proofs/Proofs/`) and independent review are separate roles. Any change
to this file or to a `Specs.lean` after proof work starts must be recorded with its reason.

## 1. Scope

| Item | Value |
|---|---|
| Release | crates.io `bit-vec` 0.10.2, checksum-pinned source in `.work/source` (never edited) |
| Features | release default (`std`). `serde`, `borsh` and `miniserde` are off and excluded. |
| Target | `aarch64-apple-darwin` (`usize` is 64 bits) |
| Build | debug, so `debug_assert!` is compiled into the extracted model. Exception: `BitVec::ensure_invariant` is gated by `cfg!(test)`, so it extracts to `ok ()`. |
| Profiles | `default`: unchanged release bodies, model `proofs/Generated/.../BitVecRs.lean`. `iter`: unchanged release bodies of `Iter`, separate package `../iter/proofs`, model `BitVecIter.lean`. `adapted`: add-only rewrites of release bodies whose std calls have no Aeneas model; contracts in `../adapted/specification.md`. |
| Lean statements | `proofs/Specs.lean` (default) and `../iter/proofs/Specs.lean` (iter), namespace `bit_vec.Spec`. They contain `Prop` definitions only: no theorems, no `sorry`, no axioms. |

Each contract is a `def <api>_contract : Prop`. A contract counts as established only when
a theorem `<api>_contract` is proved and its `#print axioms` output has been reviewed.
Extraction, compilation and native tests do not count as proof.

Native tests (`cargo test`) are reported separately from formal proof. While writing this
specification, the designer ran a differential probe outside the repository (not
evidence). It compared every adapted-profile operation with a `Vec<bool>` reference for
`u8`, `u16`, `u32`, `u64` and `usize` blocks in a debug build. It found no disagreement
apart from the `IntoIter` finding in section 7.

## 2. Trusted premise: `LawfulBlock`

The `BitVec<B>` methods are generic over `B: BitBlock`. The crate's `impl BitBlock for
u8/u16/u32/u64/usize` instances can only be extracted together with generated axioms for
the primitive operator traits (`Shl`, `BitAnd`, …), because Aeneas has no model for
those. Every contract is therefore stated for an arbitrary instance `inst : BitBlock B`
that comes with a witness `L : LawfulBlock inst`.

Fields of `LawfulBlock`, where `toNat` is the unsigned value of a block:

| Field | Meaning (Rust primitive guarantee) |
|---|---|
| `w`, `w_cases` | Bit width. `w ∈ {8,16,32,64}`: the widths of the five primitive instances on the target. |
| `toNat`, `toNat_lt`, `toNat_inj` | Injective abstraction into `[0, 2^w)` |
| `bits_ok` | `B::bits()` returns `w` |
| `bytes_ok` | `B::bytes()` returns `w / 8` (the trait default) |
| `zero_ok`, `one_ok` | `B::zero()` is 0 and `B::one()` is 1 |
| `clone_ok` | `Copy` clone is the identity |
| `eq_ok`, `ne_ok` | `==` and `!=` decide value equality |
| `not_ok` | `!x = 2^w − 1 − x` |
| `bitand_ok`, `bitor_ok`, `bitxor_ok`, `bitor_assign_ok` | Bitwise `&`, `\|`, `^`, `\|=` |
| `shl_ok` | `x << n = (x · 2^n) mod 2^w`, **only for `n < w`** |
| `shr_ok` | `x >> n = ⌊x / 2^n⌋`, **only for `n < w`** |
| `sub_ok` | `x − y`, **only when `y ≤ x`** (no claim about underflow) |
| `from_byte_ok` | `B::from(u8)` zero-extends |
| `count_ones_ok`, `count_zeros_ok` | Popcount of the `w`-bit word, and `w −` popcount |

The premise deliberately says nothing about `Add`, `Rem`, `Ord` or `Hash` of `B`, about
shifts by `n ≥ w` (overflow panics in debug builds), or about underflowing subtraction.
No specified body uses any of these.

The designer checked every shift in the release bodies, including `mask_for_bits`,
`process`, `append`, `split_off`, `insert` and `remove`. All shift amounts are `< w`, and
all subtractions on `B` are `(1 << k) − 1` with `k < w`.

**Trust boundary.** "Each crate primitive instance satisfies `LawfulBlock`" is a reviewed,
unproved assumption about Rust's unsigned integer semantics. It is not a theorem, and no
concrete `u32` instance was extracted. The proof team should also give a satisfiability
witness: a concrete model instance that satisfies `LawfulBlock`. Without one, every
contract could hold vacuously.

Other trusted pieces are the Aeneas standard-library models used by the extracted bodies:
`Vec`, `Slice`, `Range::next/next_back`, `Option::map/expect/unwrap`, `checked_add`,
`vec::from_elem`, `Vec::with_capacity` (no capacity field) and `Vec::clone`. One of them
is a library **axiom**: `core.slice.Slice.get_unchecked` is `opaque`, and its behaviour is
given only by `core.slice.Slice.get_unchecked_SliceIndexUsizeSlice_spec`. Any proof of
`get_unchecked_contract` necessarily depends on that axiom, and the axiom must be
disclosed.

## 3. Abstract model and representation invariant

- `model L v : List Bool`, of length `v.nbits`. Bit `i` is
  `Nat.testBit (toNat storage[i / w]) (i % w)`: bits run least-significant first within
  a block, and block 0 comes first.
- `blocksFor w n = ⌈n / w⌉`.
- `Valid L v`, which states invariants (2) and (3) from the crate's header comment:
  - `storage.length = ⌈nbits / w⌉`, and
  - every block `j` satisfies `toNat storage[j] < 2^(nbits − j·w)`, using natural
    subtraction. That is, every storage bit at a global position `≥ nbits` is zero. The
    clause is vacuous for full blocks.

Constructors establish `Valid`. Every mutator takes `Valid` as a premise and includes
`Valid` in its post-condition, so the contracts compose. Raw-representation observers
(`storage`, `blocks`) are specified against the storage list. Under `Valid`, that list is
fully determined by `model`.

Contract form: total success is stated as `∃ out, f args = ok out ∧ P out` under explicit
premises. Documented panics are stated as `f args = fail Error.panic`. Representation-size
premises are explicit. Capacity is not part of Aeneas's `Vec` model, so every capacity
observation is out of scope.

## 4. API inventory

Profile codes: **D** = default, **I** = iter, **A** = adapted (`../adapted/specification.md`),
**X** = excluded (reason given).

### 4.1 Inherent methods of `BitVec<u32>` (all X)

| API | Reason |
|---|---|
| `new`, `from_elem`, `with_capacity`, `from_bytes`, `from_fn` | Extracting `impl BitBlock for u32` yields generated axioms for the `u32` operator impls. Each method is a one-line delegate to the matching `_general` function with `B = u32`, or to `Default` for `new`. A reader may infer their behaviour from the `_general` contracts only under two conditions: the trusted assumption that `u32`'s instance satisfies `LawfulBlock` (`w = 32`), and inspection (not proof) of the one-line delegation. |

### 4.2 Inherent methods of `BitVec<B: BitBlock>`

| API | Prof. | Contract / reason |
|---|---|---|
| `new_general` | D | `new_general_contract` |
| `from_elem_general` | D | `from_elem_general_contract` |
| `with_capacity_general` | D | `with_capacity_general_contract` (contents only) |
| `from_bytes_general` | A | see adapted spec |
| `from_fn_general` | D | `from_fn_general_contract` |
| `blocks` | D | `blocks_contract` |
| `storage` | D | `storage_contract` |
| `storage_mut` | X | `unsafe` raw-state mutator: the caller may break `Valid` |
| `get` | D, I | `get_contract` (restated in the iter package) |
| `get_unchecked` | D | `get_unchecked_contract`, under its safety precondition `i < len` (depends on the library axiom) |
| `get_mut`, `get_unchecked_mut` | X | return `MutBorrowedBit`, which holds `Rc<RefCell<&mut _>>` (not supported by Aeneas) |
| `set` | D | `set_contract`, `set_panic_contract` |
| `set_all` (deprecated) | A | |
| `negate` | A | |
| `union`, `intersect` (deprecated) | A | delegate to `or` and `and` |
| `or`, `and`, `difference`, `xor`, `nand`, `nor`, `xnor` | A | |
| `all`, `none`, `any` | A | |
| `count_ones`, `count_zeros` | A | |
| `iter` | I | `iter_contract`, `iter_drain_contract` |
| `iter_mut` | X | `IterMut` holds `Rc<RefCell<&mut _>>` |
| `append`, `split_off` | A | |
| `to_bytes`, `eq_vec`, `truncate`, `grow`, `pop` | A | |
| `reserve`, `reserve_exact`, `capacity`, `shrink_to_fit`, `push_within_capacity` | X | capacity is not modelled by Aeneas's `Vec` |
| `push` | D | `push_contract`, `push_overflow_contract` |
| `len` | D, I | `len_contract` |
| `set_len` | X | `unsafe` raw-state mutator |
| `is_empty` | D | `is_empty_contract` |
| `clear` (deprecated) | A | see section 7, item 2 |
| `fill`, `insert`, `remove`, `remove_all` | A | |

### 4.3 Trait implementations on public types

| Impl | Prof. | Contract / reason |
|---|---|---|
| `Index<usize> for BitVec` `index` | D | `index_contract` |
| `Default for BitVec` `default` | D | `default_contract` |
| `Clone for BitVec` `clone` | D | `clone_contract` |
| `Clone for BitVec` `clone_from` | A | |
| `PartialEq for BitVec` `eq` | A | (`ne` is the std default `!eq`, not selected) |
| `Eq for BitVec` | – | marker trait, no body |
| `PartialOrd for BitVec` `partial_cmp`, `Ord for BitVec` `cmp` | A | (the std default methods `lt`, `max`, … are not selected) |
| `Hash for BitVec` | X | hashing is out of scope |
| `Display`, `Debug for BitVec` | X | formatting is out of scope |
| `FromIterator<bool>`, `Extend<bool> for BitVec` | X | generic `IntoIterator` (Aeneas extraction error), and `reserve` (capacity) |
| `IntoIterator for BitVec` `into_iter` | D | `into_iter_contract`, `into_iter_drain_contract` |
| `IntoIterator for &BitVec` | X | Charon selector issue. The body is the trivial delegate `self.iter()`, covered by `iter_contract` only by inspection. |
| `Iterator for IntoIter` `next` | D | `into_iter_next_contract` |
| `DoubleEndedIterator for IntoIter` `next_back` | D | `into_iter_next_back_contract` |
| `ExactSizeIterator for IntoIter` (no `size_hint` override) | X | **Finding**, see section 7, item 1. `len()` panics. |
| `Iterator for Iter` `next` | I | `iter_next_contract` |
| `Iterator for Iter` `nth`, `size_hint` | A | |
| `DoubleEndedIterator for Iter` `next_back` | I | `iter_next_back_contract` |
| `ExactSizeIterator for Iter` | – | marker. Its default `len()` follows from `size_hint` (A); not selected. |
| `#[derive(Clone)] Iter`, `#[derive(Clone)] Blocks` | – | derived field-wise clone; not selected and unproved |
| `Iterator for Blocks` `next`, `size_hint`; `DoubleEndedIterator for Blocks` `next_back` | A | |
| `ExactSizeIterator for Blocks` | – | marker; not selected |
| `Iterator`, `DoubleEndedIterator`, `ExactSizeIterator for IterMut` | X | `Rc<RefCell<&mut _>>` |
| `Deref`, `DerefMut`, `Drop`, `#[derive(Debug)] for MutBorrowedBit` | X | `Rc<RefCell<&mut _>>` borrow guard; formatting |
| `Display`, `Error`, `#[derive(Debug)] for DeserializeError`; `From<DeserializeError> for String` (borsh) | X | formatting, error plumbing, feature off |
| serde `Serialize`/`Deserialize`, borsh `BorshSerialize`/`BorshDeserialize`, miniserde `Serialize`/`Deserialize` (and the private `Place`/`BitVecBuilder` visitor impls) | X | features off by default; serialization is out of scope |
| `BitBlock for u8, u16, u32, u64, usize` (and the trait defaults `bytes`, `count_zeros`) | X | primitive operator impls have no Aeneas model. Represented by the trusted `LawfulBlock` premise (section 2). |

## 5. Default-profile contracts (`proofs/Specs.lean`)

All contracts are quantified as `∀ {B} (inst : BitBlock B) (L : LawfulBlock inst)`. Below,
`m = model L v` and `n = v.nbits`.

**`new_general_contract` and `default_contract`.** The docs say "Creates an empty
`BitVec`". The call succeeds with a `v'` such that `Valid v'` and `model v' = []`.

**`with_capacity_general_contract`.** The docs say "Constructs a new, empty `BitVec` with
the specified capacity … does not specify the *length*". For every `capacity`, the call
succeeds with `Valid v'` and `model v' = []`. The capacity claim and "if `capacity` is 0,
it will not allocate" are out of scope.

**`from_elem_general_contract`.** The docs say "holds `nbits` elements, setting each
element to `bit`". For every `len` and `bit`, the call succeeds with `Valid v'` and
`model v' = replicate len bit`. There is no size premise, because `⌈len/w⌉ ≤ len` blocks
always fit.

**`from_fn_general_contract`.** The docs say "the value at each index is `f(index)`". The
spec function `threadCalls fm idx f` calls `call_mut` on the indices `0, 1, …, len−1` in
order and threads the closure state. `idx : List Usize` is characterised by
`idx.map val = range len`. The contract states three cases:
- If the calls return `ok (bs, _)`, then `from_fn_general` returns `ok v'` with `Valid v'`
  and `model v' = bs`.
- If they return `fail e`, then `from_fn_general` returns `fail e`.
- If they diverge, `from_fn_general` diverges.

This fixes the call order and the number of calls: each index is called exactly once,
in ascending order.

**`blocks_contract`.** The docs say "Iterator over the underlying blocks of data". It
returns a `Blocks` whose slice iterator covers exactly `v.storage` and is positioned at
index 0. Under `Valid`, this storage is `⌈n/w⌉` blocks whose bits, read
least-significant first, are `m` followed by zero padding.

**`storage_contract`.** The docs say "Exposes the raw block storage". It returns a slice
whose list is `v.storage`.

**`get_contract`.** The docs say "Retrieves the value at index `i`, or `None` if the index
is out of bounds". Under `Valid v`, it returns `ok m[i]?`. This is total: `None` exactly
when `i ≥ n`.

**`get_unchecked_contract`.** The docs say "without doing bounds checking … out-of-bounds
index is undefined behavior". Under `Valid v` and `i < n`, it returns `ok b` with
`m[i]? = some b`. Out-of-bounds calls are not specified (UB). The proof relies on the
Aeneas library axiom for `Slice::get_unchecked` (section 2).

**`set_contract` and `set_panic_contract`.** The docs say "Sets the value of a bit at an
index `i`. Panics if `i` is out of bounds".
- Under `Valid v` and `i < n`: `ok v'` with `Valid v'` and `model v' = m.set i x`.
- If `i ≥ n`: `fail Error.panic`. `Valid` is not required for the panic case.

**`len_contract`.** The docs say "total number of bits". It returns `ok k` with
`k = m.length`.

**`is_empty_contract`.** The docs say "true if there are no bits". It returns
`ok m.isEmpty`.

**`push_contract` and `push_overflow_contract`.** The docs say "Pushes a `bool` onto the
end".
- Under `Valid v` and `n + 1 ≤ usize::MAX`: `ok v'` with `Valid v'` and
  `model v' = m ++ [b]`.
- If `n = usize::MAX`: `fail Error.panic` ("Capacity overflow"). Because `usize::MAX` is
  odd and `w` is even, no block is pushed before the check.

**`index_contract`.** "Can also use array indexing" (`bv[i]`); the body uses
`expect("index out of bounds")`. Under `Valid v`, the result is `ok b` when
`m[i]? = some b` and `fail Error.panic` otherwise.

**`clone_contract`.** `clone` returns `ok v`, an equal value. Validity and the model are
therefore preserved trivially. This needs no premise on `v`, because `clone_ok` makes the
element clone the identity.

**`into_iter_contract`.** `BitVec: IntoIterator`. Under `Valid v`, it returns `it` with
`it.bit_vec = v`, `IntoIterValid it` (`Valid it.bit_vec` and `range.end ≤ nbits`) and
remaining bits `intoIterRemaining it = m`. Remaining bits are defined as
`(model it.bit_vec).take end |>.drop start`.

**`into_iter_next_contract` and `into_iter_next_back_contract`.** For every `IntoIterValid`
iterator `it`:
- `next` returns `(r, it')` with `r = rem.head?` and `rem' = rem.tail`.
- `next_back` returns `r = rem.getLast?` and `rem' = rem.dropLast`.

In both cases `it'.bit_vec = it.bit_vec` and `IntoIterValid it'`. Exhausted iterators
return `None` and remain exhausted. The `unwrap` inside the closure never panics under
these premises.

**`into_iter_drain_contract`** (end to end). Under `Valid v`, `into_iter` followed by
`n + 1` front calls of `next` (`drainNext`) yields exactly `m` and then `None`.

## 6. Iter-profile contracts (`../iter/proofs/Specs.lean`)

The package is self-contained. It duplicates `popcount`, `LawfulBlock`, `blockVal`,
`bitAt`, `model`, `blocksFor` and `Valid` verbatim, because its generated `bit_vec.*`
constants are distinct from those of the default package. The Rust `Iter<'a, B>` borrows
the vector; the model stores the `BitVec` value.

- `get_contract`, `len_contract`: identical statements over this package's `BitVec`.
- `iter_contract`: the docs say "an iterator over the elements of the vector in order".
  Under `Valid v`, it returns `it` with `it.bit_vec = v`, `IterValid it` and
  `iterRemaining it = m`.
- `iter_next_contract`, `iter_next_back_contract`: the same shape as the `IntoIter`
  contracts (`head?`/`tail`, `getLast?`/`dropLast`, `IterValid` preserved).
- `iter_drain_contract`: `iter` followed by `n + 1` calls of `next` yields exactly `m`.

## 7. Spec questions / suspected discrepancies

1. **`IntoIter` claims `ExactSizeIterator` but does not override `size_hint` (suspected
   bug).** `impl ExactSizeIterator for IntoIter<B> {}` relies on `size_hint`, but
   `impl Iterator for IntoIter` defines only `next`, so `size_hint()` is the default
   `(0, None)`. That violates the `ExactSizeIterator` contract (the hint must be exact).
   It also makes the default `ExactSizeIterator::len()` panic with its `assert_eq!` (not a
   `debug_assert`), even for an empty vector. Confirmed natively (release source,
   default features): `BitVec::from_elem(3, true).into_iter().size_hint() == (0, None)`
   and `.len()` panics with `left: None, right: Some(0)`. `Iter`, `IterMut` and `Blocks`
   all override `size_hint`. The likely intended behaviour is
   `size_hint = self.range.size_hint()`. Not in any profile's proof scope; recorded as a
   finding.
2. **`clear` (deprecated) keeps the length.** The doc says "Clears all bits in this
   vector". The body zeroes every block and leaves `nbits` unchanged, so it is equivalent
   to `fill(false)`, as the deprecation note says. It is not `Vec::clear`-like removal;
   `remove_all` does that. Confirmed natively: length 5 is preserved. The adapted
   contract states the implemented behaviour, `model' = replicate n false`. This is a doc
   ambiguity, not a bug.
3. **Unchecked length arithmetic in `append` and `insert`.** `self.nbits +=
   other.len()` and `self.nbits += 1` are unchecked. In a debug build they panic on
   overflow; in a release build they wrap and break `Valid`. `push` and `grow`, by
   contrast, use `checked_add(..).expect("capacity overflow")`. Neither `append` nor
   `insert` documents a panic. The case is practically unreachable, because it needs more
   than 2^64 bits (about 2^61 bytes) in memory. The adapted contracts take `n₁ + n₂ ≤
   usize::MAX` (or `n + 1 ≤ usize::MAX`) as a premise and record the debug-build panic.
   This is a minor robustness inconsistency.
4. **`get_unchecked` safety doc.** It says "even if the resulting reference is not used",
   but the function returns `bool`, not a reference (wording copied from `slice`). It also
   calls an index "out-of-bounds" without saying relative to what. An index in
   `[len, storage.len·w)` reads initialized memory. The contract follows the documented
   reading (`i < len`). Its proof depends on an Aeneas library axiom, because
   `Slice::get_unchecked` is opaque.
5. **`ensure_invariant` is test-only, but other `debug_assert!`s are not.**
   `ensure_invariant` checks only under `cfg!(test)`, so it is `ok ()` in the model.
   Inline `debug_assert!(other.is_last_block_fixed())` calls in `or`, `and`, `difference`,
   `xor`, `nand`, `nor`, `xnor`, `append`, `clone_from` and `cmp`, and
   `debug_assert_eq!(storage lengths)` in `process`, are in the debug model and absent in
   release builds. All contracts assume `Valid` inputs, where the two builds agree.
   Behaviour on invalid inputs is unspecified; such inputs are reachable only through the
   unsafe `storage_mut`/`set_len`, since the deserializers validate.
6. **`split_off` doc wording.** "Panics if `at` is out of bounds". The body asserts
   `at <= len`, so `at == len` is accepted and returns an empty vector, like
   `Vec::split_off`. The adapted contract specifies success for `at ≤ len` and a panic for
   `at > len`.
7. **Representation-dependent observers.** `storage`, `blocks`, `PartialEq` and `Hash`
   are correct only because of invariant (3), zeroed trailing bits. `get` returns `None`
   for `i < nbits` if the storage is too short. All of this is covered by `Valid`.
8. **No ordering docs.** `Ord`/`PartialOrd` are undocumented. They are specified as
   lexicographic order on `model` with `false < true`, where a proper prefix is less, as
   for `Vec<bool>`. The differential probe agreed.
9. **Stale crate metadata.** `#![doc(html_root_url = ".../bit-vec/0.9.0/...")]` names
   0.9.0 in the 0.10.2 release. Cosmetic.
10. **Design pushback (informational).**
    - `w_cases` restricts to the real target widths. A weaker `0 < w ∧ 8 ∣ w` would also
      suffice for every body as far as the designer checked, but it gains nothing for the
      real instances.
    - `LawfulBlock` does not constrain `clone_from` of `B`'s `Clone`. If the adapted
      `clone_from` rewrite uses an element-wise `clone_from`, the premise needs a
      `clone_from_ok` field. Record that as a specification change with its reason.
    - A satisfiability witness for `LawfulBlock` is required to rule out vacuity.
