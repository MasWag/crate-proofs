import BitVecRs

/-!
# Contracts for bit-vec 0.10.2, `default` profile

Specification-design artefact (see `../specification.md`).  This file only
*states* contracts as `Prop`s over the Aeneas-generated model `BitVecRs.lean`
(unchanged release bodies).  It contains no theorems, proofs, `sorry` or axioms.

Every contract is universally quantified over an arbitrary `BitBlock` instance
`inst` together with a `LawfulBlock inst` witness, i.e. the *trusted premise* that
the instance's operations behave like `w`-bit unsigned integers.  The concrete
`u8`/`u16`/`u32`/`u64`/`usize` instances were not extracted; that they satisfy
`LawfulBlock` is a reviewed, unproved assumption about Rust primitive integers.
-/

open Aeneas Aeneas.Std Result

namespace bit_vec.Spec

universe u v

/-! ## Block premise -/

/-- Number of one bits among the low `w` bits of `n` (popcount of a `w`-bit word). -/
def popcount (w n : Nat) : Nat :=
  ((List.range w).filter (fun k => n.testBit k)).length

/-- `LawfulBlock inst`: the generic `BitBlock` instance `inst` behaves like the
    Rust primitive unsigned integer type of width `w`, observed through the
    injective abstraction `toNat`.  Only behaviour that Rust's primitive impls
    actually guarantee is stated: shifts are only constrained for amounts `< w`
    and subtraction only when it does not underflow.  `Add`, `Rem`, `Ord` and
    `Hash` are deliberately unconstrained (no specified body uses them). -/
structure LawfulBlock {B : Type u} (inst : BitBlock B) : Type u where
  /-- Bit width (`B::bits()`). -/
  w : Nat
  /-- Unsigned value of a block. -/
  toNat : B → Nat
  /-- The widths of the crate's primitive instances (`usize` is 64-bit on the
      extraction target `aarch64-apple-darwin`). -/
  w_cases : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64
  toNat_lt : ∀ x, toNat x < 2 ^ w
  toNat_inj : ∀ x y, toNat x = toNat y → x = y
  bits_ok : ∃ n : Usize, inst.bits = ok n ∧ n.val = w
  bytes_ok : ∃ n : Usize, inst.bytes = ok n ∧ n.val = w / 8
  zero_ok : ∃ z, inst.zero = ok z ∧ toNat z = 0
  one_ok : ∃ o, inst.one = ok o ∧ toNat o = 1
  /-- `Copy` types clone to themselves. -/
  clone_ok : ∀ x, inst.coremarkerCopyInst.cloneInst.clone x = ok x
  eq_ok : ∀ x y,
    inst.corecmpEqInst.partialEqInst.eq x y = ok (decide (toNat x = toNat y))
  ne_ok : ∀ x y,
    inst.corecmpEqInst.partialEqInst.ne x y = ok (!decide (toNat x = toNat y))
  not_ok : ∀ x, ∃ y, inst.coreopsbitNotInst.not x = ok y ∧
    toNat y = 2 ^ w - 1 - toNat x
  bitand_ok : ∀ x y, ∃ z, inst.coreopsbitBitAndInst.bitand x y = ok z ∧
    toNat z = toNat x &&& toNat y
  bitor_ok : ∀ x y, ∃ z, inst.coreopsbitBitOrInst.bitor x y = ok z ∧
    toNat z = toNat x ||| toNat y
  bitxor_ok : ∀ x y, ∃ z, inst.coreopsbitBitXorInst.bitxor x y = ok z ∧
    toNat z = toNat x ^^^ toNat y
  bitor_assign_ok : ∀ x y, ∃ z,
    inst.coreopsbitBitOrAssignInst.bitor_assign x y = ok z ∧
    toNat z = toNat x ||| toNat y
  /-- `x << n` for `n < w`; the result is truncated to `w` bits. -/
  shl_ok : ∀ x (n : Usize), n.val < w → ∃ y,
    inst.coreopsbitShlSelfUsizeSelfInst.shl x n = ok y ∧
    toNat y = (toNat x <<< n.val) % 2 ^ w
  /-- `x >> n` for `n < w` (logical shift). -/
  shr_ok : ∀ x (n : Usize), n.val < w → ∃ y,
    inst.coreopsbitShrSelfUsizeSelfInst.shr x n = ok y ∧
    toNat y = toNat x >>> n.val
  /-- `x - y` without underflow. -/
  sub_ok : ∀ x y, toNat y ≤ toNat x → ∃ z,
    inst.coreopsarithSubInst.sub x y = ok z ∧ toNat z = toNat x - toNat y
  /-- `B::from(byte)`: zero extension. -/
  from_byte_ok : ∀ b : U8, ∃ y, inst.from_byte b = ok y ∧ toNat y = b.val
  count_ones_ok : ∀ x, ∃ n : Usize, inst.count_ones x = ok n ∧
    n.val = popcount w (toNat x)
  count_zeros_ok : ∀ x, ∃ n : Usize, inst.count_zeros x = ok n ∧
    n.val = w - popcount w (toNat x)

/-! ## Abstract model and representation invariant -/

section Model
variable {B : Type u} {inst : BitBlock B}

/-- Unsigned value of block `j` of a storage list (`0` past the end). -/
def blockVal (L : LawfulBlock inst) (s : List B) (j : Nat) : Nat :=
  match s[j]? with
  | some b => L.toNat b
  | none => 0

/-- Bit `i` of a storage list: bit `i % w` (least significant first) of block `i / w`. -/
def bitAt (L : LawfulBlock inst) (s : List B) (i : Nat) : Bool :=
  (blockVal L s (i / L.w)).testBit (i % L.w)

/-- The sequence of bits denoted by a `BitVec`: its first `nbits` storage bits. -/
def model (L : LawfulBlock inst) (v : BitVec B) : List Bool :=
  (List.range v.nbits.val).map (bitAt L v.storage.val)

/-- `ceil (n / w)`: the number of `w`-bit blocks needed for `n` bits. -/
def blocksFor (w n : Nat) : Nat := (n + w - 1) / w

/-- Representation invariant (crate comments (2) and (3)): the storage has
    exactly `ceil (nbits / w)` blocks, and every storage bit at a position
    `≥ nbits` is zero.  The second clause says block `j` has no bit at or above
    in-block position `nbits - j * w` (vacuous for full blocks). -/
def Valid (L : LawfulBlock inst) (v : BitVec B) : Prop :=
  v.storage.val.length = blocksFor L.w v.nbits.val ∧
  ∀ (j : Nat) (hj : j < v.storage.val.length),
    L.toNat (v.storage.val[j]) < 2 ^ (v.nbits.val - j * L.w)

/-- An `IntoIter` is well formed when its bit vector is `Valid` and its range
    end lies within the vector (the range start may exceed the end; such a
    range is empty). -/
def IntoIterValid (L : LawfulBlock inst) (it : IntoIter B) : Prop :=
  Valid L it.bit_vec ∧ it.range.«end».val ≤ it.bit_vec.nbits.val

/-- Bits still to be yielded by an `IntoIter`: `model[start .. end)`. -/
def intoIterRemaining (L : LawfulBlock inst) (it : IntoIter B) : List Bool :=
  ((model L it.bit_vec).take it.range.«end».val).drop it.range.start.val

end Model

/-- Spec-side sequential threading of an `FnMut(usize) -> bool` closure over a
    list of indices: calls `call_mut` on each index in order, threading the
    closure state, and propagates the first failure/divergence. -/
def threadCalls {F : Type v} (fm : core.ops.function.FnMut F Usize Bool) :
    List Usize → F → Result (List Bool × F)
  | [], f => ok ([], f)
  | i :: is, f => do
    let (b, f1) ← fm.call_mut f i
    let (bs, f2) ← threadCalls fm is f1
    ok (b :: bs, f2)

/-- Drain an `IntoIter` from the front with at most `fuel` calls of `next`,
    collecting the yielded bits and stopping at the first `None`. -/
def drainNext {B : Type u} (inst : BitBlock B) : Nat → IntoIter B → Result (List Bool)
  | 0, _ => ok []
  | n + 1, it => do
    let (o, it') ← IntoIter.Insts.CoreIterTraitsIteratorIteratorBool.next inst it
    match o with
    | none => ok []
    | some b => do
      let bs ← drainNext inst n it'
      ok (b :: bs)

/-! ## Contracts (default profile) -/

/-- `BitVec::new_general`: an empty, valid bit vector. -/
def new_general_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst),
    ∃ v, BitVec.new_general inst = ok v ∧ Valid L v ∧ model L v = []

/-- `<BitVec as Default>::default`: an empty, valid bit vector. -/
def default_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst),
    ∃ v, BitVec.Insts.CoreDefaultDefault.default inst = ok v ∧
      Valid L v ∧ model L v = []

/-- `BitVec::with_capacity_general`: contents only (capacity is not modelled):
    an empty, valid bit vector for every requested capacity. -/
def with_capacity_general_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (capacity : Usize),
    ∃ v, BitVec.with_capacity_general inst capacity = ok v ∧
      Valid L v ∧ model L v = []

/-- `BitVec::from_elem_general(len, bit)`: `len` copies of `bit`. -/
def from_elem_general_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (len : Usize) (bit : Bool),
    ∃ v, BitVec.from_elem_general inst len bit = ok v ∧
      Valid L v ∧ model L v = List.replicate len.val bit

/-- `BitVec::from_fn_general(len, f)`: bit `i` is the result of the `i`-th call
    `f(i)`, the calls being made for `i = 0, 1, …, len - 1` in order with the
    closure state threaded through.  The outcome (success, failure, divergence)
    is exactly that of this call sequence. -/
def from_fn_general_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst)
    {F : Type v} (fm : core.ops.function.FnMut F Usize Bool)
    (len : Usize) (f : F) (idx : List Usize),
    idx.map (fun i => i.val) = List.range len.val →
    (∀ (bs : List Bool) (f' : F), threadCalls fm idx f = ok (bs, f') →
      ∃ v, BitVec.from_fn_general inst fm len f = ok v ∧ Valid L v ∧ model L v = bs) ∧
    (∀ e : Error, threadCalls fm idx f = fail e →
      BitVec.from_fn_general inst fm len f = fail e) ∧
    (threadCalls fm idx f = div → BitVec.from_fn_general inst fm len f = div)

/-- `BitVec::blocks`: an iterator positioned at the start of the storage blocks. -/
def blocks_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst) (v : BitVec B),
    ∃ it, BitVec.blocks inst v = ok it ∧
      it.iter.slice.val = v.storage.val ∧ it.iter.i = 0

/-- `BitVec::storage`: the raw block storage. -/
def storage_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst) (v : BitVec B),
    ∃ s, BitVec.impl.storage inst v = ok s ∧ s.val = v.storage.val

/-- `BitVec::get(i)`: `Some(bit i)` if `i < len`, `None` otherwise. -/
def get_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (i : Usize),
    Valid L v → BitVec.get inst v i = ok (model L v)[i.val]?

/-- `unsafe BitVec::get_unchecked(i)` under its safety precondition `i < len`. -/
def get_unchecked_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (i : Usize),
    Valid L v → i.val < v.nbits.val →
    ∃ b, BitVec.get_unchecked inst v i = ok b ∧ (model L v)[i.val]? = some b

/-- `BitVec::set(i, x)` for `i < len`: replaces bit `i` by `x`. -/
def set_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst)
    (v : BitVec B) (i : Usize) (x : Bool),
    Valid L v → i.val < v.nbits.val →
    ∃ v', BitVec.set inst v i x = ok v' ∧ Valid L v' ∧
      model L v' = (model L v).set i.val x

/-- `BitVec::set(i, x)` panics ("index out of bounds") when `i >= len`. -/
def set_panic_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst)
    (v : BitVec B) (i : Usize) (x : Bool),
    v.nbits.val ≤ i.val → BitVec.set inst v i x = fail Error.panic

/-- `BitVec::len`: the number of bits. -/
def len_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    ∃ n, BitVec.len inst v = ok n ∧ n.val = (model L v).length

/-- `BitVec::is_empty`: whether there are no bits. -/
def is_empty_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    BitVec.is_empty inst v = ok (model L v).isEmpty

/-- `BitVec::push(b)`: appends `b`, provided the new length is representable. -/
def push_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (b : Bool),
    Valid L v → v.nbits.val + 1 ≤ Usize.max →
    ∃ v', BitVec.push inst v b = ok v' ∧ Valid L v' ∧ model L v' = model L v ++ [b]

/-- `BitVec::push(b)` panics ("Capacity overflow") when `len == usize::MAX`. -/
def push_overflow_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst) (v : BitVec B) (b : Bool),
    v.nbits.val = Usize.max → BitVec.push inst v b = fail Error.panic

/-- `<BitVec as Index<usize>>::index(i)`: bit `i`, panicking ("index out of
    bounds") when `i >= len`. -/
def index_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (i : Usize),
    Valid L v →
    BitVec.Insts.CoreOpsIndexIndexUsizeBool.index inst v i =
      match (model L v)[i.val]? with
      | some b => ok b
      | none => fail Error.panic

/-- `<BitVec as Clone>::clone`: an equal value (hence same model and validity). -/
def clone_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst) (v : BitVec B),
    BitVec.Insts.CoreCloneClone.clone inst v = ok v

/-- `<BitVec as IntoIterator>::into_iter`: an owning iterator over all bits. -/
def into_iter_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ it, BitVec.Insts.CoreIterTraitsCollectIntoIteratorBoolIntoIter.into_iter inst v = ok it ∧
      it.bit_vec = v ∧ IntoIterValid L it ∧ intoIterRemaining L it = model L v

/-- `<IntoIter as Iterator>::next`: yields the first remaining bit, or `None`
    when exhausted. -/
def into_iter_next_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (it : IntoIter B),
    IntoIterValid L it →
    ∃ r it', IntoIter.Insts.CoreIterTraitsIteratorIteratorBool.next inst it = ok (r, it') ∧
      it'.bit_vec = it.bit_vec ∧ IntoIterValid L it' ∧
      r = (intoIterRemaining L it).head? ∧
      intoIterRemaining L it' = (intoIterRemaining L it).tail

/-- `<IntoIter as DoubleEndedIterator>::next_back`: yields the last remaining
    bit, or `None` when exhausted. -/
def into_iter_next_back_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (it : IntoIter B),
    IntoIterValid L it →
    ∃ r it',
      IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorBool.next_back inst it =
        ok (r, it') ∧
      it'.bit_vec = it.bit_vec ∧ IntoIterValid L it' ∧
      r = (intoIterRemaining L it).getLast? ∧
      intoIterRemaining L it' = (intoIterRemaining L it).dropLast

/-- End-to-end: `into_iter` followed by `len + 1` calls of `next` yields exactly
    the bits of the vector, then `None`. -/
def into_iter_drain_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ it, BitVec.Insts.CoreIterTraitsCollectIntoIteratorBoolIntoIter.into_iter inst v = ok it ∧
      drainNext inst (v.nbits.val + 1) it = ok (model L v)

end bit_vec.Spec
