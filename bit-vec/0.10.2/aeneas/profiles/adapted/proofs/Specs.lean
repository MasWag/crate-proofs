import BitVecAdapted

/-!
# Contracts for bit-vec 0.10.2, `adapted` profile

Specification-design artefact (see `../specification.md`).  The contracts state
the RELEASE behaviour documented there, but are phrased over the Aeneas model
`BitVecAdapted.lean` of the add-only `*_adapted` rewrites
(`.work/adapted/src/adapted.rs`).  The adapted-to-release correspondence is
argued in `adapted.rs` and tested by `tests/differential.rs`; it is not formal.
This file only *states* contracts; it contains no theorems, proofs, `sorry` or
axioms.

`popcount`, `LawfulBlock`, `blockVal`, `bitAt`, `model`, `blocksFor` and `Valid`
are copied verbatim from `../../default/proofs/Specs.lean`; `IterValid` and
`iterRemaining` verbatim from `../../iter/proofs/Specs.lean`.  The generated
`bit_vec.*` types of this package are distinct constants from those packages.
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


/-- A borrowing `Iter` is well formed when the borrowed bit vector is `Valid`
    and the range end lies within it (a range whose start exceeds its end is
    simply empty). -/
def IterValid (L : LawfulBlock inst) (it : Iter B) : Prop :=
  Valid L it.bit_vec ∧ it.range.«end».val ≤ it.bit_vec.nbits.val

/-- Bits still to be yielded by an `Iter`: `model[start .. end)`. -/
def iterRemaining (L : LawfulBlock inst) (it : Iter B) : List Bool :=
  ((model L it.bit_vec).take it.range.«end».val).drop it.range.start.val

end Model

/-! ## Additional spec-side helpers (adapted profile) -/

/-- The eight bits of a byte value, most significant first (the documented
    `from_bytes` / `to_bytes` bit order). -/
def byteBits (b : Nat) : List Bool :=
  (List.range 8).map (fun k => b.testBit (7 - k))

/-- Lexicographic comparison of bit sequences with `false < true`; a proper
    prefix is smaller (the order of `Vec<bool>`). -/
def lexCmp : List Bool → List Bool → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: s, b :: t => if a = b then lexCmp s t else (if a then .gt else .lt)

/-- Blocks not yet yielded by a `Blocks` iterator (front-index slice iterator). -/
def blocksRemaining {B : Type u} (it : Blocks B) : List B :=
  it.iter.slice.val.drop it.iter.i

/-- Shape shared by the seven binary block operations: for equal lengths,
    `self` becomes the pointwise `op` of both models and the returned flag is
    "`self` changed"; for different lengths the call fails (documented panic). -/
def BinopContract
    (f : (B : Type u) → BitBlock B → BitVec B → BitVec B → Result (Bool × BitVec B))
    (op : Bool → Bool → Bool) : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v o : BitVec B),
    Valid L v → Valid L o →
    (v.nbits = o.nbits →
      ∃ changed v', f B inst v o = ok (changed, v') ∧ Valid L v' ∧
        model L v' = List.zipWith op (model L v) (model L o) ∧
        changed = decide (model L v' ≠ model L v)) ∧
    (v.nbits ≠ o.nbits → ∃ e, f B inst v o = fail e)

/-- Spec-side sequential threading of an `FnMut(usize) -> bool` closure over a
    list of indices (copy of the default profile's `threadCalls`). -/
def threadCalls {F : Type v} (fm : core.ops.function.FnMut F Usize Bool) :
    List Usize → F → Result (List Bool × F)
  | [], f => ok ([], f)
  | i :: is, f => do
    let (b, f1) ← fm.call_mut f i
    let (bs, f2) ← threadCalls fm is f1
    ok (b :: bs, f2)

/-! ## Contracts (adapted profile) -/

/-- `set(i, x)` (adapted: panic message removed) for `i < len`: replaces bit `i`. -/
def set_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst)
    (v : BitVec B) (i : Usize) (x : Bool),
    Valid L v → i.val < v.nbits.val →
    ∃ v', adapted.BitVec.set_adapted inst v i x = ok v' ∧ Valid L v' ∧
      model L v' = (model L v).set i.val x

/-- `set(i, x)` panics when `i >= len` (adapted: plain `assert!`). -/
def set_panic_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst)
    (v : BitVec B) (i : Usize) (x : Bool),
    v.nbits.val ≤ i.val → ∃ e, adapted.BitVec.set_adapted inst v i x = fail e

/-- `push(b)` (adapted: calls `set_adapted`): appends `b`. -/
def push_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (b : Bool),
    Valid L v → v.nbits.val + 1 ≤ Usize.max →
    ∃ v', adapted.BitVec.push_adapted inst v b = ok v' ∧ Valid L v' ∧
      model L v' = model L v ++ [b]

/-- `push(b)` panics ("Capacity overflow") when `len == usize::MAX`. -/
def push_overflow_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst) (v : BitVec B) (b : Bool),
    v.nbits.val = Usize.max → adapted.BitVec.push_adapted inst v b = fail Error.panic

/-- `from_fn_general(len, f)` (adapted: calls `set_adapted`): bit `i` is the
    `i`-th result of calling `f` on `0, 1, …, len - 1` in order, threading the
    closure state; failure and divergence of the calls are propagated. -/
def from_fn_general_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst)
    {F : Type v} (fm : core.ops.function.FnMut F Usize Bool)
    (len : Usize) (f : F) (idx : List Usize),
    idx.map (fun i => i.val) = List.range len.val →
    (∀ (bs : List Bool) (f' : F), threadCalls fm idx f = ok (bs, f') →
      ∃ v, adapted.BitVec.from_fn_general_adapted inst fm len f = ok v ∧
        Valid L v ∧ model L v = bs) ∧
    (∀ e : Error, threadCalls fm idx f = fail e →
      adapted.BitVec.from_fn_general_adapted inst fm len f = fail e) ∧
    (threadCalls fm idx f = div →
      adapted.BitVec.from_fn_general_adapted inst fm len f = div)

/-- `util::reverse_bits` (= `u8::reverse_bits`): bit `k` of the result is bit
    `7 - k` of the input. -/
def reverse_bits_adapted_contract : Prop :=
  ∀ b : U8, ∃ r : U8, adapted.reverse_bits_adapted b = ok r ∧
    ∀ k, k < 8 → r.val.testBit k = b.val.testBit (7 - k)

/-- `from_bytes_general`: each byte becomes eight bits, most significant first;
    panics ("capacity overflow") when `8 * bytes.len()` overflows `usize`. -/
def from_bytes_general_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (bytes : Slice U8),
    (bytes.val.length * 8 ≤ Usize.max →
      ∃ v, adapted.BitVec.from_bytes_general_adapted inst bytes = ok v ∧ Valid L v ∧
        model L v = bytes.val.flatMap (fun b => byteBits b.val)) ∧
    (Usize.max < bytes.val.length * 8 →
      ∃ e, adapted.BitVec.from_bytes_general_adapted inst bytes = fail e)

/-- `truncate(len)`: keeps the first `len` bits (no effect if `len >= len()`). -/
def truncate_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (len : Usize),
    Valid L v →
    ∃ v', adapted.BitVec.truncate_adapted inst v len = ok v' ∧ Valid L v' ∧
      model L v' = (model L v).take len.val

/-- `remove_all()`: removes all bits (no premise on the input). -/
def remove_all_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    ∃ v', adapted.BitVec.remove_all_adapted inst v = ok v' ∧ Valid L v' ∧
      model L v' = []

/-- `clear()` (deprecated): sets every bit to `false` and KEEPS the length
    (implemented behaviour = `fill(false)`; see specification). -/
def clear_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ v', adapted.BitVec.clear_adapted inst v = ok v' ∧ Valid L v' ∧
      model L v' = List.replicate v.nbits.val false

/-- `fill(bit)`: every bit becomes `bit`. -/
def fill_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (bit : Bool),
    Valid L v →
    ∃ v', adapted.BitVec.fill_adapted inst v bit = ok v' ∧ Valid L v' ∧
      model L v' = List.replicate v.nbits.val bit

/-- `set_all()` (deprecated): every bit becomes `true`. -/
def set_all_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ v', adapted.BitVec.set_all_adapted inst v = ok v' ∧ Valid L v' ∧
      model L v' = List.replicate v.nbits.val true

/-- `negate()`: flips every bit. -/
def negate_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ v', adapted.BitVec.negate_adapted inst v = ok v' ∧ Valid L v' ∧
      model L v' = (model L v).map not

/-- `grow(n, value)`: appends `n` copies of `value`; panics ("capacity
    overflow") when the new length overflows `usize`. -/
def grow_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst)
    (v : BitVec B) (n : Usize) (value : Bool),
    (Valid L v → v.nbits.val + n.val ≤ Usize.max →
      ∃ v', adapted.BitVec.grow_adapted inst v n value = ok v' ∧ Valid L v' ∧
        model L v' = model L v ++ List.replicate n.val value) ∧
    (Usize.max < v.nbits.val + n.val →
      ∃ e, adapted.BitVec.grow_adapted inst v n value = fail e)

/-- `pop()`: removes and returns the last bit; `None` (and no change) when empty. -/
def pop_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ r v', adapted.BitVec.pop_adapted inst v = ok (r, v') ∧ Valid L v' ∧
      r = (model L v).getLast? ∧ model L v' = (model L v).dropLast

/-- `insert(at, bit)`: inserts `bit` at index `at`, shifting later bits; panics
    when `at > len`.  Size premise: the new length must be representable. -/
def insert_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst)
    (v : BitVec B) (at_ : Usize) (bit : Bool),
    (Valid L v → at_.val ≤ v.nbits.val → v.nbits.val + 1 ≤ Usize.max →
      ∃ v', adapted.BitVec.insert_adapted inst v at_ bit = ok v' ∧ Valid L v' ∧
        model L v' = (model L v).insertIdx at_.val bit) ∧
    (v.nbits.val < at_.val →
      ∃ e, adapted.BitVec.insert_adapted inst v at_ bit = fail e)

/-- `insert(at, bit)` at the maximal length (undocumented, specification §3):
    when `at ≤ len = usize::MAX` the length increment overflows and the call
    fails (Addendum 4). -/
def insert_overflow_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst)
    (v : BitVec B) (at_ : Usize) (bit : Bool),
    at_.val ≤ v.nbits.val → v.nbits.val = Usize.max →
      ∃ e, adapted.BitVec.insert_adapted inst v at_ bit = fail e

/-- `remove(at)`: removes and returns bit `at`, shifting later bits; panics when
    `at >= len`. -/
def remove_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (at_ : Usize),
    (Valid L v → at_.val < v.nbits.val →
      ∃ b v', adapted.BitVec.remove_adapted inst v at_ = ok (b, v') ∧
        (model L v)[at_.val]? = some b ∧ Valid L v' ∧
        model L v' = (model L v).eraseIdx at_.val) ∧
    (v.nbits.val ≤ at_.val →
      ∃ e, adapted.BitVec.remove_adapted inst v at_ = fail e)

/-- `append(other)`: moves all bits of `other` onto the end of `self`, leaving
    `other` empty.  Result is `(self', other')`.  Size premise: the combined
    length must be representable (otherwise the debug model fails; undocumented). -/
def append_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v o : BitVec B),
    Valid L v → Valid L o →
    (v.nbits.val + o.nbits.val ≤ Usize.max →
      ∃ v' o', adapted.BitVec.append_adapted inst v o = ok (v', o') ∧
        Valid L v' ∧ Valid L o' ∧
        model L v' = model L v ++ model L o ∧ model L o' = []) ∧
    (Usize.max < v.nbits.val + o.nbits.val →
      ∃ e, adapted.BitVec.append_adapted inst v o = fail e)

/-- `split_off(at)`: `self` keeps the first `at` bits, the returned vector holds
    the rest.  Result is `(returned, self')`.  Panics when `at > len`. -/
def split_off_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (at_ : Usize),
    (Valid L v → at_.val ≤ v.nbits.val →
      ∃ r v', adapted.BitVec.split_off_adapted inst v at_ = ok (r, v') ∧
        Valid L r ∧ Valid L v' ∧
        model L v' = (model L v).take at_.val ∧ model L r = (model L v).drop at_.val) ∧
    (v.nbits.val < at_.val →
      ∃ e, adapted.BitVec.split_off_adapted inst v at_ = fail e)

/-- `all()`: `true` iff every bit is `1` (vacuously `true` when empty). -/
def all_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v → adapted.BitVec.all_adapted inst v = ok ((model L v).all id)

/-- `none()`: `true` iff every bit is `0`. -/
def none_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v → adapted.BitVec.none_adapted inst v = ok (!(model L v).any id)

/-- `any()`: `true` iff some bit is `1`. -/
def any_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v → adapted.BitVec.any_adapted inst v = ok ((model L v).any id)

/-- `count_ones()`: the number of `1` bits (as `u64`). -/
def count_ones_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ c : U64, adapted.BitVec.count_ones_adapted inst v = ok c ∧
      c.val = (model L v).count true

/-- `count_zeros()`: the number of `0` bits among the `len` bits (as `u64`).
    Size premise (spec change, Addendum 3): `len + w ≤ 2^64`.  The body sums
    per-block zero counts over the whole storage (`blocks * w` bits) in a
    `u64` before subtracting the padding, which overflows in the debug model
    when the vector is within one block of `2^64` bits. -/
def count_zeros_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v → v.nbits.val + L.w ≤ 2 ^ 64 →
    ∃ c : U64, adapted.BitVec.count_zeros_adapted inst v = ok c ∧
      c.val = (model L v).count false

/-- `eq_vec(bools)`: compares with a `bool` slice; panics on length mismatch. -/
def eq_vec_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (s : Slice Bool),
    (Valid L v → s.val.length = v.nbits.val →
      adapted.BitVec.eq_vec_adapted inst v s = ok (decide (model L v = s.val))) ∧
    (s.val.length ≠ v.nbits.val →
      ∃ e, adapted.BitVec.eq_vec_adapted inst v s = fail e)

/-- `to_bytes()`: `ceil(len / 8)` bytes, first bit = high-order bit of the first
    byte, trailing bits filled with `false`.  Size premise (spec change,
    Addendum 3): `len + 7 ≤ usize::MAX`; the body computes the bit offset
    `byte_idx * 8 + bit_idx` up to `len + 6`, which overflows in the debug
    model when `len` is within 7 of `usize::MAX`. -/
def to_bytes_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v → v.nbits.val + 7 ≤ Usize.max →
    ∃ bs, adapted.BitVec.to_bytes_adapted inst v = ok bs ∧
      bs.val.length = (v.nbits.val + 7) / 8 ∧
      bs.val.flatMap (fun b => byteBits b.val) =
        model L v ++ List.replicate ((8 - v.nbits.val % 8) % 8) false

/-- `or(other)`: pointwise `a || b`. -/
def or_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.or_adapted inst v o) (fun a b => a || b)

/-- `union(other)` (deprecated alias of `or`). -/
def union_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.union_adapted inst v o) (fun a b => a || b)

/-- `and(other)`: pointwise `a && b`. -/
def and_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.and_adapted inst v o) (fun a b => a && b)

/-- `intersect(other)` (deprecated alias of `and`). -/
def intersect_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.intersect_adapted inst v o)
    (fun a b => a && b)

/-- `difference(other)`: pointwise `a && !b`. -/
def difference_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.difference_adapted inst v o)
    (fun a b => a && !b)

/-- `xor(other)`: pointwise `a != b`. -/
def xor_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.xor_adapted inst v o) (fun a b => a ^^ b)

/-- `nand(other)`: pointwise `!(a && b)`. -/
def nand_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.nand_adapted inst v o)
    (fun a b => !(a && b))

/-- `nor(other)`: pointwise `!(a || b)`. -/
def nor_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.nor_adapted inst v o)
    (fun a b => !(a || b))

/-- `xnor(other)`: pointwise `a == b`. -/
def xnor_adapted_contract : Prop :=
  BinopContract (fun (_ : Type u) inst v o => adapted.BitVec.xnor_adapted inst v o)
    (fun a b => !(a ^^ b))

/-- `Clone::clone_from(source)`: `self` becomes a copy of `source`. -/
def clone_from_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v s : BitVec B),
    Valid L s →
    ∃ v', adapted.BitVec.clone_from_adapted inst v s = ok v' ∧ Valid L v' ∧
      model L v' = model L s

/-- `PartialEq::eq`: equality of the bit sequences. -/
def eq_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v o : BitVec B),
    Valid L v → Valid L o →
    adapted.BitVec.eq_adapted inst v o = ok (decide (model L v = model L o))

/-- `Ord::cmp`: lexicographic order of the bit sequences (`false < true`,
    proper prefix smaller). -/
def cmp_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v o : BitVec B),
    Valid L v → Valid L o →
    adapted.BitVec.cmp_adapted inst v o = ok (lexCmp (model L v) (model L o))

/-- `PartialOrd::partial_cmp`: `Some(cmp)`. -/
def partial_cmp_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v o : BitVec B),
    Valid L v → Valid L o →
    adapted.BitVec.partial_cmp_adapted inst v o = ok (some (lexCmp (model L v) (model L o)))

/-- `<Blocks as Iterator>::next`: yields the next storage block, or `None`. -/
def blocks_next_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst) (it : Blocks B),
    ∃ r it', adapted.Blocks.next_adapted inst it = ok (r, it') ∧
      r = (blocksRemaining it).head? ∧ blocksRemaining it' = (blocksRemaining it).tail

/-- `<Iter as Iterator>::nth(k)`: the `k`-th remaining bit (0-based), consuming
    it and everything before it; `None` and exhausted when `k >= remaining`. -/
def iter_nth_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (it : Iter B) (k : Usize),
    IterValid L it →
    ∃ r it', adapted.Iter.nth_adapted inst it k = ok (r, it') ∧
      it'.bit_vec = it.bit_vec ∧ IterValid L it' ∧
      r = (iterRemaining L it)[k.val]? ∧
      iterRemaining L it' = (iterRemaining L it).drop (k.val + 1)

/-- `<Iter as Iterator>::size_hint`: exact, `(n, Some(n))` with `n` remaining. -/
def iter_size_hint_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (it : Iter B),
    IterValid L it →
    ∃ n : Usize, adapted.Iter.size_hint_adapted inst it = ok (n, some n) ∧
      n.val = (iterRemaining L it).length

/-- `<Iter as Clone>::clone` (derived in release): an exact copy (same borrowed
    vector, same range). -/
def iter_clone_adapted_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (_L : LawfulBlock inst) (it : Iter B),
    adapted.Iter.clone_adapted inst it = ok it

end bit_vec.Spec
