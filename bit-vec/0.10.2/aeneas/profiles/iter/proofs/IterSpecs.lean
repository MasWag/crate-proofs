import BitVecIter

/-!
# Contracts for bit-vec 0.10.2, `iter` profile

Specification-design artefact (see `../../default/specification.md`, section
"iter profile").  The `iter` profile is a separate Lean package whose generated
`bit_vec.*` types are distinct constants from those of the `default` profile, so
the block premise, the abstract model and the representation invariant are
duplicated here verbatim (same definitions, same meaning).  This file only
*states* contracts; it contains no theorems, proofs, `sorry` or axioms.

Every contract is quantified over an arbitrary `BitBlock` instance `inst` with a
`LawfulBlock inst` witness: the trusted premise that the instance behaves like
`w`-bit unsigned integers.  The concrete primitive instances were not extracted.
-/

open Aeneas Aeneas.Std Result

namespace bit_vec.Spec

universe u

/-! ## Block premise (duplicate of the default profile) -/

/-- Number of one bits among the low `w` bits of `n`. -/
def popcount (w n : Nat) : Nat :=
  ((List.range w).filter (fun k => n.testBit k)).length

/-- `LawfulBlock inst`: the generic `BitBlock` instance behaves like the Rust
    primitive unsigned integer type of width `w` (see the default profile). -/
structure LawfulBlock {B : Type u} (inst : BitBlock B) : Type u where
  w : Nat
  toNat : B → Nat
  w_cases : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64
  toNat_lt : ∀ x, toNat x < 2 ^ w
  toNat_inj : ∀ x y, toNat x = toNat y → x = y
  bits_ok : ∃ n : Usize, inst.bits = ok n ∧ n.val = w
  bytes_ok : ∃ n : Usize, inst.bytes = ok n ∧ n.val = w / 8
  zero_ok : ∃ z, inst.zero = ok z ∧ toNat z = 0
  one_ok : ∃ o, inst.one = ok o ∧ toNat o = 1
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
  shl_ok : ∀ x (n : Usize), n.val < w → ∃ y,
    inst.coreopsbitShlSelfUsizeSelfInst.shl x n = ok y ∧
    toNat y = (toNat x <<< n.val) % 2 ^ w
  shr_ok : ∀ x (n : Usize), n.val < w → ∃ y,
    inst.coreopsbitShrSelfUsizeSelfInst.shr x n = ok y ∧
    toNat y = toNat x >>> n.val
  sub_ok : ∀ x y, toNat y ≤ toNat x → ∃ z,
    inst.coreopsarithSubInst.sub x y = ok z ∧ toNat z = toNat x - toNat y
  from_byte_ok : ∀ b : U8, ∃ y, inst.from_byte b = ok y ∧ toNat y = b.val
  count_ones_ok : ∀ x, ∃ n : Usize, inst.count_ones x = ok n ∧
    n.val = popcount w (toNat x)
  count_zeros_ok : ∀ x, ∃ n : Usize, inst.count_zeros x = ok n ∧
    n.val = w - popcount w (toNat x)

/-! ## Abstract model and representation invariant (duplicate) -/

section Model
variable {B : Type u} {inst : BitBlock B}

def blockVal (L : LawfulBlock inst) (s : List B) (j : Nat) : Nat :=
  match s[j]? with
  | some b => L.toNat b
  | none => 0

def bitAt (L : LawfulBlock inst) (s : List B) (i : Nat) : Bool :=
  (blockVal L s (i / L.w)).testBit (i % L.w)

def model (L : LawfulBlock inst) (v : BitVec B) : List Bool :=
  (List.range v.nbits.val).map (bitAt L v.storage.val)

def blocksFor (w n : Nat) : Nat := (n + w - 1) / w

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

/-- Drain an `Iter` from the front with at most `fuel` calls of `next`. -/
def drainIter {B : Type u} (inst : BitBlock B) : Nat → Iter B → Result (List Bool)
  | 0, _ => ok []
  | n + 1, it => do
    let (o, it') ← Iter.Insts.CoreIterTraitsIteratorIteratorBool.next inst it
    match o with
    | none => ok []
    | some b => do
      let bs ← drainIter inst n it'
      ok (b :: bs)

/-! ## Contracts (iter profile) -/

/-- `BitVec::get(i)` (restated for this package's `BitVec`). -/
def get_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (i : Usize),
    Valid L v → BitVec.get inst v i = ok (model L v)[i.val]?

/-- `BitVec::len` (restated for this package's `BitVec`). -/
def len_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    ∃ n, BitVec.len inst v = ok n ∧ n.val = (model L v).length

/-- `BitVec::iter`: a borrowing iterator over all bits, in order. -/
def iter_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ it, BitVec.iter inst v = ok it ∧
      it.bit_vec = v ∧ IterValid L it ∧ iterRemaining L it = model L v

/-- `<Iter as Iterator>::next`: yields the first remaining bit, or `None`. -/
def iter_next_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (it : Iter B),
    IterValid L it →
    ∃ r it', Iter.Insts.CoreIterTraitsIteratorIteratorBool.next inst it = ok (r, it') ∧
      it'.bit_vec = it.bit_vec ∧ IterValid L it' ∧
      r = (iterRemaining L it).head? ∧
      iterRemaining L it' = (iterRemaining L it).tail

/-- `<Iter as DoubleEndedIterator>::next_back`: yields the last remaining bit,
    or `None`. -/
def iter_next_back_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (it : Iter B),
    IterValid L it →
    ∃ r it',
      Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorBool.next_back inst it =
        ok (r, it') ∧
      it'.bit_vec = it.bit_vec ∧ IterValid L it' ∧
      r = (iterRemaining L it).getLast? ∧
      iterRemaining L it' = (iterRemaining L it).dropLast

/-- End-to-end: `iter` followed by `len + 1` calls of `next` yields exactly the
    bits of the vector, then `None`. -/
def iter_drain_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B),
    Valid L v →
    ∃ it, BitVec.iter inst v = ok it ∧
      drainIter inst (v.nbits.val + 1) it = ok (model L v)

end bit_vec.Spec
