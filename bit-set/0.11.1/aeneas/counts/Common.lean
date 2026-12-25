import Model
open Aeneas Aeneas.Std Result bit_set
namespace CountProofs
variable {t : UScalarTy}

-- Word model and non-vacuity dictionary from default/Proofs/Words.lean.
def zero (t : UScalarTy) : UScalar t := ⟨0⟩
def one (t : UScalarTy) : UScalar t := ⟨1⟩
def atBit (st : List (UScalar t)) (i : Nat) : Bool :=
  match st[i / t.numBits]? with
  | some b => b.val.testBit (i % t.numBits)
  | none => false

def blocks (n w : Nat) := (n + (w-1)) / w

structure Valid (s : set.BitSet (UScalar t)) : Prop where
  len : s.bit_vec.storage.val.length = blocks s.bit_vec.nbits.val t.numBits
  tail : ∀ i, s.bit_vec.nbits.val ≤ i → atBit s.bit_vec.storage.val i = false

def members (s : set.BitSet (UScalar t)) : Finset Nat :=
  (Finset.range s.bit_vec.nbits.val).filter (fun i => atBit s.bit_vec.storage.val i = true)

@[simp] theorem zero_val : (zero t).val = 0 := by cases t <;> rfl

/-- A model dictionary for non-vacuity only. No claims about unused methods
    such as hashing are required for the contracts. -/
def dictionary (t : UScalarTy) (w : Usize) : bit_vec.BitBlock (UScalar t) := {
  coremarkerCopyInst := BuiltinCopy (UScalar t)
  coreopsarithAddInst := { add := fun x y => x + y }
  coreopsarithSubInst := { sub := fun x y => x - y }
  coreopsbitShlSelfUsizeSelfInst := { shl := fun x n => x <<< n }
  coreopsbitShrSelfUsizeSelfInst := { shr := fun x n => x >>> n }
  coreopsbitNotInst := { not := fun x => ok (~~~x) }
  coreopsbitBitAndInst := { bitand := fun x y => ok (x &&& y) }
  coreopsbitBitOrInst := { bitor := fun x y => ok (x ||| y) }
  coreopsbitBitXorInst := { bitxor := fun x y => ok (x ^^^ y) }
  coreopsarithRemInst := { rem := fun x y => x % y }
  coreopsbitBitOrAssignInst := { bitor_assign := fun x y => ok (x ||| y) }
  corecmpEqInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) } }
  corecmpOrdInst := {
    eqInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) } }
    partialOrdInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) },
                        partial_cmp := fun x y => ok (some (compare x.val y.val)) }
    cmp := fun x y => ok (compare x.val y.val) }
  corehashHashInst := { hash := fun _ _ h => ok h }
  bits := ok w
  bytes := ok (UScalar.mk (ty := .Usize) (BitVec.ofNat _ (w.val / 8)))
  from_byte := fun b => ok (UScalar.cast t b)
  count_ones := fun x => ok ⟨BitVec.ofNat _ ((List.range t.numBits).filter (fun i => x.val.testBit i)).length⟩
  count_zeros := fun x => ok ⟨BitVec.ofNat _ ((List.range t.numBits).filter (fun i => (~~~x).val.testBit i)).length⟩
  zero := ok (zero t)
  one := ok (one t)
}

def pop (b : UScalar t) := ((List.range t.numBits).filter (fun i => b.val.testBit i)).length

structure Laws (I : bit_vec.BitBlock (UScalar t)) : Prop where
  clone : ∀ x, I.coremarkerCopyInst.cloneInst.clone x = ok x
  zero_op : I.zero = ok (zero t)
  eq : ∀ x y, I.corecmpEqInst.partialEqInst.eq x y = ok (decide (x = y))
  count : ∀ x, ∃ c, I.count_ones x = ok c ∧ c.val = pop x

theorem laws_exist (t : UScalarTy) : ∃ I : bit_vec.BitBlock (UScalar t), Laws I := by
  have hu : 128 < 2 ^ UScalarTy.Usize.numBits := by
    have := UScalarTy.Usize_numBits_eq
    rcases System.Platform.numBits_eq with h | h <;> simp_all
  have ht : t.numBits ≤ 128 := by
    cases t <;> try decide
    have := UScalarTy.Usize_numBits_eq
    rcases System.Platform.numBits_eq with h | h <;> simp_all
  refine ⟨dictionary t ⟨BitVec.ofNat _ t.numBits⟩, fun _ => rfl, rfl, fun _ _ => rfl, ?_⟩
  intro x
  refine ⟨_, rfl, ?_⟩
  have hp : pop x ≤ t.numBits := (List.length_filter_le _ _).trans (by simp)
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (hp.trans ht) hu)

theorem lawful {I : bit_vec.BitBlock U32} (h : BitSetModel.LawfulU32 I) : Laws I :=
  ⟨h.clone, h.zero, h.eq, h.count_ones⟩

theorem bit32 (xs : List U32) (i : Nat) : atBit xs i = BitSetModel.bitAt xs i := by
  unfold atBit BitSetModel.bitAt
  rw [show UScalarTy.U32.numBits = 32 from rfl]
  cases xs[i / 32]? <;> rfl

theorem valid32 {s : set.BitSet U32} (hv : BitSetModel.Valid s) : Valid s :=
  ⟨hv.len, fun i hi => by rw [bit32]; exact hv.tail i hi⟩

theorem members32 (s : set.BitSet U32) : members s = BitSetModel.elems s := by
  ext i
  simp [members, BitSetModel.elems, BitSetModel.elemsBV, bit32]

end CountProofs
