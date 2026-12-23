import Model
open Aeneas Aeneas.Std Result
open BitSetModel bit_set

/-!
# `LawfulU32` is satisfiable

A concrete `BitBlock<u32>` instance built from the Aeneas `u32` operations
satisfies every law, so theorems quantified over lawful instances are not
vacuous. This module adds no assumption.
-/

namespace BitSetSat

def satInst : bit_vec.BitBlock U32 := {
  coremarkerCopyInst := BuiltinCopy U32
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
  bits := ok 32#usize
  bytes := ok 4#usize
  from_byte := fun b => ok (UScalar.cast .U32 b)
  count_ones := fun x => ok ⟨BitVec.ofNat _ (popcount x)⟩
  count_zeros := fun x => ok ⟨BitVec.ofNat _ (popcount (~~~x))⟩
  zero := ok 0#u32
  one := ok 1#u32
}

theorem satInst_lawful : LawfulU32 satInst := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro x
    refine ⟨_, rfl, ?_⟩
    have h : popcount x ≤ 32 := by
      unfold popcount
      exact (List.length_filter_le _ _).trans (by simp)
    have hu : (32 : Nat) < 2 ^ UScalarTy.Usize.numBits := by
      have := UScalarTy.Usize_numBits_eq; rcases System.Platform.numBits_eq with h' | h' <;> simp_all
    simp only [UScalar.val, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · intro b
    refine ⟨_, rfl, ?_⟩
    simp [UScalar.cast_val_eq]; scalar_tac

theorem lawfulU32_satisfiable : ∃ I : bit_vec.BitBlock U32, LawfulU32 I := ⟨satInst, satInst_lawful⟩

end BitSetSat
