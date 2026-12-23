import Proofs.Basic

/-!
# Satisfiability of the `LawfulBlock` premise

A model `BitBlock` instance on Aeneas `U8` values, built from bit-vector
operations, satisfies `LawfulBlock`.  This rules out vacuity of the contracts:
the premise is consistent.  The instance is a Lean model, not the crate's
extracted `impl BitBlock for u8` (which cannot be extracted without axioms).
-/

open Aeneas Aeneas.Std Result

namespace bit_vec.Proofs
open bit_vec.Spec

/-- Number of set bits among the 8 low bits, as a `Usize`. -/
def u8Popcount (x : U8) : Usize := ⟨BitVec.ofNat _ (popcount 8 x.val)⟩

def u8Block : BitBlock U8 := {
  coremarkerCopyInst := core.marker.CopyU8
  coreopsarithAddInst := { add := fun x _ => ok x }
  coreopsarithSubInst := { sub := fun x y => ok ⟨x.bv - y.bv⟩ }
  coreopsbitShlSelfUsizeSelfInst := { shl := fun x n => ok ⟨x.bv <<< n.val⟩ }
  coreopsbitShrSelfUsizeSelfInst := { shr := fun x n => ok ⟨x.bv >>> n.val⟩ }
  coreopsbitNotInst := { not := fun x => ok ⟨~~~ x.bv⟩ }
  coreopsbitBitAndInst := { bitand := fun x y => ok ⟨x.bv &&& y.bv⟩ }
  coreopsbitBitOrInst := { bitor := fun x y => ok ⟨x.bv ||| y.bv⟩ }
  coreopsbitBitXorInst := { bitxor := fun x y => ok ⟨x.bv ^^^ y.bv⟩ }
  coreopsarithRemInst := { rem := fun x _ => ok x }
  coreopsbitBitOrAssignInst := { bitor_assign := fun x y => ok ⟨x.bv ||| y.bv⟩ }
  corecmpEqInst := { partialEqInst := { eq := fun x y => ok (decide (x.val = y.val)),
                                         ne := fun x y => ok (!decide (x.val = y.val)) } }
  corecmpOrdInst := core.cmp.OrdU8
  corehashHashInst := { hash := fun _ _ h => ok h }
  bits := ok 8#usize
  bytes := ok 1#usize
  from_byte := fun b => ok b
  count_ones := fun x => ok (u8Popcount x)
  count_zeros := fun x => ok ⟨BitVec.ofNat _ (8 - popcount 8 x.val)⟩
  zero := ok 0#u8
  one := ok 1#u8
}

theorem popcount_le (n : Nat) : popcount 8 n ≤ 8 := by
  unfold popcount
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem usize_ofNat_val (n : Nat) (h : n ≤ 8) :
    (⟨BitVec.ofNat _ n⟩ : Usize).val = n := by
  have : n < 2 ^ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h1 | h1 <;>
      simp [UScalarTy.numBits, h1] <;> omega
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]

/-- The `LawfulBlock` premise is satisfiable. -/
theorem lawfulBlock_satisfiable : Nonempty (LawfulBlock u8Block) := by
  refine ⟨{
    w := 8
    toNat := fun x => x.val
    w_cases := by simp
    toNat_lt := fun x => by have := x.hBounds; simpa using this
    toNat_inj := fun x y h => UScalar.eq_of_val_eq h
    bits_ok := ⟨8#usize, rfl, by simp⟩
    bytes_ok := ⟨1#usize, rfl, by simp⟩
    zero_ok := ⟨0#u8, rfl, by simp⟩
    one_ok := ⟨1#u8, rfl, by simp⟩
    clone_ok := fun x => rfl
    eq_ok := fun x y => rfl
    ne_ok := fun x y => rfl
    not_ok := fun x => ⟨_, rfl, ?_⟩
    bitand_ok := fun x y => ⟨_, rfl, ?_⟩
    bitor_ok := fun x y => ⟨_, rfl, ?_⟩
    bitxor_ok := fun x y => ⟨_, rfl, ?_⟩
    bitor_assign_ok := fun x y => ⟨_, rfl, ?_⟩
    shl_ok := fun x n h => ⟨_, rfl, ?_⟩
    shr_ok := fun x n h => ⟨_, rfl, ?_⟩
    sub_ok := fun x y h => ⟨_, rfl, ?_⟩
    from_byte_ok := fun b => ⟨b, rfl, rfl⟩
    count_ones_ok := fun x => ⟨_, rfl, usize_ofNat_val _ (popcount_le _)⟩
    count_zeros_ok := fun x => ⟨_, rfl, usize_ofNat_val _ (by omega)⟩
  }⟩
  · show (~~~x.bv).toNat = 2 ^ 8 - 1 - x.bv.toNat
    rw [BitVec.toNat_not]
  · exact BitVec.toNat_and _ _
  · exact BitVec.toNat_or _ _
  · exact BitVec.toNat_xor _ _
  · exact BitVec.toNat_or _ _
  · exact BitVec.toNat_shiftLeft
  · exact BitVec.toNat_ushiftRight _ _
  · show (x.bv - y.bv).toNat = x.bv.toNat - y.bv.toNat
    rw [BitVec.toNat_sub]
    have hx := x.bv.isLt
    have hy : y.bv.toNat ≤ x.bv.toNat := h
    change (2 ^ 8 - y.bv.toNat + x.bv.toNat) % 2 ^ 8 = x.bv.toNat - y.bv.toNat
    change x.bv.toNat < 2 ^ 8 at hx
    omega

end bit_vec.Proofs
