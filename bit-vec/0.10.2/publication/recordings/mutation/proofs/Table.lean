import Proofs.Simple
open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs

def reversed (b : U8) : U8 := ⟨b.bv.reverse⟩

def Filled (a : Array U8 256#usize) (n : Nat) : Prop :=
  ∀ b : U8, b.val < n → a.val[b.val]? = some (reversed b)

theorem table_spec : util.REVERSE_TABLE ⦃ a => Filled a 256 ⦄ := by
  unfold util.REVERSE_TABLE util.REVERSE_TABLE_loop
  apply loop.spec_decr_nat (fun (x : Array U8 256#usize × U8) => 256 - x.2.val)
    (fun x => Filled x.1 x.2.val)
  · rintro ⟨a,i⟩ h
    change Filled a i.val at h
    unfold util.REVERSE_TABLE_loop.body
    simp only [core.num.U8.reverse_bits, bind_ok, lift]
    have hi : (UScalar.cast .Usize i).val = i.val := by scalar_tac
    have ha : a.val.length = 256 := a.property
    have hb : i.val < 256 := by scalar_tac
    step as ⟨_,back,_,hback⟩
    have hnew : Filled (back (reversed i)) (i.val+1) := by
      intro b hlt
      rw [hback]
      rw [Array.set_val_eq]
      rw [hi, List.getElem?_set]
      by_cases he : b.val = i.val
      · have : b = i := by scalar_tac
        subst b
        simp [hb,ha]
      · simp [Ne.symm he, h b (by omega)]
    split
    · rename_i he
      apply (spec_ok _).mpr
      rw [show i.val + 1 = 256 by scalar_tac] at hnew
      exact hnew
    · step as ⟨j,hj⟩
      refine ⟨?_, by scalar_tac⟩
      simp only [hj]
      exact hnew
  · intro b hb; simp at hb

theorem reverse_bits_eq (byte : U8) :
    ∃ r : U8, util.reverse_bits byte = ok r ∧
      ∀ t, r.val.testBit t = (decide (t < 8) && byte.val.testBit (7 - t)) := by
  obtain ⟨a,ha,hf⟩ := spec_iff_exists.1 table_spec
  refine ⟨reversed byte, ?_, ?_⟩
  · unfold util.reverse_bits
    simp only [lift, ha, bind_ok]
    have hi : (UScalar.cast .Usize byte).val = byte.val := by scalar_tac
    have hb : byte.val < 256 := by scalar_tac
    have hl : a.val.length = 256 := a.property
    have hh := hf byte hb
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hh
    obtain ⟨x,hx,hv⟩ := spec_iff_exists.1 (Array.index_usize_spec a (UScalar.cast .Usize byte) (by scalar_tac))
    rw [hx,hv,← hh]; congr 2
  · intro t
    change byte.bv.reverse.toNat.testBit t = (_ && byte.bv.toNat.testBit _)
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
end bit_vec.Proofs
