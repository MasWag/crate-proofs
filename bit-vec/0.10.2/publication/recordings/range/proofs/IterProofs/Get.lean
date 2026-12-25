import IterProofs.Model

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem shl_one_toNat (n : Usize) (h : n.val < L.w) (y : B)
    (hy : L.toNat y = (L.toNat (oneB L) <<< n.val) % 2 ^ L.w) : L.toNat y = 2 ^ n.val := by
  rw [hy, toNat_oneB, Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]

theorem get_closure_eq (x : B) (b : Usize) (hb : b.val < L.w) :
    BitVec.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BBool.call_once inst b x =
      ok ((L.toNat x).testBit b.val) := by
  unfold BitVec.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BBool.call_once
  obtain ⟨y, hy, hyv⟩ := L.shl_ok (oneB L) b hb
  have hy2 := shl_one_toNat L b hb y hyv
  simp only [one_eq L, hy, and_eq L, zero_eq L, ne_eq L, bind_ok, toNat_andB, hy2, toNat_zeroB]
  congr 1
  have := two_pow_ne_zero_and_iff (L.toNat x) b.val
  by_cases h : (L.toNat x).testBit b.val <;> simp_all

theorem get_ok (v : BitVec B) (i : Usize) (hv : Valid L v) :
    BitVec.get inst v i = ok (model L v)[i.val]? := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  unfold BitVec.get BitVec.ensure_invariant
  rw [model_getElem?]
  simp only [bind_ok]
  split
  · rename_i h
    have : ¬ i.val < v.nbits.val := by scalar_tac
    simp [this]
  · rename_i h
    have hi : i.val < v.nbits.val := by scalar_tac
    simp only [hi, ite_true, bits_eq L, bind_ok]
    apply eq_ok_of_spec
    have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
    step as ⟨w, w_post⟩
    step as ⟨b, b_post⟩
    · have hwl : w.val < v.storage.val.length := by
        rw [hv'.1, w_post, bitsU_val]; exact div_lt_blocksFor L _ _ hi
      have hb : b.val < L.w := by rw [b_post, bitsU_val]; exact Nat.mod_lt _ hw
      have hs : (v.storage.deref)[w]? = some (v.storage.val[w.val]) := by
        simp [alloc.vec.Vec.deref, hwl]
      simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_ok, hs,
        core.option.Option.map]
      simp only [get_closure_eq L _ _ hb]
      unfold bitAt
      have e1 : i.val / L.w = w.val := by rw [w_post, bitsU_val]
      have e2 : i.val % L.w = b.val := by rw [b_post, bitsU_val]
      rw [e1, e2, blockVal_of_lt L _ _ hwl]
      simp
end
end bit_vec.Proofs
