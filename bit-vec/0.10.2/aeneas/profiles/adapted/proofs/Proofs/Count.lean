import Proofs.Contracts

/-! # `count_ones` (adapted) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

noncomputable def onesB (x : B) : Usize := Classical.choose (L.count_ones_ok x)
theorem count_ones_eq (x : B) : inst.count_ones x = ok (onesB L x) := (Classical.choose_spec (L.count_ones_ok x)).1
theorem onesB_val (x : B) : (onesB L x).val = popcount L.w (L.toNat x) := (Classical.choose_spec (L.count_ones_ok x)).2

theorem count_map_true (f : Nat → Bool) (l : List Nat) : (l.map f).count true = (l.filter f).length := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]; rfl

/-- Popcount sum of the first `i` blocks. -/
def popSum (s : List B) (i : Nat) : Nat := ((s.take i).map (fun b => popcount L.w (L.toNat b))).sum

theorem popSum_succ (s : List B) (i : Nat) (h : i < s.length) :
    popSum L s (i + 1) = popSum L s i + popcount L.w (L.toNat s[i]) := by
  unfold popSum
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append]
  simp

theorem count_range_blocks (s : List B) :
    ∀ i, i ≤ s.length → ((List.range (i * L.w)).map (bitAt L s)).count true = popSum L s i := by
  intro i
  induction i with
  | zero => intro _; simp [popSum]
  | succ i ih =>
    intro hi
    rw [show (i + 1) * L.w = i * L.w + L.w by ring, List.range_add, List.map_append, List.count_append,
      ih (by omega), popSum_succ L s i (by omega), List.map_map]
    congr 1
    have : ((List.range L.w).map (bitAt L s ∘ fun x => i * L.w + x)) =
        (List.range L.w).map (fun t => (L.toNat s[i]).testBit t) := by
      apply List.map_congr_left
      intro t ht
      simp only [Function.comp, List.mem_range] at ht ⊢
      rw [bitAt_div_mod L _ _ _ ht, blockVal_of_lt L _ _ (by omega)]
    rw [this, count_map_true]
    rfl

theorem model_count_true (v : BitVec B) (hv : Valid L v) :
    (model L v).count true = popSum L v.storage.val v.storage.val.length := by
  have hv' := (valid_iff L v).1 hv
  have hle : v.nbits.val ≤ v.storage.val.length * L.w := by rw [hv'.1]; exact blocksFor_mul_le L _
  rw [← count_range_blocks L _ _ (le_refl _)]
  obtain ⟨m, hm⟩ : ∃ m, v.storage.val.length * L.w = v.nbits.val + m := ⟨_, (Nat.add_sub_cancel' hle).symm⟩
  rw [hm, List.range_add, List.map_append, List.count_append]
  have : ((List.map (fun x => v.nbits.val + x) (List.range m)).map (bitAt L v.storage.val)).count true = 0 := by
    rw [List.count_eq_zero]
    simp only [List.map_map, List.mem_map, List.mem_range, Function.comp, not_exists, not_and]
    intro t _ h
    rw [hv'.2 _ (by omega)] at h; exact absurd h (by simp)
  rw [this, Nat.add_zero]; rfl

theorem popSum_le (v : BitVec B) (hv : Valid L v) (i : Nat) (hi : i ≤ v.storage.val.length) :
    popSum L v.storage.val i ≤ v.nbits.val := by
  have h1 := count_range_blocks L v.storage.val i hi
  have h2 := count_range_blocks L v.storage.val _ (le_refl _)
  have hmono : popSum L v.storage.val i ≤ popSum L v.storage.val v.storage.val.length := by
    unfold popSum
    rw [List.take_of_length_le (le_refl _)]
    conv_rhs => rw [← List.take_append_drop i v.storage.val]
    rw [List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have := model_count_true L v hv
  have : (model L v).count true ≤ (model L v).length := List.count_le_length
  simp at this
  omega

theorem count_ones_loop_spec (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.count_ones_adapted_loop inst v 0#u64 0#usize ⦃ r =>
      r.val = popSum L v.storage.val v.storage.val.length ⦄ := by
  unfold adapted.BitVec.count_ones_adapted_loop
  apply loop.spec_decr_nat (fun (x : U64 × Usize) => v.storage.val.length - x.2.val)
    (fun x => x.2.val ≤ v.storage.val.length ∧ x.1.val = popSum L v.storage.val x.2.val)
  · intro x hx
    obtain ⟨sum, i⟩ := x
    simp only at hx
    obtain ⟨hi, hsum⟩ := hx
    unfold adapted.BitVec.count_ones_adapted_loop.body
    by_cases hlt : i < alloc.vec.Vec.len v.storage
    · simp only [hlt, ite_true]
      have hlt' : i.val < v.storage.val.length := by scalar_tac
      have hlt'' : i.val < v.storage.length := hlt'
      step as ⟨t, ht⟩
      simp only [count_ones_eq L, bind_ok]
      have hpc : (onesB L t).val ≤ 64 := by
        rw [onesB_val]; unfold popcount
        exact le_trans (List.length_filter_le _ _) (by simp; exact w_le L)
      have hcast : (UScalar.cast UScalarTy.U64 (onesB L t)).val = (onesB L t).val := by scalar_tac
      simp only [lift, bind_ok]
      have hbound := popSum_le L v hv (i.val + 1) (by omega)
      rw [popSum_succ L _ _ hlt'] at hbound
      have hmax : v.nbits.val ≤ U64.max := by
        have := v.nbits.hBounds
        rcases Usize.bounds_eq with h | h <;> simp [Usize.max, U64.max, U32.max] at * <;> scalar_tac
      step as ⟨sum1, hsum1⟩
      · rw [hcast, hsum, onesB_val, ht]; omega
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hsum1, hcast, hsum, onesB_val, hi', popSum_succ L _ _ hlt', ht]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : i.val = v.storage.val.length := by scalar_tac
      simp only [] ; rw [hsum, this]
  · exact ⟨by simp, by simp [popSum]⟩

theorem count_ones_eq_model (v : BitVec B) (hv : Valid L v) :
    ∃ c : U64, adapted.BitVec.count_ones_adapted inst v = ok c ∧ c.val = (model L v).count true := by
  unfold adapted.BitVec.count_ones_adapted BitVec.ensure_invariant
  simp only [bind_ok]
  obtain ⟨c, hc, hcv⟩ := spec_iff_exists.1 (count_ones_loop_spec L v hv)
  exact ⟨c, hc, by rw [hcv, model_count_true L v hv]⟩

end
end bit_vec.Proofs
