import Proofs.Ops2

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem none_loop_spec (v : BitVec B) :
    adapted.BitVec.none_adapted_loop inst v 0#usize ⦃ r =>
      r = decide (∀ j (h : j < v.storage.val.length), L.toNat (v.storage.val[j]) = 0) ⦄ := by
  unfold adapted.BitVec.none_adapted_loop
  apply loop.spec_decr_nat (fun (i : Usize) => v.storage.val.length - i.val)
    (fun i => i.val ≤ v.storage.val.length ∧ ∀ j (h : j < v.storage.val.length), j < i.val →
      L.toNat (v.storage.val[j]) = 0)
  · intro i ⟨hi, hall⟩
    unfold adapted.BitVec.none_adapted_loop.body
    by_cases hlt : i < alloc.vec.Vec.len v.storage
    · simp only [hlt, ite_true]
      have hlt' : i.val < v.storage.length := by scalar_tac
      step as ⟨t, ht⟩
      simp only [zero_eq L, ne_eq L, bind_ok]
      split
      · rename_i hb
        apply (spec_ok _).mpr
        simp only [Bool.not_eq_true', decide_eq_false_iff_not, toNat_zeroB] at hb
        simp only [decide_eq_false_iff_not.mpr, Bool.false_eq, decide_eq_false_iff_not, not_forall]
        exact ⟨i.val, hlt', by rw [← ht]; exact hb⟩
      · rename_i hb
        simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq, toNat_zeroB] at hb
        step as ⟨i', hi'⟩
        have hlt'' : i.val < v.storage.val.length := hlt'
        refine ⟨by omega, ?_, by omega⟩
        intro j hj hji
        by_cases hji' : j < i.val
        · exact hall j hj hji'
        · have : j = i.val := by omega
          subst this; rw [← ht]; exact hb
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have hge' : v.storage.val.length ≤ i.val := by scalar_tac
      simp only []
      symm
      rw [decide_eq_true_eq]
      intro j hj; exact hall j hj (by omega)
  · exact ⟨by simp, fun j _ h => by simp at h⟩

theorem none_eq (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.none_adapted inst v = ok (!(model L v).any id) := by
  unfold adapted.BitVec.none_adapted
  apply eq_ok_of_spec
  apply spec_mono (none_loop_spec L v)
  intro r hr
  rw [hr]
  by_cases h : ∀ j (h : j < v.storage.val.length), L.toNat (v.storage.val[j]) = 0
  · simp [h, (blocks_zero_iff_model L v hv).1 h]
  · have : ¬ (model L v).any id = false := fun h2 => h ((blocks_zero_iff_model L v hv).2 h2)
    simp only [h, decide_false]
    simp at this; simp [this]

theorem any_eq (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.any_adapted inst v = ok ((model L v).any id) := by
  unfold adapted.BitVec.any_adapted
  rw [none_eq L v hv]
  simp

theorem eq_loop_spec (a b : alloc.vec.Vec B) :
    adapted.BitVec.eq_adapted_loop inst a b 0#usize ⦃ r =>
      r = decide (∀ j (h1 : j < a.val.length) (h2 : j < b.val.length),
        L.toNat (a.val[j]) = L.toNat (b.val[j])) ⦄ := by
  unfold adapted.BitVec.eq_adapted_loop
  apply loop.spec_decr_nat (fun (i : Usize) => a.val.length - i.val)
    (fun i => i.val ≤ a.val.length ∧ ∀ j (h1 : j < a.val.length) (h2 : j < b.val.length), j < i.val →
      L.toNat (a.val[j]) = L.toNat (b.val[j]))
  · intro i ⟨hi, hall⟩
    unfold adapted.BitVec.eq_adapted_loop.body
    by_cases hlt : i < alloc.vec.Vec.len a
    · simp only [hlt, ite_true]
      have hlt' : i.val < a.val.length := by scalar_tac
      by_cases hlt2 : i < alloc.vec.Vec.len b
      · simp only [hlt2, ite_true]
        have hlt2' : i.val < b.val.length := by scalar_tac
        have ha : i.val < a.length := hlt'
        have hb' : i.val < b.length := hlt2'
        step as ⟨t, ht⟩
        step as ⟨t1, ht1⟩
        simp only [ne_eq L, bind_ok]
        split
        · rename_i hb
          apply (spec_ok _).mpr
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hb
          simp only [Bool.false_eq, decide_eq_false_iff_not, not_forall]
          exact ⟨i.val, hlt', hlt2', by rw [← ht, ← ht1]; exact hb⟩
        · rename_i hb
          simp only [Bool.not_eq_true, Bool.not_eq_false', decide_eq_true_eq] at hb
          step as ⟨i', hi'⟩
          refine ⟨by omega, ?_, by omega⟩
          intro j hj1 hj2 hji
          by_cases hji' : j < i.val
          · exact hall j hj1 hj2 hji'
          · have : j = i.val := by omega
            subst this; rw [← ht, ← ht1]; exact hb
      · simp only [hlt2, ite_false]
        apply (spec_ok _).mpr
        simp only []
        symm; rw [decide_eq_true_eq]
        intro j hj1 hj2; exact hall j hj1 hj2 (by scalar_tac)
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      simp only []
      symm; rw [decide_eq_true_eq]
      intro j hj1 hj2; exact hall j hj1 hj2 (by scalar_tac)
  · exact ⟨by simp, fun j _ _ h => by simp at h⟩

theorem eq_adapted_eq (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) :
    adapted.BitVec.eq_adapted inst v o = ok (decide (model L v = model L o)) := by
  unfold adapted.BitVec.eq_adapted
  by_cases hn : v.nbits = o.nbits
  · simp only [hn, bne_self_eq_false, Bool.false_eq_true, ite_false]
    apply eq_ok_of_spec
    apply spec_mono (eq_loop_spec L v.storage o.storage)
    intro r hr
    rw [hr]
    have := blocks_eq_iff_model L v o hv ho hn
    by_cases h : model L v = model L o
    · simp only [h, decide_true, decide_eq_true_eq]; exact this.2 h
    · have : ¬ ∀ j (h1 : j < v.storage.val.length) (h2 : j < o.storage.val.length),
          L.toNat (v.storage.val[j]) = L.toNat (o.storage.val[j]) := fun h2 => h (this.1 h2)
      simp only [this, h, decide_false]
  · have hne : (v.nbits != o.nbits) = true := by simp [hn]
    simp only [hne, ite_true, BitVec.ensure_invariant, bind_ok]
    have : model L v ≠ model L o := by
      intro h; apply hn
      have := congrArg List.length h; simp at this
      exact UScalar.eq_of_val_eq this
    simp [this]

theorem is_last_block_fixed_valid (s : BitVec B) (hs : Valid L s) :
    BitVec.is_last_block_fixed inst s = ok true := by
  have hw := w_pos L
  have hs' := (valid_iff L s).1 hs
  unfold BitVec.is_last_block_fixed BitVec.last_block_with_mask
  simp only [len_eq, bits_eq L, one_eq L, bind_ok]
  apply eq_ok_of_spec
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  step as ⟨e, he⟩
  have ee : e.val = s.nbits.val % L.w := by rw [he, bitsU_val]
  split
  · rename_i hpos
    have hel : e.val < L.w := by rw [ee]; exact Nat.mod_lt _ hw
    have hep : 0 < e.val := by scalar_tac
    obtain ⟨f, hf, hfv⟩ := L.shl_ok (oneB L) e hel
    have hf2 := shl_one_toNat L e hel f hfv
    have h1 : L.toNat (oneB L) ≤ L.toNat f := by rw [hf2, toNat_oneB]; exact Nat.one_le_two_pow
    obtain ⟨m, hm, hmv⟩ := L.sub_ok f (oneB L) h1
    simp only [hf, hm, bind_ok]
    have hblk := blocksFor_of_mod_pos L s.nbits.val (by rw [← ee]; exact hep)
    have hlpos : 0 < s.storage.val.length := by rw [hs'.1, hblk]; exact Nat.succ_pos _
    step as ⟨j, hj⟩
    have hjv : j.val = s.storage.val.length - 1 := by scalar_tac
    have hjl : j.val < s.storage.length := by
      have : j.val < s.storage.val.length := by omega
      exact this
    step as ⟨lb, hlb⟩
    simp only [bind_tc_ok, not_eq L, and_eq L, zero_eq L, eq_eq L, bind_ok, toNat_andB, toNat_notB,
      toNat_zeroB, spec_ok]
    simp only [decide_eq_true_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and, testBit_two_pow_sub_one_sub _ _ _ (by rw [hmv, hf2, toNat_oneB]; omega),
      hmv, hf2, toNat_oneB, Nat.testBit_two_pow_sub_one, Nat.zero_testBit, hlb]
    have hjj : j.val = s.nbits.val / L.w := by rw [hjv, hs'.1, hblk]; simp
    by_cases ht : t < L.w
    · by_cases hte : t < e.val
      · simp [hte]
      · have := hs'.2 (j.val * L.w + t) (by
          rw [hjj]; have := Nat.div_add_mod s.nbits.val L.w
          rw [ee] at hte; nlinarith [Nat.mul_comm (s.nbits.val / L.w) L.w])
        rw [bitAt_div_mod L _ _ _ ht, blockVal_of_lt L _ _ (by omega)] at this
        simp [this]
    · simp [ht]
  · simp

theorem clone_from_spec (v s : BitVec B) (hs : Valid L s) :
    adapted.BitVec.clone_from_adapted inst v s ⦃ v' => Valid L v' ∧ model L v' = model L s ⦄ := by
  unfold adapted.BitVec.clone_from_adapted
  rw [is_last_block_fixed_valid L s hs]
  simp only [bind_ok, massert, ite_true]
  obtain ⟨st, hs1, hs2⟩ := spec_iff_exists.1
    (Slice.clone_spec (clone := inst.coremarkerCopyInst.cloneInst.clone) (s := s.storage.slice)
      (fun x _ => L.clone_ok x))
  simp only [alloc.vec.CloneVec.clone, hs1, bind_ok, ← hs2, bind_tc_ok, spec_ok]
  exact ⟨hs, trivial⟩

end
end bit_vec.Proofs
