import Proofs.FromFn

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem clear_spec (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.clear_adapted inst v ⦃ v' => Valid L v' ∧ model L v' = List.replicate v.nbits.val false ⦄ := by
  unfold adapted.BitVec.clear_adapted BitVec.ensure_invariant adapted.BitVec.clear_adapted_loop
  simp only [bind_ok]
  apply spec_bind (map_loop_spec (fun _ => zeroB L) _
    (fun s i h => clear_loop_step L s i h) (fun s i h => clear_loop_done L s i h) v)
  rintro ⟨st, n⟩ ⟨hst, hn⟩
  apply (spec_ok _).mpr
  obtain ⟨h1, h2⟩ := map_model_nofix L v hv (fun _ => zeroB L) (fun _ => false) rfl
    (by intro x t _; simp) { storage := st, nbits := n } hst hn
  exact ⟨h1, by rw [h2]; simp [List.map_const']⟩

theorem set_all_spec (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.set_all_adapted inst v ⦃ v' => Valid L v' ∧ model L v' = List.replicate v.nbits.val true ⦄ := by
  unfold adapted.BitVec.set_all_adapted BitVec.ensure_invariant adapted.BitVec.set_all_adapted_loop
  simp only [bind_ok]
  apply spec_bind (map_loop_spec (fun _ => notB L (zeroB L)) _
    (fun s i h => set_all_loop_step L s i h) (fun s i h => set_all_loop_done L s i h) v)
  rintro ⟨st, n⟩ ⟨hst, hn⟩
  apply spec_mono (map_fix_model L v hv (fun _ => notB L (zeroB L)) (fun _ => true) ?_ _ hst hn)
  · rintro v' ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]; simp [List.map_const']⟩
  · intro x t ht; rw [testBit_notB]; simp [ht]

theorem negate_spec (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.negate_adapted inst v ⦃ v' => Valid L v' ∧ model L v' = (model L v).map not ⦄ := by
  unfold adapted.BitVec.negate_adapted BitVec.ensure_invariant adapted.BitVec.negate_adapted_loop
  simp only [bind_ok]
  apply spec_bind (map_loop_spec (notB L) _
    (fun s i h => negate_loop_step L s i h) (fun s i h => negate_loop_done L s i h) v)
  rintro ⟨st, n⟩ ⟨hst, hn⟩
  apply map_fix_model L v hv (notB L) not ?_ _ hst hn
  intro x t ht; rw [testBit_notB]; simp [ht]

theorem remove_all_spec (v : BitVec B) :
    adapted.BitVec.remove_all_adapted inst v ⦃ v' => Valid L v' ∧ model L v' = [] ⦄ := by
  unfold adapted.BitVec.remove_all_adapted
  simp only [zero_eq L, bind_ok]
  apply spec_bind (alloc.vec.Vec.resize_spec _ v.storage 0#usize (zeroB L) (L.clone_ok _))
  intro st hst
  apply (spec_ok _).mpr
  exact empty_valid L _ (by simp [hst, List.resize]) (by simp)

/-- Cutting storage and length down to `m` bits, when all bits at positions
    `≥ m` are already clear. -/
theorem cut_valid (v1 : BitVec B) (hv1 : Valid L v1) (m : Nat) (hm : m ≤ v1.nbits.val)
    (hz : ∀ k, m ≤ k → bitAt L v1.storage.val k = false)
    (v' : BitVec B) (hs : v'.storage.val = v1.storage.val.take (blocksFor L.w m))
    (hn : v'.nbits.val = m) :
    Valid L v' ∧ model L v' = (model L v1).take m := by
  have hw := w_pos L
  have hv' := (valid_iff L v1).1 hv1
  have hbm : blocksFor L.w m ≤ v1.storage.val.length := by
    rw [hv'.1]; unfold blocksFor
    rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
  have key : ∀ k, bitAt L v'.storage.val k = bitAt L v1.storage.val k := by
    intro k
    by_cases hk : k / L.w < blocksFor L.w m
    · unfold bitAt blockVal
      rw [hs, List.getElem?_take_of_lt hk]
    · have hmk : m ≤ k := by
        have := blocksFor_mul_le L m
        have h2 : blocksFor L.w m * L.w ≤ k := by
          have : blocksFor L.w m ≤ k / L.w := by omega
          exact (Nat.le_div_iff_mul_le hw).1 this
        omega
      rw [hz k hmk]
      unfold bitAt
      rw [blockVal_of_ge L _ _ (by rw [hs, List.length_take]; omega)]
      simp
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by rw [hs, hn, List.length_take, Nat.min_eq_left hbm], ?_⟩
    intro k hk; rw [key]; exact hz k (by omega)
  · apply model_ext L v' _ (by simp [hn]; omega)
    intro k hk
    rw [key, List.getElem_take, model_getElem]

include L in
theorem vec_truncate_spec (st : alloc.vec.Vec B) (nb : Usize) :
    adapted.vec_truncate_adapted inst st nb ⦃ r => r.val = st.val.take nb.val ⦄ := by
  unfold adapted.vec_truncate_adapted
  by_cases h : nb < alloc.vec.Vec.len st
  · simp only [h, ite_true, zero_eq L, bind_ok]
    apply spec_mono (alloc.vec.Vec.resize_spec _ st nb (zeroB L) (L.clone_ok _))
    intro r hr
    rw [hr]
    have : nb.val ≤ st.val.length := by scalar_tac
    simp [List.resize, this]
  · simp only [h, ite_false]
    apply (spec_ok _).mpr
    have : st.val.length ≤ nb.val := by scalar_tac
    simp [List.take_of_length_le this]

theorem truncate_spec (v : BitVec B) (len : Usize) (hv : Valid L v) :
    adapted.BitVec.truncate_adapted inst v len ⦃ v' => Valid L v' ∧ model L v' = (model L v).take len.val ⦄ := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  unfold adapted.BitVec.truncate_adapted BitVec.ensure_invariant
  simp only [bind_ok, len_eq]
  split
  · rename_i hlt
    have hlt' : len.val < v.nbits.val := by scalar_tac
    apply spec_bind (blocks_for_bits_spec L len)
    intro nb hnb
    apply spec_bind (vec_truncate_spec L v.storage nb)
    intro st hst
    have hbm : blocksFor L.w len.val ≤ v.storage.val.length := by
      rw [hv'.1]; unfold blocksFor
      rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
    have hlen : ({ storage := st, nbits := len } : BitVec B).storage.val.length = blocksFor L.w len.val := by
      simp [hst, hnb, Nat.min_eq_left hbm]
    apply spec_mono (fix_last_block_spec L _ hlen)
    rintro v' ⟨hn, hl, hb⟩
    simp only at hn hl hb
    have key : ∀ k, k < len.val → bitAt L st.val k = bitAt L v.storage.val k := by
      intro k hk
      have hk2 : k / L.w < blocksFor L.w len.val := div_lt_blocksFor L _ _ hk
      unfold bitAt blockVal
      rw [hst, List.getElem?_take_of_lt (by rw [hnb]; exact hk2)]
    refine ⟨?_, ?_⟩
    · rw [valid_iff]
      refine ⟨by rw [hl, hlen, hn], ?_⟩
      intro k hk; rw [hb]
      have : ¬ k < len.val := by rw [hn] at hk; omega
      simp [this]
    · apply model_ext L v' _ (by simp [hn]; omega)
      intro k hk
      rw [hb]
      have hk' : k < len.val := by rw [hn] at hk; exact hk
      simp only [hk', decide_true, Bool.true_and, key k hk', List.getElem_take, model_getElem]
  · rename_i hge
    apply (spec_ok _).mpr
    refine ⟨hv, ?_⟩
    have : v.nbits.val ≤ len.val := by scalar_tac
    rw [List.take_of_length_le (by simp; omega)]

theorem pop_spec (v : BitVec B) (hv : Valid L v) :
    adapted.BitVec.pop_adapted inst v ⦃ r v' => Valid L v' ∧
      r = (model L v).getLast? ∧ model L v' = (model L v).dropLast ⦄ := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  unfold adapted.BitVec.pop_adapted BitVec.ensure_invariant
  simp only [bind_ok, is_empty_eq L]
  split
  · rename_i he
    apply (spec_ok _).mpr
    have : model L v = [] := List.isEmpty_iff.1 he
    simp [this, hv]
  · rename_i he
    have hne : model L v ≠ [] := fun h => he (by simp [h])
    have hpos : 0 < v.nbits.val := by
      have := List.length_pos_iff.2 hne; simpa using this
    step as ⟨i, hi⟩
    have hil : i.val < v.nbits.val := by omega
    rw [index_eq L v i hv]
    have hmi : (model L v)[i.val]? = some ((model L v)[i.val]'(by simpa using hil)) :=
      List.getElem?_eq_getElem _
    rw [hmi]
    simp only [bind_ok]
    apply spec_bind (set_adapted_spec L v i false hv hil)
    rintro v1 ⟨hv1, hm1⟩
    have hn1 : v1.nbits = v.nbits := by
      have := congrArg List.length hm1; simp at this
      exact UScalar.eq_of_val_eq this
    have hz : ∀ k, i.val ≤ k → bitAt L v1.storage.val k = false := by
      intro k hk
      by_cases hk2 : k = i.val
      · subst hk2
        have := congrArg (fun l => l[i.val]?) hm1
        simp only [model_getElem?, hn1, hil, ite_true] at this
        rw [List.getElem?_set_self (by simpa using hil)] at this
        simpa using this
      · exact ((valid_iff L v1).1 hv1).2 k (by rw [hn1]; omega)
    have hlast : (model L v).getLast? = some ((model L v)[i.val]'(by simpa using hil)) := by
      rw [List.getLast?_eq_getElem?]; simp [hi]
    have hdrop : (model L v).dropLast = ((model L v1).take i.val) := by
      rw [hm1, List.take_set_of_le (le_refl _), List.dropLast_eq_take]; congr 1; simp [hi]
    simp only [bits_eq L, bind_ok]
    have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
    step as ⟨r, hr⟩
    have hv1' := (valid_iff L v1).1 hv1
    split
    · rename_i hr0
      have hm0 : i.val % L.w = 0 := by
        have := congrArg UScalar.val hr0; simp at this; rw [bitsU_val] at hr; omega
      have hmn : 0 < v.nbits.val % L.w := by
        rcases L.w_cases with h|h|h|h <;> rw [h] at hm0 ⊢ <;> omega
      unfold adapted.vec_pop_adapted
      have hlen1 : v1.storage.len > 0#usize := by
        have : 0 < v1.storage.val.length := by
          rw [hv1'.1, hn1, blocksFor_of_mod_pos L _ hmn]; exact Nat.succ_pos _
        scalar_tac
      simp only [hlen1, ite_true]
      step as ⟨j, hj⟩
      simp only [zero_eq L, bind_ok]
      apply spec_bind (alloc.vec.Vec.resize_spec _ v1.storage j (zeroB L) (L.clone_ok _))
      intro st hst
      apply (spec_ok _).mpr
      obtain ⟨h1, h2⟩ := cut_valid L v1 hv1 i.val (by rw [hn1]; omega) hz { storage := st, nbits := i }
        (by
          have hb : blocksFor L.w i.val = v1.storage.val.length - 1 := by
            rw [hv1'.1, hn1]; unfold blocksFor
            rcases L.w_cases with h|h|h|h <;> rw [h] at hm0 ⊢ <;> omega
          have hjv : j.val = v1.storage.val.length - 1 := by scalar_tac
          simp [hst, List.resize, hb, hjv])
        rfl
      exact ⟨h1, hlast.symm, by rw [h2, hdrop]⟩
    · rename_i hr0
      have hm0 : i.val % L.w ≠ 0 := by
        rw [bitsU_val] at hr; intro h; apply hr0; apply UScalar.eq_of_val_eq; simp; omega
      apply (spec_ok _).mpr
      obtain ⟨h1, h2⟩ := cut_valid L v1 hv1 i.val (by rw [hn1]; omega) hz { v1 with nbits := i }
        (by
          have hb : blocksFor L.w i.val = v1.storage.val.length := by
            rw [hv1'.1, hn1]; unfold blocksFor
            rcases L.w_cases with h|h|h|h <;> rw [h] at hm0 ⊢ <;> omega
          simp [hb])
        rfl
      exact ⟨h1, hlast.symm, by rw [h2, hdrop]⟩

end
end bit_vec.Proofs
