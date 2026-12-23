import Proofs.BinopApi

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem get_unwrap_eq (v : BitVec B) (hv : Valid L v) (i : Usize) (hi : i.val < v.nbits.val) :
    (do let o ← BitVec.get inst v i; core.option.Option.unwrap o) =
      ok ((model L v)[i.val]'(by simpa using hi)) := by
  have hl : i.val < (model L v).length := by simpa using hi
  rw [get_ok L v i hv, List.getElem?_eq_getElem hl]
  simp [core.option.Option.unwrap, Result.ofOption]

theorem eq_vec_loop_spec (v : BitVec B) (hv : Valid L v) (s : Slice Bool) (hs : s.val.length = v.nbits.val) :
    adapted.BitVec.eq_vec_adapted_loop inst v.storage v.nbits s 0#usize ⦃ r =>
      r = decide (model L v = s.val) ⦄ := by
  unfold adapted.BitVec.eq_vec_adapted_loop
  apply loop.spec_decr_nat (fun (i : Usize) => v.nbits.val - i.val)
    (fun i => i.val ≤ v.nbits.val ∧ ∀ j (h1 : j < (model L v).length) (h2 : j < s.val.length), j < i.val →
      (model L v)[j] = s.val[j])
  · intro i ⟨hi, hall⟩
    unfold adapted.BitVec.eq_vec_adapted_loop.body
    by_cases hlt : i < v.nbits
    · simp only [hlt, ite_true]
      have hlt' : i.val < v.nbits.val := by scalar_tac
      have hv2 : Valid L { storage := v.storage, nbits := v.nbits } := hv
      have hl : i.val < (model L v).length := by simpa using hlt'
      rw [get_ok L _ i hv2]
      have hm : (model L { storage := v.storage, nbits := v.nbits })[i.val]? = some ((model L v)[i.val]'hl) :=
        List.getElem?_eq_getElem hl
      rw [hm]
      simp only [bind_ok, core.option.Option.unwrap, Result.ofOption]
      have his : i.val < s.length := by simp; omega
      step as ⟨b1, hb1⟩
      split
      · rename_i hne
        apply (spec_ok _).mpr
        simp only []
        symm; rw [decide_eq_false_iff_not]
        intro heq
        apply (show (model L v)[i.val]'hl ≠ b1 by simpa using hne)
        rw [hb1]; simp only [heq]
      · rename_i heq
        step as ⟨i', hi'⟩
        refine ⟨by omega, ?_, by omega⟩
        intro j h1 h2 hj
        by_cases hji : j < i.val
        · exact hall j h1 h2 hji
        · have : j = i.val := by omega
          subst this
          have : (model L v)[i.val]'hl = b1 := by simpa using heq
          rw [this, hb1]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      simp only []
      have : v.nbits.val ≤ i.val := by scalar_tac
      symm; rw [decide_eq_true_eq]
      apply List.ext_getElem (by simp [hs])
      intro j h1 h2; exact hall j h1 h2 (by simp at h1; omega)
  · exact ⟨by simp, fun j _ _ h => by simp at h⟩

theorem eq_vec_eq (v : BitVec B) (s : Slice Bool) :
    (Valid L v → s.val.length = v.nbits.val →
      adapted.BitVec.eq_vec_adapted inst v s = ok (decide (model L v = s.val))) ∧
    (s.val.length ≠ v.nbits.val → ∃ e, adapted.BitVec.eq_vec_adapted inst v s = fail e) := by
  refine ⟨?_, ?_⟩
  · intro hv hs
    unfold adapted.BitVec.eq_vec_adapted
    have : v.nbits = Slice.len s := by apply UScalar.eq_of_val_eq; simp [hs]
    simp only [massert, this, ite_true, bind_ok]
    rw [← this]
    exact eq_ok_of_spec (eq_vec_loop_spec L v hv s hs)
  · intro hs
    unfold adapted.BitVec.eq_vec_adapted
    have : ¬ v.nbits = Slice.len s := by intro h; apply hs; have := congrArg UScalar.val h; simp at this; omega
    exact ⟨Error.assertionFailure, by simp [massert, this]⟩

end

theorem lexCmp_drop : ∀ (i : Nat) (a b : List Bool), i ≤ a.length → i ≤ b.length → a.take i = b.take i →
    lexCmp a b = lexCmp (a.drop i) (b.drop i)
  | 0, a, b, _, _, _ => by simp
  | i + 1, x :: a, y :: b, ha, hb, h => by
    simp only [List.take_succ_cons, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [lexCmp, ite_true, List.drop_succ_cons]
    exact lexCmp_drop i a b (by simp at ha; omega) (by simp at hb; omega) h
  | i + 1, [], _, ha, _, _ => by simp at ha
  | i + 1, _ :: _, [], _, hb, _ => by simp at hb

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem get_some_unwrap (v : BitVec B) (hv : Valid L v) (i : Usize) (hi : i.val < v.nbits.val)
    {β : Type} (k : Bool → Result β) :
    (do let o ← BitVec.get inst v i; let b ← core.option.Option.unwrap o; k b) =
      k ((model L v)[i.val]'(by simpa using hi)) := by
  have hl : i.val < (model L v).length := by simpa using hi
  rw [get_ok L v i hv, List.getElem?_eq_getElem hl]
  simp [core.option.Option.unwrap, Result.ofOption]

theorem cmp_loop_spec (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) :
    adapted.BitVec.cmp_adapted_loop inst v o 0#usize ⦃ r => r = lexCmp (model L v) (model L o) ⦄ := by
  unfold adapted.BitVec.cmp_adapted_loop
  apply loop.spec_decr_nat (fun (i : Usize) => v.nbits.val - i.val)
    (fun i => i.val ≤ v.nbits.val ∧ i.val ≤ o.nbits.val ∧ (model L v).take i.val = (model L o).take i.val)
  · intro i ⟨hi1, hi2, htake⟩
    have hdrop := lexCmp_drop i.val (model L v) (model L o) (by simpa using hi1) (by simpa using hi2) htake
    unfold adapted.BitVec.cmp_adapted_loop.body
    by_cases hlt : i < v.nbits
    · simp only [hlt, ite_true]
      have hlt' : i.val < v.nbits.val := by scalar_tac
      rw [get_some_unwrap L v hv i hlt']
      have hdv : (model L v).drop i.val = (model L v)[i.val]'(by simpa using hlt') :: (model L v).drop (i.val + 1) :=
        List.drop_eq_getElem_cons _
      by_cases hlt2 : i < o.nbits
      · simp only [hlt2, ite_true]
        have hlt2' : i.val < o.nbits.val := by scalar_tac
        rw [get_some_unwrap L o ho i hlt2']
        have hdo : (model L o).drop i.val = (model L o)[i.val]'(by simpa using hlt2') :: (model L o).drop (i.val + 1) :=
          List.drop_eq_getElem_cons _
        simp only [bind_ok]
        split
        · rename_i hne
          have hne' : (model L v)[i.val]'(by simpa using hlt') ≠ (model L o)[i.val]'(by simpa using hlt2') := by
            simpa using hne
          split
          · rename_i hy
            apply (spec_ok _).mpr
            simp only []
            rw [hdrop, hdv, hdo, lexCmp, if_neg hne']
            have : (model L v)[i.val]'(by simpa using hlt') = false := by
              cases h1 : (model L v)[i.val]'(by simpa using hlt') <;> simp_all
            simp [this]
          · rename_i hy
            apply (spec_ok _).mpr
            simp only []
            rw [hdrop, hdv, hdo, lexCmp, if_neg hne']
            have : (model L v)[i.val]'(by simpa using hlt') = true := by
              cases h1 : (model L v)[i.val]'(by simpa using hlt') <;> simp_all
            simp [this]
        · rename_i heq
          have heq' : (model L v)[i.val]'(by simpa using hlt') = (model L o)[i.val]'(by simpa using hlt2') := by
            simpa using heq
          step as ⟨i', hi'⟩
          refine ⟨by omega, by omega, ?_, by omega⟩
          rw [hi', List.take_succ_eq_append_getElem (by simpa using hlt'),
            List.take_succ_eq_append_getElem (by simpa using hlt2'), htake, heq']
      · simp only [hlt2, ite_false, bind_ok]
        apply (spec_ok _).mpr
        simp only []
        have : o.nbits.val ≤ i.val := by scalar_tac
        have hdo0 : (model L o).drop i.val = [] := List.drop_eq_nil_of_le (by simp only [model_length]; omega)
        rw [hdrop, hdv, hdo0]; rfl
    · simp only [hlt, ite_false]
      have hge : v.nbits.val ≤ i.val := by scalar_tac
      have hdv : (model L v).drop i.val = [] := List.drop_eq_nil_of_le (by simp; omega)
      by_cases hlt2 : i < o.nbits
      · simp only [hlt2, ite_true]
        have hlt2' : i.val < o.nbits.val := by scalar_tac
        rw [get_some_unwrap L o ho i hlt2']
        simp only [bind_ok]
        apply (spec_ok _).mpr
        simp only []
        rw [hdrop, hdv, List.drop_eq_getElem_cons (by simpa using hlt2')]; rfl
      · simp only [hlt2, ite_false, bind_ok]
        apply (spec_ok _).mpr
        simp only []
        have : o.nbits.val ≤ i.val := by scalar_tac
        have hdo0 : (model L o).drop i.val = [] := List.drop_eq_nil_of_le (by simp only [model_length]; omega)
        rw [hdrop, hdv, hdo0]; rfl
  · exact ⟨by simp, by simp, by simp⟩

theorem cmp_eq (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) :
    adapted.BitVec.cmp_adapted inst v o = ok (lexCmp (model L v) (model L o)) := by
  unfold adapted.BitVec.cmp_adapted
  simp only [BitVec.ensure_invariant, is_last_block_fixed_valid L o ho, massert, bind_ok, ite_true]
  exact eq_ok_of_spec (cmp_loop_spec L v o hv ho)

theorem partial_cmp_eq (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) :
    adapted.BitVec.partial_cmp_adapted inst v o = ok (some (lexCmp (model L v) (model L o))) := by
  unfold adapted.BitVec.partial_cmp_adapted
  rw [cmp_eq L v o hv ho]; simp

end
end bit_vec.Proofs
