import Proofs.Get

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem bitAt_set (s : List B) (j : Nat) (y : B) (hj : j < s.length) (k : Nat) :
    bitAt L (s.set j y) k =
      if k / L.w = j then (L.toNat y).testBit (k % L.w) else bitAt L s k := by
  unfold bitAt
  by_cases h : k / L.w = j
  · subst h; simp [blockVal, hj]
  · simp only [h, ite_false]
    unfold blockVal
    rw [List.getElem?_set_ne (Ne.symm h)]

/-- Storage-level effect of updating one block so that only in-block bit `b`
    changes to `x`. -/
theorem set_block_effect (v : BitVec B) (hv : Valid L v) (i : Nat) (hi : i < v.nbits.val)
    (y : B) (x : Bool)
    (hy : ∀ t, (L.toNat y).testBit t =
      if t = i % L.w then x else (L.toNat (v.storage.val[i / L.w]'(by
        rw [((valid_iff L v).1 hv).1]; exact div_lt_blocksFor L _ _ hi))).testBit t)
    (v' : BitVec B) (hs : v'.storage.val = v.storage.val.set (i / L.w) y)
    (hn : v'.nbits = v.nbits) :
    Valid L v' ∧ model L v' = (model L v).set i x := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have hj : i / L.w < v.storage.val.length := by rw [hv'.1]; exact div_lt_blocksFor L _ _ hi
  have key : ∀ k, bitAt L v'.storage.val k = if k = i then x else bitAt L v.storage.val k := by
    intro k
    rw [hs, bitAt_set L _ _ _ hj]
    split
    · rename_i hk
      rw [hy]
      by_cases hki : k = i
      · subst hki; simp
      · have : k % L.w ≠ i % L.w := by
          intro h2; apply hki
          rw [← Nat.div_add_mod k L.w, ← Nat.div_add_mod i L.w, hk, h2]
        simp only [this, ite_false, hki]
        unfold bitAt; rw [hk, blockVal_of_lt L _ _ hj]
    · rename_i hk
      have : k ≠ i := by intro h; apply hk; rw [h]
      simp [this]
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by rw [hs, List.length_set, hn]; exact hv'.1, ?_⟩
    intro k hk
    rw [key]
    have : k ≠ i := by rw [hn] at hk; omega
    simp only [this, ite_false]
    exact hv'.2 k (by rwa [hn] at hk)
  · refine model_ext L v' _ (by simp [hn]) ?_
    · intro k hk
      rw [key, List.getElem_set]
      by_cases hki : i = k
      · subst hki; simp
      · have : k ≠ i := fun h => hki h.symm
        simp only [this, ite_false, hki]
        rw [model_getElem]

theorem set_adapted_spec (v : BitVec B) (i : Usize) (x : Bool) (hv : Valid L v) (hi : i.val < v.nbits.val) :
    adapted.BitVec.set_adapted inst v i x ⦃ v' => Valid L v' ∧ model L v' = (model L v).set i.val x ⦄ := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  unfold adapted.BitVec.set_adapted BitVec.ensure_invariant
  have hlt : i < v.nbits := by scalar_tac
  simp only [bind_ok, massert, hlt, ite_true, decide_true, bits_eq L, one_eq L]
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  step as ⟨w, w_post⟩
  step as ⟨b, b_post⟩
  have hb : b.val < L.w := by rw [b_post, bitsU_val]; exact Nat.mod_lt _ hw
  have ew : w.val = i.val / L.w := by rw [w_post, bitsU_val]
  have eb : b.val = i.val % L.w := by rw [b_post, bitsU_val]
  have hwl : w.val < v.storage.val.length := by
    rw [hv'.1, ew]; exact div_lt_blocksFor L _ _ hi
  obtain ⟨f, hf, hfv⟩ := L.shl_ok (oneB L) b hb
  have hf2 := shl_one_toNat L b hb f hfv
  simp only [hf, bind_ok]
  have hwl' : w.val < v.storage.length := hwl
  split
  · rename_i hx
    step as ⟨o, ho⟩
    simp only [or_eq L, bind_ok]
    step as ⟨o2, back, ho2, hback⟩
    apply set_block_effect L v hv i.val hi (orB L o f) x
    · intro t
      simp only [toNat_orB, Nat.testBit_or, hf2, Nat.testBit_two_pow, ho]
      simp only [ew, eb] at *
      by_cases ht : t = i.val % L.w
      · subst ht; simp [hx]
      · have : ¬ (i.val % L.w = t) := fun h => ht h.symm
        simp [ht, this]
    · simp [hback, ew]
    · rfl
  · rename_i hx
    step as ⟨o, ho⟩
    simp only [not_eq L, and_eq L, bind_ok]
    step as ⟨o2, back, ho2, hback⟩
    apply set_block_effect L v hv i.val hi (andB L o (notB L f)) x
    · intro t
      simp only [toNat_andB, Nat.testBit_and, testBit_notB, hf2, Nat.testBit_two_pow, ho]
      simp only [ew, eb] at *
      by_cases ht : t = i.val % L.w
      · subst ht; simp [hx]
      · have : ¬ (i.val % L.w = t) := fun h => ht h.symm
        by_cases htw : t < L.w
        · simp [ht, this, htw]
        · have : (L.toNat v.storage.val[i.val / L.w]).testBit t = false :=
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (toNat_lt L _)
              (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [ht, htw, this]
    · simp [hback, ew]
    · rfl

end
end bit_vec.Proofs

namespace bit_vec.Proofs
open bit_vec.Spec
universe u

theorem set_adapted_panic {B : Type u} {inst : BitBlock B} (v : BitVec B) (i : Usize) (x : Bool)
    (h : v.nbits.val ≤ i.val) :
    ∃ e, adapted.BitVec.set_adapted inst v i x = fail e := by
  unfold adapted.BitVec.set_adapted BitVec.ensure_invariant
  have : ¬ i < v.nbits := by scalar_tac
  refine ⟨Error.assertionFailure, ?_⟩
  simp only [bind_ok, massert, this, ite_false, bind_fail]

end bit_vec.Proofs
