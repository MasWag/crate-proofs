import Proofs.Simple

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem bitAt_map (s : List B) (g : B → B) (k : Nat) (hk : k / L.w < s.length) :
    bitAt L (s.map g) k = (L.toNat (g (s[k / L.w]'hk))).testBit (k % L.w) := by
  unfold bitAt
  rw [blockVal_of_lt L _ _ (by simpa using hk)]
  simp

/-- After mapping every block by `g` and fixing the last block, the model is
    `f` applied pointwise, provided `g` acts bitwise as `f` on in-range bits. -/
theorem map_fix_model (v : BitVec B) (hv : Valid L v) (g : B → B) (f : Bool → Bool)
    (hg : ∀ x t, t < L.w → (L.toNat (g x)).testBit t = f ((L.toNat x).testBit t))
    (v1 : BitVec B) (h1 : v1.storage.val = v.storage.val.map g) (hn1 : v1.nbits = v.nbits) :
    BitVec.fix_last_block inst v1 ⦃ v' => Valid L v' ∧ model L v' = (model L v).map f ⦄ := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have hlen : v1.storage.val.length = blocksFor L.w v1.nbits.val := by
    rw [h1, hn1, List.length_map, hv'.1]
  apply spec_mono (fix_last_block_spec L v1 hlen)
  rintro v' ⟨hn, hl, hb⟩
  have key : ∀ k, k < v.nbits.val → bitAt L v1.storage.val k = f (bitAt L v.storage.val k) := by
    intro k hk
    have hkb : k / L.w < v.storage.val.length := by rw [hv'.1]; exact div_lt_blocksFor L _ _ hk
    rw [h1, bitAt_map L _ _ _ (by simpa using hkb), hg _ _ (Nat.mod_lt _ hw)]
    unfold bitAt; rw [blockVal_of_lt L _ _ hkb]
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by rw [hl, hn, hlen], ?_⟩
    intro k hk
    rw [hb]
    have : ¬ k < v1.nbits.val := by rw [hn] at hk; omega
    simp [this]
  · apply model_ext L v' _ (by simp [hn, hn1])
    intro k hk
    rw [hb]
    have hk1 : k < v1.nbits.val := by rw [← hn]; exact hk
    have hk2 : k < v.nbits.val := by rw [← hn1]; exact hk1
    simp only [hk1, decide_true, Bool.true_and, key k hk2, List.getElem_map, model_getElem]

theorem map_model_nofix (v : BitVec B) (hv : Valid L v) (g : B → B) (f : Bool → Bool)
    (hf : f false = false)
    (hg : ∀ x t, t < L.w → (L.toNat (g x)).testBit t = f ((L.toNat x).testBit t))
    (v1 : BitVec B) (h1 : v1.storage.val = v.storage.val.map g) (hn1 : v1.nbits = v.nbits) :
    Valid L v1 ∧ model L v1 = (model L v).map f := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have key : ∀ k, bitAt L v1.storage.val k = f (bitAt L v.storage.val k) := by
    intro k
    by_cases hkb : k / L.w < v.storage.val.length
    · rw [h1, bitAt_map L _ _ _ (by simpa using hkb), hg _ _ (Nat.mod_lt _ hw)]
      unfold bitAt; rw [blockVal_of_lt L _ _ hkb]
    · unfold bitAt
      rw [blockVal_of_ge L _ _ (by rw [h1]; simp; omega), blockVal_of_ge L _ _ (by omega)]
      simp [hf]
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by rw [h1, hn1, List.length_map, hv'.1], ?_⟩
    intro k hk
    rw [key, hv'.2 k (by rw [hn1] at hk; exact hk), hf]
  · apply model_ext L v1 _ (by simp [hn1])
    intro k hk
    rw [key]
    simp only [List.getElem_map, model_getElem]

end
end bit_vec.Proofs
