import Blocks

/- Block semantics and mask arithmetic reused from Proofs/Ops2 and
   Proofs/Count2 in the adapted profile. All lemmas below are rechecked
   against the fresh default-feature definitions. -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

/-- Under `Valid`, a block's value is determined by the model bits it holds. -/
theorem block_testBit (v : BitVec B) (hv : Valid L v) (j : Nat) (hj : j < v.storage.val.length) (t : Nat) :
    (L.toNat (v.storage.val[j])).testBit t =
      (decide (t < L.w) && decide (j * L.w + t < v.nbits.val) && bitAt L v.storage.val (j * L.w + t)) := by
  have hv' := (valid_iff L v).1 hv
  by_cases ht : t < L.w
  · rw [bitAt_div_mod L _ _ _ ht, blockVal_of_lt L _ _ hj]
    by_cases hk : j * L.w + t < v.nbits.val
    · simp [ht, hk]
    · have := hv'.2 (j * L.w + t) (by omega)
      rw [bitAt_div_mod L _ _ _ ht, blockVal_of_lt L _ _ hj] at this
      simp [ht, hk, this]
  · have : (L.toNat (v.storage.val[j])).testBit t = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (toNat_lt L _) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [ht, this]

theorem blocks_zero_iff_model (v : BitVec B) (hv : Valid L v) :
    (∀ j (h : j < v.storage.val.length), L.toNat (v.storage.val[j]) = 0) ↔ (model L v).any id = false := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  rw [List.any_eq_false]
  constructor
  · intro h b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    rw [model_getElem]
    have hk' : k < v.nbits.val := by simpa using hk
    have hj : k / L.w < v.storage.val.length := by rw [hv'.1]; exact div_lt_blocksFor L _ _ hk'
    unfold bitAt; rw [blockVal_of_lt L _ _ hj, h _ hj]; simp
  · intro h j hj
    apply Nat.eq_of_testBit_eq
    intro t
    rw [block_testBit L v hv j hj, Nat.zero_testBit]
    by_cases hk : j * L.w + t < v.nbits.val
    · have := h ((model L v)[j * L.w + t]'(by simpa using hk)) (List.getElem_mem _)
      rw [model_getElem] at this
      have h0 : bitAt L v.storage.val (j * L.w + t) = false := by simpa using this
      simp [h0]
    · simp [hk]

theorem testBit_low_ones (m t : Nat) : (2 ^ m - 1).testBit t = decide (t < m) := by
  rw [Nat.testBit_two_pow_sub_one]

theorem mask_for_bits_spec (n : Usize) :
    mask_for_bits inst n ⦃ m => L.toNat m = 2 ^ (L.w - (L.w - n.val % L.w) % L.w) - 1 ⦄ := by
  have hw := w_pos L
  unfold mask_for_bits
  simp only [zero_eq L, not_eq L, bits_eq L, bind_ok]
  have hbw : (bitsU L).val = L.w := bitsU_val L
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hs : i3.val = (L.w - n.val % L.w) % L.w := by rw [hi3, hi2, hi1, hbw]
  have hslt : i3.val < L.w := by rw [hs]; exact Nat.mod_lt _ hw
  apply spec_mono (shr_spec L _ i3 hslt)
  intro m hm
  rw [hm, toNat_notB, toNat_zeroB, Nat.sub_zero, ← hs]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_shiftRight, testBit_low_ones, testBit_low_ones]
  simp only [decide_eq_decide]; omega

theorem blocksFor_pred_lt (n : Nat) (h : 0 < blocksFor L.w n) : (blocksFor L.w n - 1) * L.w < n := by
  have hw := w_pos L
  have := blocksFor_mul_eq L n
  have : (L.w - n % L.w) % L.w < L.w := Nat.mod_lt _ hw
  have : L.w ≤ blocksFor L.w n * L.w := Nat.le_mul_of_pos_left _ h
  rw [Nat.sub_mul, Nat.one_mul]; omega

theorem all_true_iff (v : BitVec B) (hv : Valid L v) :
    (model L v).all id = true ↔ ∀ j (hj : j < v.storage.val.length),
      L.toNat (v.storage.val[j]) = 2 ^ (min L.w (v.nbits.val - j * L.w)) - 1 := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    apply Nat.eq_of_testBit_eq
    intro t
    rw [block_testBit L v hv j hj, testBit_low_ones]
    by_cases ht : t < L.w
    · by_cases hk : j * L.w + t < v.nbits.val
      · have := h ((model L v)[j * L.w + t]'(by simpa using hk)) (List.getElem_mem _)
        rw [model_getElem] at this
        simp only [id] at this
        simp [ht, hk, this]; omega
      · simp [ht, hk]; omega
    · simp [ht]
  · intro h b hb
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    rw [model_getElem]
    have hk' : k < v.nbits.val := by simpa using hk
    have hj : k / L.w < v.storage.val.length := by rw [hv'.1]; exact div_lt_blocksFor L _ _ hk'
    have ht : k % L.w < L.w := Nat.mod_lt _ hw
    have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
    have := congrArg (fun x => x.testBit (k % L.w)) (h _ hj)
    rw [block_testBit L v hv _ hj, testBit_low_ones, hkk] at this
    simp only [id]
    have hlt : k % L.w < min L.w (v.nbits.val - k / L.w * L.w) := by omega
    simp [ht, hk', hlt] at this
    exact this

end
end bit_vec.Proofs
