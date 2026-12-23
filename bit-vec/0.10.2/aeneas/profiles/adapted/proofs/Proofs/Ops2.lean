import Proofs.Ops1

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

theorem blocks_eq_iff_model (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) (hn : v.nbits = o.nbits) :
    (∀ j (h1 : j < v.storage.val.length) (h2 : j < o.storage.val.length),
      L.toNat (v.storage.val[j]) = L.toNat (o.storage.val[j])) ↔ model L v = model L o := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have ho' := (valid_iff L o).1 ho
  constructor
  · intro h
    apply model_ext L v _ (by simp [hn])
    intro k hk
    rw [model_getElem]
    have hj1 : k / L.w < v.storage.val.length := by rw [hv'.1]; exact div_lt_blocksFor L _ _ hk
    have hj2 : k / L.w < o.storage.val.length := by rw [ho'.1, ← hn]; exact div_lt_blocksFor L _ _ hk
    unfold bitAt
    rw [blockVal_of_lt L _ _ hj1, blockVal_of_lt L _ _ hj2, h _ hj1 hj2]
  · intro h j h1 h2
    apply Nat.eq_of_testBit_eq
    intro t
    rw [block_testBit L v hv j h1, block_testBit L o ho j h2, ← hn]
    by_cases hk : j * L.w + t < v.nbits.val
    · have e1 := model_getElem L v (j * L.w + t) (by simpa using hk)
      have e2 := model_getElem L o (j * L.w + t) (by simpa [← hn] using hk)
      have : (model L v)[j * L.w + t]'(by simpa using hk) = (model L o)[j * L.w + t]'(by simpa [← hn] using hk) := by
        simp only [h]
      rw [e1, e2] at this
      simp [hk, this]
    · simp [hk]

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

end
end bit_vec.Proofs
