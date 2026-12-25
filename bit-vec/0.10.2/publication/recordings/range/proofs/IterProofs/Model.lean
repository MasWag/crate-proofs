import IterProofs.Basic

/-! # Bit-level characterisation of `model` and `Valid` (proof-side) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

theorem two_pow_ne_zero_and_iff (x b : Nat) : (x &&& 2 ^ b ≠ 0) ↔ x.testBit b = true := by
  constructor
  · intro h
    by_contra hb
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : b = i
    · subst hi; simpa using hb
    · simp [hi]
  · intro h h0
    have := congrArg (fun n => n.testBit b) h0
    simp [Nat.testBit_and, h] at this

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem blockVal_lt (s : List B) (j : Nat) : blockVal L s j < 2 ^ L.w := by
  unfold blockVal
  split
  · exact toNat_lt L _
  · exact Nat.two_pow_pos _

theorem blockVal_of_lt (s : List B) (j : Nat) (h : j < s.length) :
    blockVal L s j = L.toNat s[j] := by
  unfold blockVal; rw [List.getElem?_eq_getElem h]

theorem blockVal_of_ge (s : List B) (j : Nat) (h : s.length ≤ j) : blockVal L s j = 0 := by
  unfold blockVal; rw [List.getElem?_eq_none h]

theorem bitAt_div_mod (s : List B) (j t : Nat) (ht : t < L.w) :
    bitAt L s (j * L.w + t) = (blockVal L s j).testBit t := by
  have hw := w_pos L
  unfold bitAt
  have h1 : (j * L.w + t) / L.w = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt ht, Nat.zero_add]
  have h2 : (j * L.w + t) % L.w = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  rw [h1, h2]

theorem bitAt_ge_len (s : List B) (i : Nat) (h : s.length * L.w ≤ i) : bitAt L s i = false := by
  have hw := w_pos L
  unfold bitAt
  rw [blockVal_of_ge]
  · simp
  · exact (Nat.le_div_iff_mul_le hw).2 h

@[simp] theorem model_length (v : BitVec B) : (model L v).length = v.nbits.val := by
  simp [model]

theorem model_getElem (v : BitVec B) (i : Nat) (h : i < (model L v).length) :
    (model L v)[i] = bitAt L v.storage.val i := by
  simp [model]

theorem model_getElem? (v : BitVec B) (i : Nat) :
    (model L v)[i]? = if i < v.nbits.val then some (bitAt L v.storage.val i) else none := by
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by simpa using h), model_getElem]
  · rename_i h
    rw [List.getElem?_eq_none (by simp; omega)]

theorem model_ext (v : BitVec B) (l : List Bool) (hl : l.length = v.nbits.val)
    (h : ∀ i (hi : i < v.nbits.val), bitAt L v.storage.val i = l[i]'(by omega)) :
    model L v = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    rw [model_getElem]
    exact h i (by simpa using h1)

/-- Bit-level form of `Valid`. -/
theorem valid_iff (v : BitVec B) :
    Valid L v ↔ v.storage.val.length = blocksFor L.w v.nbits.val ∧
      ∀ i, v.nbits.val ≤ i → bitAt L v.storage.val i = false := by
  have hw := w_pos L
  unfold Valid
  constructor
  · rintro ⟨hlen, hb⟩
    refine ⟨hlen, ?_⟩
    intro i hi
    unfold bitAt
    by_cases hj : i / L.w < v.storage.val.length
    · rw [blockVal_of_lt L _ _ hj]
      apply Nat.testBit_eq_false_of_lt
      apply lt_of_lt_of_le (hb _ hj)
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.div_add_mod i L.w
      have : i / L.w * L.w = L.w * (i / L.w) := Nat.mul_comm _ _
      omega
    · rw [blockVal_of_ge L _ _ (by omega)]; simp
  · rintro ⟨hlen, hb⟩
    refine ⟨hlen, ?_⟩
    intro j hj
    apply Nat.lt_pow_two_of_testBit
    intro t ht
    by_cases htw : t < L.w
    · have := hb (j * L.w + t) (by omega)
      rwa [bitAt_div_mod L _ _ _ htw, blockVal_of_lt L _ _ hj] at this
    · apply Nat.testBit_eq_false_of_lt
      exact lt_of_lt_of_le (toNat_lt L _) (Nat.pow_le_pow_right (by decide) (by omega))

/-- Blocks needed: `i < n` implies `i / w < blocksFor w n`. -/
theorem div_lt_blocksFor (n i : Nat) (h : i < n) : i / L.w < blocksFor L.w n := by
  unfold blocksFor
  rcases L.w_cases with hw|hw|hw|hw <;> rw [hw] <;> omega

end
end bit_vec.Proofs
