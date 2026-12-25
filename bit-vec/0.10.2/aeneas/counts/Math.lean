/- Block arithmetic reused from Proofs/Fix in default and Proofs/Count and
   Proofs/Count2 in adapted. Only the default specification is imported. -/
import Proofs.Model
open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem blocksFor_mul_le (n : Nat) : n ≤ blocksFor L.w n * L.w := by
  unfold blocksFor
  rcases L.w_cases with hw|hw|hw|hw <;> rw [hw] <;> omega

theorem blocksFor_of_mod_zero (n : Nat) (h : n % L.w = 0) : blocksFor L.w n * L.w = n := by
  unfold blocksFor
  rcases L.w_cases with hw|hw|hw|hw <;> rw [hw] at h ⊢ <;> omega

theorem blocksFor_of_mod_pos (n : Nat) (h : 0 < n % L.w) : blocksFor L.w n = n / L.w + 1 := by
  unfold blocksFor
  rcases L.w_cases with hw|hw|hw|hw <;> rw [hw] at h ⊢ <;> omega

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

noncomputable def zerosB (x : B) : Usize := Classical.choose (L.count_zeros_ok x)
theorem count_zeros_eq (x : B) : inst.count_zeros x = ok (zerosB L x) := (Classical.choose_spec (L.count_zeros_ok x)).1
theorem zerosB_val (x : B) : (zerosB L x).val = L.w - popcount L.w (L.toNat x) := (Classical.choose_spec (L.count_zeros_ok x)).2

theorem popcount_le (n : Nat) : popcount L.w n ≤ L.w := by
  unfold popcount; exact le_trans (List.length_filter_le _ _) (by simp)

theorem count_false_eq (l : List Bool) : l.count false = l.length - l.count true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := List.count_le_length (a := true) (l := l)
    cases a <;> simp at * <;> omega

theorem blocksFor_mul_eq (n : Nat) : blocksFor L.w n * L.w = n + (L.w - n % L.w) % L.w := by
  have hw := w_pos L
  rcases Nat.eq_zero_or_pos (n % L.w) with h | h
  · rw [blocksFor_of_mod_zero L n h, h, Nat.sub_zero, Nat.mod_self]; simp
  · rw [blocksFor_of_mod_pos L n h, Nat.mod_eq_of_lt (by omega : L.w - n % L.w < L.w)]
    have := Nat.div_add_mod n L.w
    have := Nat.mod_lt n hw
    rw [Nat.succ_mul, Nat.mul_comm]; omega
end
end bit_vec.Proofs
