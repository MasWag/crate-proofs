import Proofs.Simple

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem bitAt_append_of_lt (s t : List B) (k : Nat) (hk : k / L.w < s.length) :
    bitAt L (s ++ t) k = bitAt L s k := by
  unfold bitAt blockVal
  rw [List.getElem?_append_left hk]

/-- The intermediate state of `push`: one more (zero) bit. -/
theorem grow_one_valid (v : BitVec B) (hv : Valid L v) (s : List B) (n : Usize)
    (hn : n.val = v.nbits.val + 1)
    (hs : (v.nbits.val % L.w = 0 ∧ s = v.storage.val ++ [zeroB L]) ∨
          (v.nbits.val % L.w ≠ 0 ∧ s = v.storage.val))
    (v1 : BitVec B) (h1 : v1.storage.val = s) (h2 : v1.nbits = n) :
    Valid L v1 ∧ model L v1 = model L v ++ [false] := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have key : ∀ k, bitAt L s k = if k < v.nbits.val then bitAt L v.storage.val k else false := by
    intro k
    rcases hs with ⟨hm, hs⟩ | ⟨hm, hs⟩
    · subst hs
      by_cases hk : k < v.nbits.val
      · rw [if_pos hk, bitAt_append_of_lt]
        rw [hv'.1]; exact div_lt_blocksFor L _ _ hk
      · rw [if_neg hk]
        by_cases hk2 : k / L.w < v.storage.val.length
        · rw [bitAt_append_of_lt L _ _ _ hk2]; exact hv'.2 k (by omega)
        · unfold bitAt blockVal
          rw [List.getElem?_append_right (by omega)]
          have hlen : v.storage.val.length * L.w = v.nbits.val := by
            rw [hv'.1]; exact blocksFor_of_mod_zero L _ hm
          by_cases hk3 : k / L.w - v.storage.val.length = 0
          · rw [hk3]; simp
          · rw [List.getElem?_eq_none (by simp; omega)]; simp
    · subst hs
      split
      · rfl
      · exact hv'.2 k (by omega)
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨?_, ?_⟩
    · rw [h1, h2, hn]
      rcases hs with ⟨hm, hs⟩ | ⟨hm, hs⟩
      · rw [hs, List.length_append, hv'.1]; simp
        unfold blocksFor
        rcases L.w_cases with h|h|h|h <;> rw [h] at hm ⊢ <;> omega
      · rw [hs, hv'.1]
        unfold blocksFor
        rcases L.w_cases with h|h|h|h <;> rw [h] at hm ⊢ <;> omega
    · intro k hk
      rw [h1, key]
      rw [h2, hn] at hk
      have : ¬ k < v.nbits.val := by omega
      simp [this]
  · apply model_ext L v1 _ (by simp [h2, hn])
    intro k hk
    rw [h1, key]
    rw [h2, hn] at hk
    by_cases hk2 : k < v.nbits.val
    · rw [if_pos hk2, List.getElem_append_left (by simpa using hk2), model_getElem]
    · rw [if_neg hk2, List.getElem_append_right (by simp; omega)]
      simp

theorem push_adapted_spec (v : BitVec B) (b : Bool) (hv : Valid L v) (hmax : v.nbits.val + 1 ≤ Usize.max) :
    adapted.BitVec.push_adapted inst v b ⦃ v' => Valid L v' ∧ model L v' = model L v ++ [b] ⦄ := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  unfold adapted.BitVec.push_adapted
  simp only [bits_eq L, bind_ok]
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  step as ⟨r, r_post⟩
  have er : r.val = v.nbits.val % L.w := by rw [r_post, bitsU_val]
  -- storage after the optional push
  have hst : ∃ s : alloc.vec.Vec B,
      (if r = 0#usize then (do let t ← inst.zero; alloc.vec.Vec.push v.storage t) else ok v.storage) = ok s ∧
      ((v.nbits.val % L.w = 0 ∧ s.val = v.storage.val ++ [zeroB L]) ∨
       (v.nbits.val % L.w ≠ 0 ∧ s.val = v.storage.val)) := by
    split
    · rename_i hr
      have hm : v.nbits.val % L.w = 0 := by rw [← er]; scalar_tac
      have hlt : v.storage.val.length < Usize.max := by
        rw [hv'.1]
        have := blocksFor_of_mod_zero L _ hm
        have : blocksFor L.w v.nbits.val ≤ v.nbits.val := by
          rcases L.w_cases with h|h|h|h <;> rw [h] at this ⊢ <;> omega
        omega
      obtain ⟨s, hs1, hs2⟩ := spec_iff_exists.1 (alloc.vec.Vec.push_spec v.storage (zeroB L) hlt)
      refine ⟨s, by simp [zero_eq L, hs1], Or.inl ⟨hm, hs2⟩⟩
    · rename_i hr
      refine ⟨v.storage, rfl, Or.inr ⟨?_, rfl⟩⟩
      rw [← er]; intro h; apply hr; scalar_tac
  obtain ⟨s, hs1, hs2⟩ := hst
  rw [hs1]; simp only [bind_ok]
  have hca := Usize.checked_add_bv_spec v.nbits 1#usize
  split at hca
  · rename_i n hn
    obtain ⟨_, hnv, _⟩ := hca
    simp only [lift, hn, bind_ok, core.option.Option.expect, Result.ofOption]
    obtain ⟨hv1, hm1⟩ := grow_one_valid L v hv s.val n (by rw [hnv]; simp) (by rcases hs2 with h|h <;> simp [h])
      { storage := s, nbits := n } rfl rfl
    apply spec_mono (set_adapted_spec L _ v.nbits b hv1 (by simp [hnv]))
    rintro v' ⟨hv', hm'⟩
    refine ⟨hv', ?_⟩
    rw [hm', hm1]
    rw [List.set_append_right _ _ (by simp)]
    simp
  · rename_i hn
    exfalso; simp at hca; scalar_tac

include L in
theorem push_adapted_overflow (v : BitVec B) (b : Bool) (h : v.nbits.val = Usize.max) :
    adapted.BitVec.push_adapted inst v b = fail Error.panic := by
  have hw := w_pos L
  unfold adapted.BitVec.push_adapted
  simp only [bits_eq L, bind_ok]
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  obtain ⟨r, hr, hrv⟩ := spec_iff_exists.1 (Usize.rem_spec v.nbits hnz)
  have hodd : v.nbits.val % L.w ≠ 0 := by
    rw [h]
    rcases Usize.bounds_eq with hm|hm <;> rw [hm] <;>
      rcases L.w_cases with hw'|hw'|hw'|hw' <;> rw [hw'] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have hr0 : ¬ r = 0#usize := by
    intro h0; apply hodd; rw [bitsU_val] at hrv; rw [← hrv]; scalar_tac
  rw [hr]
  simp only [bind_ok, hr0, ite_false]
  have hca := Usize.checked_add_bv_spec v.nbits 1#usize
  split at hca
  · exfalso; obtain ⟨h1, _⟩ := hca; simp at h1; omega
  · rename_i hn
    simp [lift, hn, core.option.Option.expect, Result.ofOption]

end
end bit_vec.Proofs
