import Proofs.Fix

/-! # Loops that rewrite every storage block in order (adapted profile) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u}

/-- A generated loop whose body replaces block `i` by `g block` and advances. -/
theorem map_loop_spec (g : B → B)
    (body : BitVec B × Usize → Result (ControlFlow (BitVec B × Usize) (alloc.vec.Vec B × Usize)))
    (hstep : ∀ (s : BitVec B) (i : Usize) (h : i.val < s.storage.val.length),
      body (s, i) ⦃ r => ∃ i' : Usize, i'.val = i.val + 1 ∧
        r = ControlFlow.cont ({ s with storage := s.storage.set i (g (s.storage.val[i.val]'h)) }, i') ⦄)
    (hdone : ∀ (s : BitVec B) (i : Usize), s.storage.val.length ≤ i.val →
      body (s, i) = ok (ControlFlow.done (s.storage, s.nbits)))
    (s0 : BitVec B) :
    loop body (s0, 0#usize) ⦃ r => r.1.val = s0.storage.val.map g ∧ r.2 = s0.nbits ⦄ := by
  apply loop.spec_decr_nat (fun (x : BitVec B × Usize) => s0.storage.val.length - x.2.val)
    (fun x => x.1.nbits = s0.nbits ∧ x.1.storage.val.length = s0.storage.val.length ∧
      x.2.val ≤ s0.storage.val.length ∧
      x.1.storage.val = (s0.storage.val.take x.2.val).map g ++ s0.storage.val.drop x.2.val)
  · intro x hx
    obtain ⟨s, i⟩ := x
    simp only at hx
    obtain ⟨hn, hl, hi, hs⟩ := hx
    simp only
    by_cases h : i.val < s.storage.val.length
    · apply spec_mono (hstep s i h)
      rintro r ⟨i', hi', rfl⟩
      simp only [alloc.vec.Vec.set_val_eq, List.length_set]
      have hi0 : i.val < s0.storage.val.length := by omega
      have hget : s.storage.val[i.val]'h = s0.storage.val[i.val]'hi0 := by
        simp only [hs]
        rw [List.getElem_append_right (by simp only [List.length_map, List.length_take]; omega)]
        simp [Nat.min_eq_left (Nat.le_of_lt hi0)]
      refine ⟨⟨hn, by simp [hl], by omega, ?_⟩, by omega⟩
      rw [hget, hs, hi']
      rw [List.set_append_right _ _ (by simp only [List.length_map, List.length_take]; omega)]
      simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi0), Nat.sub_self]
      rw [List.drop_eq_getElem_cons hi0, List.set_cons_zero, List.take_add_one]
      simp [List.getElem?_eq_getElem hi0]
      rw [List.take_succ_eq_append_getElem (by simp only [List.length_map]; omega)]
      simp
    · rw [hdone s i (by omega)]
      simp only [spec_ok]
      have : i.val = s0.storage.val.length := by omega
      refine ⟨?_, hn⟩
      rw [hs, this]; simp
  · refine ⟨rfl, rfl, by simp, by simp⟩

end
end bit_vec.Proofs
