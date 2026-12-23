import GlobAdapted
import GlobSpec

/-! Shared helpers for the glob 0.3.4 adapted proofs: total WP to total success,
code-point views of generated slices, and escape. -/

open Aeneas Aeneas.Std Aeneas.Std.WP
open glob

namespace GlobProofs

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

/-- Code points of a generated `u32` slice. -/
def cps (s : Slice U32) : List Nat := s.val.map (·.val)

/-- Code points of a generated `u32` vector. -/
def vcps (v : alloc.vec.Vec U32) : List Nat := v.val.map (·.val)

/-- Model of `Pattern::escape` on code points. -/
def escapeM : List Nat → List Nat
  | [] => []
  | c :: s => if c = 63 ∨ c = 42 ∨ c = 91 ∨ c = 93 then 91 :: c :: 93 :: escapeM s else c :: escapeM s

theorem escapeM_append (a b : List Nat) : escapeM (a ++ b) = escapeM a ++ escapeM b := by
  induction a with
  | nil => simp [escapeM]
  | cons c a ih => simp only [List.cons_append, escapeM]; split <;> simp [ih]

theorem escapeM_length_le (s : List Nat) : (escapeM s).length ≤ 3 * s.length := by
  induction s with
  | nil => simp [escapeM]
  | cons c s ih => simp only [escapeM]; split <;> simp <;> omega

theorem vcps_of_push {v w : alloc.vec.Vec U32} {x : U32} (h : w.val = v.val ++ [x]) :
    vcps w = vcps v ++ [x.val] := by simp [vcps, h]

set_option hygiene false in
macro "escape_finish" : tactic => `(tactic| (
  intro out hout
  apply spec_bind (Usize.add_spec (by scalar_tac)); intro i' hi'
  apply (spec_ok _).mpr
  refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
  rw [hi']; exact hval out hout))

theorem escape_loop_spec (s : Slice U32) (hbound : 3 * s.length < Usize.max) :
    adapted.escape_adapted_loop s (alloc.vec.Vec.new U32) 0#usize ⦃ v => vcps v = escapeM (cps s) ⦄ := by
  unfold adapted.escape_adapted_loop
  apply loop.spec_decr_nat (fun st : alloc.vec.Vec U32 × Usize => s.length - st.2.val)
    (fun st => st.2.val ≤ s.length ∧ vcps st.1 = escapeM ((cps s).take st.2.val))
  · rintro ⟨v, i⟩ ⟨hle, hv⟩
    simp only at hle hv
    simp only [adapted.escape_adapted_loop.body]
    split
    next hlt =>
      have hi : i.val < s.length := by scalar_tac
      have hvlen : v.val.length ≤ 3 * i.val := by
        have h1 := congrArg List.length hv
        simp only [vcps, List.length_map] at h1
        rw [h1]
        have := escapeM_length_le ((cps s).take i.val)
        simp [cps] at this ⊢; omega
      have htake : (cps s).take (i.val + 1) = (cps s).take i.val ++ [(s.val[i.val]).val] := by
        simp [cps, List.take_add_one, List.getElem?_eq_getElem hi]
      apply spec_bind (Slice.index_usize_spec s i hi)
      intro x hx
      subst hx
      have hval : ∀ (out : alloc.vec.Vec U32),
          vcps out = vcps v ++ escapeM [(s.val[i.val]).val] →
          vcps out = escapeM ((cps s).take (i.val + 1)) := by
        intro out h; rw [h, htake, escapeM_append, hv]
      have bracket : ∀ (c : U32), c.val = 63 ∨ c.val = 42 ∨ c.val = 91 ∨ c.val = 93 →
          (do let v2 ← alloc.vec.Vec.push v adapted.LBRACKET
              let v3 ← alloc.vec.Vec.push v2 c
              alloc.vec.Vec.push v3 adapted.RBRACKET) ⦃ out => vcps out = vcps v ++ escapeM [c.val] ⦄ := by
        intro c hc
        apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v2 hv2
        apply spec_bind (alloc.vec.Vec.push_spec v2 _ (by simp [hv2]; scalar_tac)); intro v3 hv3
        apply spec_mono (alloc.vec.Vec.push_spec v3 _ (by simp [hv3, hv2]; scalar_tac)); intro v4 hv4
        rw [vcps_of_push hv4, vcps_of_push hv3, vcps_of_push hv2]
        simp [escapeM, hc, adapted.LBRACKET, adapted.RBRACKET]
      have plain : ¬ ((s.val[i.val]).val = 63 ∨ (s.val[i.val]).val = 42 ∨ (s.val[i.val]).val = 91 ∨ (s.val[i.val]).val = 93) →
          alloc.vec.Vec.push v (s.val[i.val]) ⦃ out => vcps out = vcps v ++ escapeM [(s.val[i.val]).val] ⦄ := by
        intro hc
        apply spec_mono (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v2 hv2
        rw [vcps_of_push hv2]
        simp only [escapeM, hc, ite_false]
      split
      next hq => apply spec_bind (bracket _ (Or.inl (by rw [hq]; simp [adapted.QUESTION]))); escape_finish
      next hq =>
        split
        next hs => apply spec_bind (bracket _ (Or.inr (Or.inl (by rw [hs]; simp [adapted.STAR])))); escape_finish
        next hs =>
          split
          next hl => apply spec_bind (bracket _ (Or.inr (Or.inr (Or.inl (by rw [hl]; simp [adapted.LBRACKET]))))); escape_finish
          next hl =>
            split
            next hr => apply spec_bind (bracket _ (Or.inr (Or.inr (Or.inr (by rw [hr]; simp [adapted.RBRACKET]))))); escape_finish
            next hr =>
              have hnot : ¬ ((s.val[i.val]).val = 63 ∨ (s.val[i.val]).val = 42 ∨ (s.val[i.val]).val = 91 ∨ (s.val[i.val]).val = 93) := by
                intro h
                rcases h with h | h | h | h
                · exact hq (by simp only [adapted.QUESTION]; scalar_tac)
                · exact hs (by simp only [adapted.STAR]; scalar_tac)
                · exact hl (by simp only [adapted.LBRACKET]; scalar_tac)
                · exact hr (by simp only [adapted.RBRACKET]; scalar_tac)
              apply spec_bind (plain hnot); escape_finish
    next hge =>
      apply (spec_ok _).mpr
      have : i.val = s.length := by scalar_tac
      simp only
      rw [hv, this, List.take_of_length_le (by simp [cps])]
  · exact ⟨by scalar_tac, by simp [vcps, cps, escapeM]⟩

end GlobProofs
