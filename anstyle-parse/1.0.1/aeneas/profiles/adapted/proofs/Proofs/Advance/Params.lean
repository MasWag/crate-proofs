import Proofs.Table

/-!
# `Params` updates used by `Parser::advance` (adapted profile)

`Params::push`, `Params::extend`, `Params::clear` and `Params::is_full` against the
`ParamsOpen` abstraction of `Specs.lean`: `push`/`extend` append the value to the open group
(or start a new group) and close/keep open the group; `clear` gives no groups; `is_full`
decides `totalValues = 32`.
-/
open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace AnstyleParseAdaptedProofs

theorem groupStart_append_left (A B : List (List Nat)) (j : Nat) (hj : j ≤ A.length) :
    groupStart (A ++ B) j = groupStart A j := by
  simp [groupStart, List.take_append_of_le_length hj]

theorem groupStart_length (A : List (List Nat)) : groupStart A A.length = totalValues A := by
  simp [groupStart, totalValues]

theorem groupStart_lt (A : List (List Nat)) (hne : ∀ g ∈ A, g ≠ []) (j : Nat) (g : List Nat)
    (hj : A[j]? = some g) : groupStart A j + g.length ≤ totalValues A ∧ groupStart A j < totalValues A := by
  have hjl : j < A.length := by
    rcases Nat.lt_or_ge j A.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hg : A[j] = g := by simpa [List.getElem?_eq_getElem hjl] using hj
  have hgne : g ≠ [] := hne g (by rw [← hg]; exact List.getElem_mem hjl)
  have hpos : 0 < g.length := List.length_pos_iff.mpr hgne
  have key : groupStart A (j+1) = groupStart A j + g.length := by
    simp [groupStart, List.take_add_one, List.getElem?_eq_getElem hjl, hg]
  have hle : groupStart A (j+1) ≤ totalValues A := by
    have := List.sum_take_add_sum_drop (List.map List.length A) (j+1)
    simp only [groupStart, totalValues, List.map_take]
    omega
  omega


theorem take_set_succ {α} (l : List α) (i : Nat) (x : α) (h : i < l.length) :
    (l.set i x).take (i+1) = l.take i ++ [x] := by
  rw [List.take_add_one]
  simp [List.getElem?_set_self h, List.take_set_of_le (Nat.le_refl i)]

theorem repr_core (p : params.Params) (init : List (List Nat)) (last : List Nat) (k : Nat)
    (v : Std.U16) (s : Std.U8) (S : Array Std.U8 32#usize) (Q : Array Std.U16 32#usize)
    (c : Std.U8) (len' : Std.Usize)
    (hne : ∀ g ∈ init, g ≠ [])
    (hL : p.len.val = totalValues init + k) (hk : last.length = k) (hL32 : p.len.val < 32)
    (hflat : (p.params.val.take p.len.val).map (·.val) = init.flatten ++ last)
    (hsub : ∀ j g, init[j]? = some g →
      (p.subparams.val[groupStart init j]?).map (·.val) = some g.length)
    (hS : S.val = p.subparams.val.set (totalValues init) s) (hs : s.val = k + 1)
    (hQ : Q.val = p.params.val.set p.len.val v) (hlen : len'.val = p.len.val + 1) :
    ParamsRepr ⟨S, Q, c, len'⟩ (init ++ [last ++ [v.val]]) := by
  have hPl : p.params.val.length = 32 := by simp
  have hSl : p.subparams.val.length = 32 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_append, List.mem_singleton] at hg
    rcases hg with hg | hg
    · exact hne g hg
    · simp [hg]
  · simp [hlen, hL, totalValues, hk]; omega
  · simp only [hlen]; omega
  · simp only [hQ, hlen]
    rw [take_set_succ _ _ _ (by omega)]
    simp [hflat]
  · intro j g hj
    rcases Nat.lt_or_ge j init.length with hlt | hge
    · have hj' : init[j]? = some g := by
        rw [List.getElem?_append_left hlt] at hj; exact hj
      rw [groupStart_append_left _ _ _ (Nat.le_of_lt hlt), hS]
      have := (groupStart_lt init hne j g hj').2
      rw [List.getElem?_set_ne (by omega)]
      exact hsub j g hj'
    · rw [List.getElem?_append_right hge] at hj
      have hj0 : j - init.length = 0 := by
        by_contra h0
        rw [List.getElem?_eq_none (by simp; omega)] at hj
        cases hj
      have hjeq : j = init.length := by omega
      subst hjeq
      simp only [hj0, List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rw [groupStart_append_left _ _ _ (Nat.le_refl _), groupStart_length, hS,
        List.getElem?_set_self (by omega)]
      simp [hs, hk]

def newGroups (gs : List (List Nat)) (k v : Nat) : List (List Nat) :=
  if k = 0 then gs ++ [[v]] else appendToLast gs v

theorem open_split (p : params.Params) (gs : List (List Nat)) (k v : Nat) (h : ParamsOpen p gs k) :
    ∃ init last, (∀ g ∈ init, g ≠ []) ∧ p.len.val = totalValues init + k ∧ last.length = k ∧
      (p.params.val.take p.len.val).map (·.val) = init.flatten ++ last ∧
      (∀ j g, init[j]? = some g →
        (p.subparams.val[groupStart init j]?).map (·.val) = some g.length) ∧
      newGroups gs k v = init ++ [last ++ [v]] := by
  obtain ⟨⟨hne, hlen, _, hflat, hsub⟩, _, hlast⟩ := h
  by_cases hk : k = 0
  · subst hk
    refine ⟨gs, [], hne, by simpa using hlen, rfl, by simpa using hflat, hsub, ?_⟩
    simp [newGroups]
  · obtain ⟨l, hl, hll⟩ := Option.map_eq_some_iff.mp (hlast hk)
    obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp hl
    refine ⟨init, l, fun g hg => hne g (by simp [hg]), ?_, hll, ?_, ?_, ?_⟩
    · simp [hlen, totalValues, hll]
    · simpa using hflat
    · intro j g hj
      have hjl : j < init.length := by
        rcases Nat.lt_or_ge j init.length with h | h
        · exact h
        · simp [List.getElem?_eq_none h] at hj
      rw [← groupStart_append_left init [l] j (Nat.le_of_lt hjl)]
      exact hsub j g (by rw [List.getElem?_append_left hjl]; exact hj)
    · simp [newGroups, hk, appendToLast]

theorem push_ok (p : params.Params) (gs : List (List Nat)) (k : Nat) (v : Std.U16)
    (h : ParamsOpen p gs k) (hl : p.len.val < 32) :
    params.Params.push p v ⦃ p' => ParamsOpen p' (newGroups gs k v.val) 0 ⦄ := by
  obtain ⟨init, last, hne, hL, hk, hflat, hsub, hng⟩ := open_split p gs k v.val h
  have hc : p.current_subparams.val = k := h.2.1
  unfold params.Params.push
  step*
  have hi1 : i1.val = k := by rw [i1_post, U8.cast_Usize_val_eq, hc]
  rw [hng]
  refine ⟨repr_core p init last k v i a a1 0#u8 i3 hne hL hk hl hflat hsub ?_ ?_ ?_ i3_post,
    by simp, by simp⟩
  · rw [a_post, Array.set_val_eq, i2_post, hi1, hL]; congr 1; omega
  · rw [i_post, hc]
  · rw [a1_post, Array.set_val_eq]

theorem extend_ok (p : params.Params) (gs : List (List Nat)) (k : Nat) (v : Std.U16)
    (h : ParamsOpen p gs k) (hl : p.len.val < 32) :
    params.Params.extend p v ⦃ p' => ParamsOpen p' (newGroups gs k v.val) (k + 1) ⦄ := by
  obtain ⟨init, last, hne, hL, hk, hflat, hsub, hng⟩ := open_split p gs k v.val h
  have hc : p.current_subparams.val = k := h.2.1
  unfold params.Params.extend
  step*
  have hi1 : i1.val = k := by rw [i1_post, U8.cast_Usize_val_eq, hc]
  rw [hng]
  refine ⟨repr_core p init last k v i a a1 i i3 hne hL hk hl hflat hsub ?_ ?_ ?_ i3_post,
    by rw [i_post, hc], fun _ => by simp [hk]⟩
  · rw [a_post, Array.set_val_eq, i2_post, hi1, hL]; congr 1; omega
  · rw [i_post, hc]
  · rw [a1_post, Array.set_val_eq]

theorem clear_open (p : params.Params) :
    ∃ p', params.Params.clear p = ok p' ∧ ParamsOpen p' [] 0 := by
  refine ⟨_, rfl, ⟨by simp, by simp [totalValues], by simp, by simp, by simp⟩, by simp, by simp⟩

theorem is_full_eq (p : params.Params) (gs : List (List Nat)) (h : ParamsRepr p gs) :
    params.Params.is_full p = ok (decide (totalValues gs = 32)) := by
  unfold params.Params.is_full params.MAX_PARAMS
  simp only [Result.ok.injEq]
  rw [← h.2.1]
  simp only [UScalar.eq_equiv]
  rfl

end AnstyleParseAdaptedProofs
