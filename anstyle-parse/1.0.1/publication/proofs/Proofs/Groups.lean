import Specs

/-!
# Facts about the parameter-group model (`groupStart`, `totalValues`, `ParamsRepr` uniqueness).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse AnstyleParseSpec

namespace AnstyleParseProofs

theorem groupStart_zero (gs : List (List Nat)) : groupStart gs 0 = 0 := by
  simp [groupStart]

theorem groupStart_cons_succ (g : List Nat) (gs : List (List Nat)) (i : Nat) :
    groupStart (g :: gs) (i + 1) = g.length + groupStart gs i := by
  simp [groupStart]

theorem totalValues_cons (g : List Nat) (gs : List (List Nat)) :
    totalValues (g :: gs) = g.length + totalValues gs := by
  simp [totalValues]

theorem length_flatten_eq (gs : List (List Nat)) : gs.flatten.length = totalValues gs := by
  simp [totalValues, List.length_flatten]

/-- Group `k` sits at offset `groupStart gs k` in the flattened list. -/
theorem flatten_slice_group : ∀ (gs : List (List Nat)) (k : Nat) (g : List Nat),
    gs[k]? = some g →
    groupStart gs k + g.length ≤ totalValues gs ∧
    groupStart gs (k + 1) = groupStart gs k + g.length ∧
    ((gs.flatten.drop (groupStart gs k)).take g.length) = g
  | [], k, g, h => by simp at h
  | g0 :: gs, 0, g, h => by
    simp at h; subst h
    simp [groupStart, totalValues]
  | g0 :: gs, k + 1, g, h => by
    simp at h
    obtain ⟨h1, h2, h3⟩ := flatten_slice_group gs k g h
    refine ⟨?_, ?_, ?_⟩
    · rw [groupStart_cons_succ, totalValues_cons]; omega
    · rw [groupStart_cons_succ, groupStart_cons_succ]; omega
    · rw [groupStart_cons_succ, List.flatten_cons, List.drop_append, List.drop_eq_nil_of_le (by omega)]
      simpa using h3

theorem groupStart_length : ∀ (gs : List (List Nat)), groupStart gs gs.length = totalValues gs
  | [] => rfl
  | g :: gs => by rw [List.length_cons, groupStart_cons_succ, groupStart_length gs, totalValues_cons]

theorem groupStart_lt_of_lt : ∀ (gs : List (List Nat)) (k : Nat), (∀ g ∈ gs, g ≠ []) →
    k < gs.length → groupStart gs k < totalValues gs
  | [], k, _, h => by simp at h
  | g :: gs, 0, hne, _ => by
    have : g ≠ [] := hne g (by simp)
    have : 0 < g.length := List.length_pos_iff.mpr this
    rw [groupStart_zero, totalValues_cons]; omega
  | g :: gs, k + 1, hne, h => by
    have := groupStart_lt_of_lt gs k (fun g' hg' => hne g' (by simp [hg'])) (by simpa using h)
    rw [groupStart_cons_succ, totalValues_cons]; omega

theorem groupStart_le : ∀ (gs : List (List Nat)) (k : Nat), groupStart gs k ≤ totalValues gs
  | [], k => by simp [groupStart, totalValues]
  | g :: gs, 0 => by rw [groupStart_zero]; omega
  | g :: gs, k + 1 => by
    have := groupStart_le gs k
    rw [groupStart_cons_succ, totalValues_cons]; omega

theorem totalValues_eq_zero (gs : List (List Nat)) (hne : ∀ g ∈ gs, g ≠ []) :
    totalValues gs = 0 ↔ gs = [] := by
  constructor
  · intro h
    cases gs with
    | nil => rfl
    | cons g gs =>
      have := groupStart_lt_of_lt (g :: gs) 0 hne (by simp)
      omega
  · intro h; subst h; rfl

/-- Uniqueness of the abstraction given the same flattened values and group-length slots. -/
theorem groups_unique : ∀ (gs gs' : List (List Nat)) (f : Nat → Option Nat),
    (∀ g ∈ gs, g ≠ []) → (∀ g ∈ gs', g ≠ []) →
    gs.flatten = gs'.flatten →
    (∀ i g, gs[i]? = some g → f (groupStart gs i) = some g.length) →
    (∀ i g, gs'[i]? = some g → f (groupStart gs' i) = some g.length) →
    gs = gs'
  | [], [], _, _, _, _, _, _ => rfl
  | [], g' :: gs', _, _, hne', hfl, _, _ => by
    have : g' ≠ [] := hne' g' (by simp)
    simp at hfl; exact absurd hfl.1 this
  | g :: gs, [], _, hne, _, hfl, _, _ => by
    have : g ≠ [] := hne g (by simp)
    simp at hfl; exact absurd hfl.1 this
  | g :: gs, g' :: gs', f, hne, hne', hfl, hf, hf' => by
    have e1 := hf 0 g rfl
    have e2 := hf' 0 g' rfl
    rw [groupStart_zero] at e1 e2
    have hlen : g.length = g'.length := by
      rw [e1] at e2; exact Option.some.inj e2
    simp only [List.flatten_cons] at hfl
    have hgg : g = g' := by
      have := congrArg (List.take g.length) hfl
      simp [hlen] at this; exact this
    subst hgg
    have hrest : gs.flatten = gs'.flatten := List.append_cancel_left hfl
    have := groups_unique gs gs' (fun n => f (g.length + n))
      (fun x hx => hne x (by simp [hx])) (fun x hx => hne' x (by simp [hx])) hrest
      (fun i x hx => by have := hf (i + 1) x (by simpa using hx); rwa [groupStart_cons_succ] at this)
      (fun i x hx => by have := hf' (i + 1) x (by simpa using hx); rwa [groupStart_cons_succ] at this)
    rw [this]

end AnstyleParseProofs
