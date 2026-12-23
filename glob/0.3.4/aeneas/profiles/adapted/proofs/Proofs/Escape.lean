import Proofs.ParseSpec
import Proofs.Match

/-! Escape round trip (C3): `Pattern::new(&Pattern::escape(s))` succeeds and, under
case-sensitive options without the literal-separator/leading-dot flags (in
particular `MatchOptions::new()`), matches exactly `s`. Proved for the spec
(`GlobSpec.parse`/`Matches`) and for the release-algorithm models (`pmodel`/`mfM`). -/

open GlobSpec
open glob

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace GlobProofs

abbrev special (c : Char) : Prop := c = '?' ∨ c = '*' ∨ c = '[' ∨ c = ']'

/-- Spec tokens of an escaped string. -/
def escToks : List Char → List Tok
  | [] => []
  | c :: s => (if special c then Tok.within [SetItem.single c] else Tok.lit c) :: escToks s

theorem parse_escape (s : List Char) : ∀ pos cs, parseFrom pos cs (escape s) = .ok (escToks s) := by
  induction s with
  | nil => intro pos cs; simp [escape, escToks, pf_nil]
  | cons c s ih =>
    intro pos cs
    by_cases h : special c
    · have h' : c = '?' ∨ c = '*' ∨ c = '[' ∨ c = ']' := h
      simp only [escape, if_pos h', escToks, if_pos h]
      rw [pf_br]
      have hne : c ≠ '!' := by rcases h' with rfl | rfl | rfl | rfl <;> decide
      have hb : bracket (c :: ']' :: escape s) = some (false, [c], escape s) := by
        rw [bracket]
        · simp [hne, splitClose]
        · intro _ _ e; exact absurd e hne
      rw [hb]
      simp only [Bool.false_eq_true, if_false, ih]
      simp [setItems, Functor.map, Except.map]
    · have h' : ¬ (c = '?' ∨ c = '*' ∨ c = '[' ∨ c = ']') := h
      simp only [escape, if_neg h', escToks, if_neg h]
      have h1 : c ≠ '?' := fun e => h' (Or.inl e)
      have h2 : c ≠ '*' := fun e => h' (Or.inr (Or.inl e))
      have h3 : c ≠ '[' := fun e => h' (Or.inr (Or.inr (Or.inl e)))
      rw [pf_lit _ _ _ _ h1 h2 h3, ih]
      simp [Functor.map, Except.map]

/-- Spec side of C3 (documented guarantee, strengthened to every option value
with `case_sensitive = true` and both literal flags off). -/
theorem special_toNat (c : Char) (h : special c) : c.toNat ≠ 47 ∧ c.toNat ≠ 46 := by
  rcases h with rfl | rfl | rfl | rfl <;> decide

theorem matches_escToks (o : Options) (hcs : o.caseSensitive = true) :
    ∀ (s : List Char) (ps : Bool) (t : List Char), Matches o ps (escToks s) t ↔ t = s := by
  intro s
  induction s with
  | nil =>
    intro ps t; constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil ps
  | cons c s ih =>
    intro ps t
    have hw : ∀ ps, special c → wildOk o ps c = true := by
      intro ps hc
      have hs : c ≠ '/' ∧ c ≠ '.' := by rcases hc with rfl | rfl | rfl | rfl <;> decide
      simp [wildOk, leadingDot, hs.1, hs.2]
    by_cases h : special c
    · simp only [escToks, if_pos h]
      constructor
      · intro hm
        cases hm with
        | within _ hin hrest =>
          rename_i d t'
          simp [inSet, caseVariants, hcs, SetItem.has] at hin
          rw [(ih _ _).mp hrest, hin]
      · rintro rfl
        exact .within (hw _ h) (by simp [inSet, caseVariants, hcs, SetItem.has]) ((ih _ _).mpr rfl)
    · simp only [escToks, if_neg h]
      constructor
      · intro hm
        cases hm with
        | lit hc hrest =>
          rename_i d t'
          simp [charEq, caseVariants, hcs] at hc
          rw [(ih _ _).mp hrest, hc]
      · rintro rfl
        exact .lit (by simp [charEq, caseVariants, hcs]) ((ih _ _).mpr rfl)

theorem escape_guarantee_doc : EscapeGuaranteeDoc := by
  intro s
  exact ⟨escToks s, parse_escape s 0 true, fun t => matches_escToks Options.new rfl s true t⟩

/-- C3′ (spec): the escape guarantee for every option value with `case_sensitive = true`. -/
theorem escape_guarantee_case_sensitive : EscapeGuaranteeCaseSensitive := by
  intro o hcs s
  exact ⟨escToks s, parse_escape s 0 true, fun t => matches_escToks o hcs s true t⟩

theorem escape_guarantee_cs (o : Options) (hcs : o.caseSensitive = true) (s : List Char) :
    ∃ toks, parse (escape s) = .ok toks ∧ ∀ t, Matches o true toks t ↔ t = s :=
  ⟨escToks s, parse_escape s 0 true, fun t => matches_escToks o hcs s true t⟩

/-! ### Release-algorithm models on escaped input -/

def escMToks (s : List Char) : List MTok := (escToks s).map fun
  | .lit c => .char c.toNat
  | .within items => .within (items.map itemOf)
  | _ => .anyChar

theorem compile_escToks (s : List Char) : ∀ toks isRec hm, ∃ hm',
    compileFrom (toks, isRec, hm) (escToks s) = (toks ++ escMToks s, isRec, hm') := by
  induction s with
  | nil => intro toks isRec hm; exact ⟨hm, by simp [compileFrom, escToks, escMToks]⟩
  | cons c s ih =>
    intro toks isRec hm
    by_cases h : special c
    · obtain ⟨hm', e⟩ := ih (toks ++ [.within [MCS.single c.toNat]]) isRec true
      refine ⟨hm', ?_⟩
      simp only [compileFrom, escToks, if_pos h, List.foldl_cons] at e ⊢
      simp only [stepTok, List.map_cons, List.map_nil, itemOf] at e ⊢
      rw [e]; simp [escMToks, escToks, h, itemOf]
    · obtain ⟨hm', e⟩ := ih (toks ++ [.char c.toNat]) isRec hm
      refine ⟨hm', ?_⟩
      simp only [compileFrom, escToks, if_neg h, List.foldl_cons] at e ⊢
      simp only [stepTok] at e ⊢
      rw [e]; simp [escMToks, escToks, h]

/-- The release-algorithm matcher on escaped tokens, under case-sensitive
options without the literal flags, matches exactly the escaped string. -/
theorem mfM_escMToks (o : MatchOptions) (hcs : o.case_sensitive = true) :
    ∀ (s : List Char) (fs : Bool) (t : List Nat), mfM o (escMToks s) fs t = .Match ↔ t = cpOf s := by
  intro s
  induction s with
  | nil =>
    intro fs t
    simp only [escMToks, escToks, List.map_nil, mfM_nil, cpOf, List.map_nil]
    split <;> simp_all
  | cons c s ih =>
    intro fs t
    have hcons : escMToks (c :: s) =
        (if special c then MTok.within [MCS.single c.toNat] else MTok.char c.toNat) :: escMToks s := by
      by_cases h : special c <;> simp [escMToks, escToks, h, itemOf]
    rw [hcons, mfM_cons]
    have hns : isStarM (if special c then MTok.within [MCS.single c.toNat] else MTok.char c.toNat) = false := by
      split <;> rfl
    rw [if_neg (by rw [hns]; simp)]
    cases t with
    | nil => simp [cpOf]
    | cons d t =>
      have hacc : acceptsM (if special c then MTok.within [MCS.single c.toNat] else MTok.char c.toNat) d fs o =
          decide (d = c.toNat) := by
        split
        · rename_i hsp
          have := special_toNat c hsp
          by_cases hd : d = c.toNat
          · subst hd; simp [acceptsM, blockedM, inSpecsM, hitM, charsEqM, hcs, this.1, this.2]
          · simp [acceptsM, blockedM, inSpecsM, hitM, charsEqM, hcs, hd]
        · simp [acceptsM, charsEqM, hcs]
      simp only [hacc, cpOf, List.map_cons, List.cons.injEq]
      by_cases hd : d = c.toNat
      · simp only [hd, decide_true, ↓reduceIte, true_and]
        exact ih _ t
      · simp [hd]

end GlobProofs
