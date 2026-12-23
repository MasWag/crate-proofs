import Proofs.Basic

/-! Code-point model of the adapted glob core and specs of the small helpers.
The model is a proof device; which generated functions are proved equal to it,
and which model parts are related to the independent `GlobSpec`, is recorded in
`theorems.json` and `api-inventory.md`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP
open glob

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace GlobProofs

/-! ## Model types -/

inductive MCS where
  | single (c : Nat)
  | range (a b : Nat)
deriving DecidableEq, Repr

inductive MTok where
  | char (c : Nat)
  | anyChar
  | anySeq
  | anyRec
  | within (l : List MCS)
  | except (l : List MCS)
deriving DecidableEq, Repr

def csOf : adapted.CharSpecifierAdapted → MCS
  | .SingleChar c => .single c.val
  | .CharRange a b => .range a.val b.val

def tokOf : adapted.PatternTokenAdapted → MTok
  | .Char c => .char c.val
  | .AnyChar => .anyChar
  | .AnySequence => .anySeq
  | .AnyRecursiveSequence => .anyRec
  | .AnyWithin v => .within (v.val.map csOf)
  | .AnyExcept v => .except (v.val.map csOf)

def toksOf (v : List adapted.PatternTokenAdapted) : List MTok := v.map tokOf

/-! ## Model functions -/

def lowerM (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
def upperM (c : Nat) : Nat := if 97 ≤ c ∧ c ≤ 122 then c - 32 else c

def charsEqM (a b : Nat) (cs : Bool) : Bool :=
  if cs then decide (a = b)
  else if a ≤ 127 ∧ b ≤ 127 then decide (lowerM a = lowerM b) else decide (a = b)

def rangeHitM (cs : Bool) (s e c : Nat) : Bool :=
  (!cs && decide (c ≤ 127) && decide (s ≤ 127) && decide (e ≤ 127)
      && decide (lowerM s ≠ upperM (lowerM s)) && decide (lowerM e ≠ upperM (lowerM e))
      && decide (lowerM s ≤ lowerM c) && decide (lowerM c ≤ lowerM e))
    || (decide (s ≤ c) && decide (c ≤ e))

def hitM (cs : Bool) (c : Nat) : MCS → Bool
  | .single s => charsEqM c s cs
  | .range s e => rangeHitM cs s e c

def inSpecsM (l : List MCS) (c : Nat) (cs : Bool) : Bool := l.any (hitM cs c)

def blockedM (c : Nat) (fs : Bool) (o : MatchOptions) : Bool :=
  (o.require_literal_separator && decide (c = 47)) || (fs && o.require_literal_leading_dot && decide (c = 46))

def acceptsM (t : MTok) (c : Nat) (fs : Bool) (o : MatchOptions) : Bool :=
  match t with
  | .anyChar => !blockedM c fs o
  | .within l => !blockedM c fs o && inSpecsM l c o.case_sensitive
  | .except l => !blockedM c fs o && !inSpecsM l c o.case_sensitive
  | .char c2 => charsEqM c c2 o.case_sensitive
  | _ => false

def isStarM : MTok → Bool
  | .anySeq => true
  | .anyRec => true
  | _ => false

/-! ## Helper specs -/

@[step] theorem is_separator_spec (c : U32) :
    adapted.is_separator_adapted c ⦃ b => b = decide (c.val = 47) ⦄ := by
  unfold adapted.is_separator_adapted
  apply (spec_ok _).mpr
  simp only [adapted.SEP]
  by_cases h : c.val = 47
  · have : c = 47#u32 := by scalar_tac
    simp [this, h]
  · have : c ≠ 47#u32 := by intro e; apply h; rw [e]; rfl
    simp [this, h]

@[step] theorem is_ascii_spec (c : U32) :
    adapted.is_ascii_adapted c ⦃ b => b = decide (c.val ≤ 127) ⦄ := by
  unfold adapted.is_ascii_adapted
  apply (spec_ok _).mpr
  by_cases h : c.val ≤ 127
  · have : c ≤ 127#u32 := by scalar_tac
    simp [this, h]
  · have : ¬ c ≤ 127#u32 := by scalar_tac
    simp [this, h]

@[step] theorem lower_spec (c : U32) :
    adapted.to_ascii_lowercase_adapted c ⦃ r => r.val = lowerM c.val ⦄ := by
  unfold adapted.to_ascii_lowercase_adapted lowerM
  step*

@[step] theorem upper_spec (c : U32) :
    adapted.to_ascii_uppercase_adapted c ⦃ r => r.val = upperM c.val ⦄ := by
  unfold adapted.to_ascii_uppercase_adapted upperM
  step*

@[step] theorem eq_ignore_spec (a b : U32) :
    adapted.eq_ignore_ascii_case_adapted a b ⦃ r => r = decide (lowerM a.val = lowerM b.val) ⦄ := by
  unfold adapted.eq_ignore_ascii_case_adapted
  step*

@[step] theorem chars_eq_spec (a b : U32) (cs : Bool) :
    adapted.chars_eq_adapted a b cs ⦃ r => r = charsEqM a.val b.val cs ⦄ := by
  unfold adapted.chars_eq_adapted charsEqM
  step*

theorem lowerM_le (c : Nat) (h : c ≤ 127) : lowerM c ≤ 127 := by unfold lowerM; split <;> omega

@[step] theorem range_hit_spec (s e c : U32) (cs : Bool) :
    adapted.range_hit_adapted s e c cs ⦃ r => r = rangeHitM cs s.val e.val c.val ⦄ := by
  unfold adapted.range_hit_adapted
  step*
  all_goals simp only [UScalar.le_equiv, UScalar.lt_equiv, ge_iff_le, gt_iff_lt, bne_iff_ne, ne_eq,
    UScalar.neq_to_neq_val] at *
  all_goals (try rw [i_post] at i2_post)
  all_goals (try rw [i1_post] at i3_post)
  all_goals (try subst_vars)
  all_goals (apply Bool.eq_iff_iff.mpr)
  all_goals simp only [rangeHitM, Bool.false_and, Bool.true_and, Bool.and_true, Bool.and_false, Bool.false_or,
    Bool.or_false, Bool.true_or, Bool.or_true, Bool.not_true, Bool.not_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.not_false, Bool.not_true, Bool.true_eq_false, Bool.false_eq_true, true_iff, false_iff,
    iff_true, iff_false, ne_eq, Bool.not_eq_false, true_and, and_true, false_and, and_false, Bool.not_eq_eq_eq_not, not_not] at *
  all_goals omega

@[step] theorem specifier_hit_spec (x : adapted.CharSpecifierAdapted) (c : U32) (o : MatchOptions) :
    adapted.specifier_hit_adapted x c o ⦃ r => r = hitM o.case_sensitive c.val (csOf x) ⦄ := by
  unfold adapted.specifier_hit_adapted
  cases x <;> step* <;> simp [csOf, hitM, *]

theorem inSpecsM_drop (l : List adapted.CharSpecifierAdapted) (i : Nat) (h : i < l.length) (c : Nat) (cs : Bool) :
    inSpecsM ((l.drop i).map csOf) c cs = (hitM cs c (csOf l[i]) || inSpecsM ((l.drop (i+1)).map csOf) c cs) := by
  have e : (l.drop i).map csOf = csOf l[i] :: (l.drop (i+1)).map csOf := by
    rw [List.drop_eq_getElem_cons h]; rfl
  simp only [inSpecsM, e, List.any_cons]

@[step] theorem in_char_specifiers_spec (specs : Slice adapted.CharSpecifierAdapted) (c : U32) (o : MatchOptions) :
    adapted.in_char_specifiers_adapted specs c o ⦃ b => b = inSpecsM (specs.val.map csOf) c.val o.case_sensitive ⦄ := by
  unfold adapted.in_char_specifiers_adapted adapted.in_char_specifiers_adapted_loop
  apply loop.spec_decr_nat (fun i : Usize => specs.length - i.val)
    (fun i => i.val ≤ specs.length ∧ inSpecsM (specs.val.map csOf) c.val o.case_sensitive
        = inSpecsM ((specs.val.drop i.val).map csOf) c.val o.case_sensitive)
  · rintro i ⟨hle, hinv⟩
    unfold adapted.in_char_specifiers_adapted_loop.body
    step*
    · rw [hinv, inSpecsM_drop _ _ (by scalar_tac)]; simp_all
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hinv, inSpecsM_drop _ _ (by scalar_tac)]; simp_all
    · have : i.val = specs.length := by scalar_tac
      rw [hinv, this, List.drop_eq_nil_of_le (Nat.le_refl _)]
      simp [inSpecsM]
  · exact ⟨by scalar_tac, by simp⟩

end GlobProofs
