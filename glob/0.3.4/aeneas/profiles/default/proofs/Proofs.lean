import Glob
import GlobSpec

/-! Release-body proofs (default profile): `MatchOptions` constructors and
derived traits. -/

open Aeneas Aeneas.Std
open glob

namespace GlobDefaultProofs

def optOf (o : MatchOptions) : GlobSpec.Options :=
  { caseSensitive := o.case_sensitive, requireLiteralSeparator := o.require_literal_separator,
    requireLiteralLeadingDot := o.require_literal_leading_dot }

/-- `MatchOptions::new()` (C4). -/
theorem match_options_new :
    ∃ o, MatchOptions.new = .ok o ∧ optOf o = GlobSpec.Options.new := ⟨_, rfl, rfl⟩

/-- `<MatchOptions as Default>::default()` (C4). -/
theorem match_options_default :
    ∃ o, MatchOptions.Insts.CoreDefaultDefault.default = .ok o ∧ optOf o = GlobSpec.Options.default := by
  refine ⟨{ case_sensitive := false, require_literal_separator := false, require_literal_leading_dot := false }, ?_, rfl⟩
  unfold MatchOptions.Insts.CoreDefaultDefault.default
  simp [core.default.DefaultBool.default]

/-- `<MatchOptions as Clone>::clone` (C5). -/
theorem match_options_clone (a : MatchOptions) :
    ∃ o, MatchOptions.Insts.CoreCloneClone.clone a = .ok o ∧ o = a := ⟨a, rfl, rfl⟩

/-- `<MatchOptions as PartialEq>::eq` (C5). -/
theorem match_options_eq (a b : MatchOptions) :
    ∃ r, MatchOptions.Insts.CoreCmpPartialEqMatchOptions.eq a b = .ok r ∧
      r = decide (optOf a = optOf b) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  unfold MatchOptions.Insts.CoreCmpPartialEqMatchOptions.eq
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp [optOf]

end GlobDefaultProofs
