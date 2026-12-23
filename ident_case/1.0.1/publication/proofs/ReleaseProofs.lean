import IdentCase

/-!
# Default profile: contracts D1–D3 on the unchanged release bodies

The statements are those of the frozen specification (`../specification.md`,
copied from the adapted profile's specification, section "Default profile").
They are total-success statements about the generated translation of the
crates.io release bodies of `Default::default`, derived `PartialEq::eq` and
derived `Clone::clone` for `RenameRule`.
-/

open Aeneas Aeneas.Std

namespace IdentCaseProofs

/-- D1: `RenameRule::default()` returns `RenameRule::None`. -/
theorem default_is_none :
    ident_case.RenameRule.Insts.CoreDefaultDefault.default = .ok ident_case.RenameRule.None := rfl

/-- D2: the derived `PartialEq::eq` always succeeds and returns `true` exactly for equal rules. -/
theorem eq_iff (a b : ident_case.RenameRule) :
    ∃ r, ident_case.RenameRule.Insts.CoreCmpPartialEqRenameRule.eq a b = .ok r ∧ (r = true ↔ a = b) := by
  refine ⟨_, rfl, ?_⟩
  cases a <;> cases b <;> simp [read_discriminant, ident_case.RenameRule.read_discriminant] <;> decide

/-- D3: the derived `Clone::clone` returns the same rule. -/
theorem clone_id (a : ident_case.RenameRule) :
    ident_case.RenameRule.Insts.CoreCloneClone.clone a = .ok a := rfl

end IdentCaseProofs
