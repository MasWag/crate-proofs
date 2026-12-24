import Proofs.Tables
import Spec.Contracts

/-! Public-contract theorems for the adapted numeric classifiers. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace unicode_xid.proofs

/-- On ASCII, Unicode 16.0.0 `XID_Start` holds exactly for ASCII letters. -/
theorem ascii_xidStart : ∀ n, n < 128 →
    UnicodeXidSpec.xidStart n = decide ((0x61 ≤ n ∧ n ≤ 0x7a) ∨ (0x41 ≤ n ∧ n ≤ 0x5a)) := by
  decide +kernel

/-- On ASCII, Unicode 16.0.0 `XID_Continue` holds exactly for ASCII letters,
digits and `_`. -/
theorem ascii_xidContinue : ∀ n, n < 128 →
    UnicodeXidSpec.xidContinue n = decide ((0x61 ≤ n ∧ n ≤ 0x7a) ∨ (0x41 ≤ n ∧ n ≤ 0x5a) ∨
      (0x30 ≤ n ∧ n ≤ 0x39) ∨ n = 0x5f) := by
  decide +kernel

/-- Contract A1: the adapted `is_xid_start` classifier succeeds on every `u32`
and returns Unicode 16.0.0 `XID_Start` membership. -/
theorem is_xid_start_u32_spec : UnicodeXidContracts.IsXidStartContract adapted.is_xid_start_u32 := by
  intro c
  unfold adapted.is_xid_start_u32
  have hA := ascii_xidStart c.val
  split_ifs <;> first
    | exact XID_Start_spec c
    | (rw [hA (by scalar_tac)]; simp only [decide_eq_true_eq, decide_eq_false_iff_not, ok.injEq]
       first | (symm; simp only [decide_eq_true_eq]; scalar_tac)
             | (symm; simp only [decide_eq_false_iff_not]; scalar_tac))

/-- Contract A2: the adapted `is_xid_continue` classifier succeeds on every
`u32` and returns Unicode 16.0.0 `XID_Continue` membership. -/
theorem is_xid_continue_u32_spec :
    UnicodeXidContracts.IsXidContinueContract adapted.is_xid_continue_u32 := by
  intro c
  unfold adapted.is_xid_continue_u32
  have hA := ascii_xidContinue c.val
  split_ifs <;> first
    | exact XID_Continue_spec c
    | (rw [hA (by scalar_tac)]; simp only [decide_eq_true_eq, decide_eq_false_iff_not, ok.injEq]
       first | (symm; simp only [decide_eq_true_eq]; scalar_tac)
             | (symm; simp only [decide_eq_false_iff_not]; scalar_tac))

end unicode_xid.proofs
