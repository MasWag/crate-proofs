import Proofs.TimestampHelpers

open Aeneas Aeneas.Std Aeneas.Std.WP

set_option maxHeartbeats 2000000

namespace HumantimeProofs
open humantime HumantimeSpec

theorem ts_yearLength_eq (y : Nat) : yearLength y = 365 + (if isLeap y then 1 else 0) := by
  unfold yearLength; split <;> simp

theorem ts_isLeap_iff (y : Nat) : isLeap y = true ↔ (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)) := by
  unfold isLeap; simp; omega

/-- Days before year `y` by the parser's closed formula (proved from the
summation definition of the model). -/
theorem ts_daysInFirstYears (k : Nat) :
    daysInFirstYears k = 365 * k + ((1969 + k) / 4 - (1969 + k) / 100 + (1969 + k) / 400) - 477 := by
  induction k with
  | zero => simp [daysInFirstYears]
  | succ k ih =>
    simp only [daysInFirstYears, ih, ts_yearLength_eq]
    rw [show 1969 + (k + 1) = 1970 + k by omega]
    have hm : 477 ≤ (1969 + k) / 4 - (1969 + k) / 100 + (1969 + k) / 400 := by omega
    split
    · rename_i h; rw [ts_isLeap_iff] at h; omega
    · rename_i h; rw [ts_isLeap_iff] at h; omega

theorem ts_daysBeforeYear (y : Nat) (h : 1970 ≤ y) :
    daysBeforeYear y = (y - 1970) * 365 + (((y - 1) - 1968) / 4 - ((y - 1) - 1900) / 100 + ((y - 1) - 1600) / 400) := by
  unfold daysBeforeYear
  rw [ts_daysInFirstYears]
  rw [show 1969 + (y - 1970) = y - 1 by omega]
  omega

theorem ts_daysBeforeMonth (y m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) :
    daysBeforeMonth y m =
      [0, 31, 59, 90, 120, 151, 181, 212, 243, 273, 304, 334].getD (m - 1) 0 +
        (if isLeap y ∧ 2 < m then 1 else 0) := by
  interval_cases m <;> simp [daysBeforeMonth, daysInMonth] <;> split <;> simp_all

/-- `civil_days_adapted` for the years the parser can reach after its range check. -/
theorem civil_days_spec (year month day : U64) (hy1 : 1970 ≤ year.val) (hy2 : year.val ≤ 9999) :
    date.civil_days_adapted year month day ⦃ r =>
      (1 ≤ month.val ∧ month.val ≤ 12 ∧ 1 ≤ day.val ∧ day.val ≤ daysInMonth year.val month.val →
        ∃ v : U64, r = .Ok v ∧ v.val = daysFromCivil year.val month.val day.val) ∧
      (¬ (1 ≤ month.val ∧ month.val ≤ 12 ∧ 1 ≤ day.val ∧ day.val ≤ daysInMonth year.val month.val) →
        r = .Err .OutOfRange) ⦄ := by
  have hdby := ts_daysBeforeYear year.val hy1
  unfold date.civil_days_adapted
  apply spec_bind (is_leap_year_spec year); intro leap hleap
  subst hleap
  by_cases hl : isLeap year.val = true
  · simp only [hl, ite_true, ite_false]
    step*
    all_goals first
      | (refine ⟨fun h => ?_, fun _ => trivial⟩; exfalso; simp [daysInMonth, hl] at h; scalar_tac)
      | ((try split_ifs) <;> (try (exfalso; scalar_tac)) <;> (try step*) <;>
          (refine ⟨fun _ _ _ _ => ⟨_, rfl, ?_⟩, fun hn => (hn ⟨by simp, by simp, by scalar_tac,
              by simp only [daysInMonth, hl]; simp; scalar_tac⟩).elim⟩
           simp only [daysFromCivil, hdby]
           rw [ts_daysBeforeMonth _ _ (by norm_num) (by norm_num)]
           simp [hl]
           scalar_tac))
  · simp only [hl, ite_true, ite_false, Bool.false_eq_true]
    step*
    all_goals first
      | (refine ⟨fun h => ?_, fun _ => trivial⟩; exfalso; simp [daysInMonth, hl] at h; scalar_tac)
      | ((try split_ifs) <;> (try (exfalso; scalar_tac)) <;> (try step*) <;>
          (refine ⟨fun _ _ _ _ => ⟨_, rfl, ?_⟩, fun hn => (hn ⟨by simp, by simp, by scalar_tac,
              by simp only [daysInMonth, hl]; simp; scalar_tac⟩).elim⟩
           simp only [daysFromCivil, hdby]
           rw [ts_daysBeforeMonth _ _ (by norm_num) (by norm_num)]
           simp [hl]
           scalar_tac))

end HumantimeProofs
