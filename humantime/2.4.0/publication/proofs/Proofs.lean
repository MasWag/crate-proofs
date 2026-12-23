import Humantime
import Specs

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeDefaultProofs
open humantime HumantimeDefaultSpec

/-- Private helper `date::is_leap_year`: succeeds with the Gregorian rule for every `u64`. -/
theorem isLeapYear (y : U64) : date.is_leap_year y ⦃ b => b = isLeap y.val ⦄ := by
  unfold date.is_leap_year isLeap
  step*
  all_goals (simp_all; try omega)

/-- `<TimestampError as PartialEq>::eq` succeeds and returns `true` exactly for equal variants. -/
theorem timestampErrorEq (a b : date.Error) :
    date.Error.Insts.CoreCmpPartialEqError.eq a b ⦃ r => (r = true ↔ a = b) ⦄ := by
  cases a <;> cases b <;> simp [date.Error.Insts.CoreCmpPartialEqError.eq, read_discriminant, date.Error.read_discriminant] <;> decide +kernel

/-- `<TimestampError as Clone>::clone` returns its argument. -/
theorem timestampErrorClone (a : date.Error) :
    date.Error.Insts.CoreCloneClone.clone a ⦃ r => r = a ⦄ := by
  simp [date.Error.Insts.CoreCloneClone.clone]

end HumantimeDefaultProofs
