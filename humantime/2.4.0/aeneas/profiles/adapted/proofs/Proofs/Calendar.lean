import Spec
import Mathlib.Tactic

/-! Calendar arithmetic: the 400/100/4-year cycle decomposition used by the
formatter and the summation calendar of the specification model. -/

namespace CivilMath

def L (n : Int) : Int := n / 4 - n / 100 + n / 400

def daysToMar1 (Y : Int) : Int := 365 * (Y - 1970) + L Y - 477 + 59

theorem key (qc c q y : Int) (hc0 : 0 ≤ c) (hc1 : c ≤ 3) (hq0 : 0 ≤ q) (hq1 : q ≤ 24)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 3) :
    daysToMar1 (2000 + (y + 4 * q + 100 * c + 400 * qc)) - 11017 =
      146097 * qc + 36524 * c + 1461 * q + 365 * y := by
  simp only [daysToMar1, L]
  omega

theorem cap100 (x : Int) (h0 : 0 ≤ x) (h1 : x < 146097) :
    let k := if x / 36524 = 4 then 3 else x / 36524
    0 ≤ k ∧ k ≤ 3 ∧ 0 ≤ x - k * 36524 ∧ x - k * 36524 ≤ 36524 ∧
      (x - k * 36524 = 36524 → k = 3) := by
  intro k; simp only [k]; split_ifs <;> omega

theorem cap4 (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 36524) :
    let k := if x / 1461 = 25 then 24 else x / 1461
    0 ≤ k ∧ k ≤ 24 ∧ 0 ≤ x - k * 1461 ∧ x - k * 1461 ≤ 1460 ∧
      (x - k * 1461 = 1460 ∧ k = 24 → x = 36524) := by
  intro k; simp only [k]; split_ifs <;> omega

theorem cap1 (x : Int) (h0 : 0 ≤ x) (h1 : x ≤ 1460) :
    let k := if x / 365 = 4 then 3 else x / 365
    0 ≤ k ∧ k ≤ 3 ∧ 0 ≤ x - k * 365 ∧ x - k * 365 ≤ 365 ∧
      (x - k * 365 = 365 → x = 1460) := by
  intro k; simp only [k]; split_ifs <;> omega

theorem cycles (qc r : Int) (hr0 : 0 ≤ r) (hr1 : r < 146097) :
    let c := if r / 36524 = 4 then 3 else r / 36524
    let r1 := r - c * 36524
    let q := if r1 / 1461 = 25 then 24 else r1 / 1461
    let r2 := r1 - q * 1461
    let y := if r2 / 365 = 4 then 3 else r2 / 365
    let r3 := r2 - y * 365
    let yp := y + 4 * q + 100 * c + 400 * qc
    146097 * qc + r = daysToMar1 (2000 + yp) - 11017 + r3 ∧ 0 ≤ r3 ∧ r3 < 366 ∧
      (r3 = 365 → (2001 + yp) % 4 = 0 ∧ ((2001 + yp) % 100 ≠ 0 ∨ (2001 + yp) % 400 = 0)) := by
  intro c r1 q r2 y r3 yp
  obtain ⟨hc0, hc1, hr10, hr11, hr1e⟩ := cap100 r hr0 hr1
  obtain ⟨hq0, hq1, hr20, hr21, hr2e⟩ := cap4 r1 hr10 hr11
  obtain ⟨hy0, hy1, hr30, hr31, hr3e⟩ := cap1 r2 hr20 hr21
  have hk := key qc c q y hc0 hc1 hq0 hq1 hy0 hy1
  refine ⟨?_, hr30, by omega, ?_⟩
  · simp only [yp, r3, r2, r1] at hk ⊢; omega
  · intro h365
    have e2 : r2 = 1460 := hr3e h365
    have hy3 : y = 3 := by simp only [r3] at h365; omega
    simp only [yp]
    by_cases hq24 : q = 24
    · have e1 : r1 = 36524 := hr2e ⟨e2, hq24⟩
      have hc3 : c = 3 := hr1e e1
      rw [hy3, hq24, hc3]; omega
    · have hq' : q < 24 := by omega
      rw [hy3]; omega

end CivilMath


namespace HumantimeProofs
open HumantimeSpec

theorem yearLength_eq (y : Nat) : yearLength y = 365 + (if isLeap y then 1 else 0) := by
  unfold yearLength; split <;> simp

theorem isLeap_iff (y : Nat) : isLeap y = true ↔ (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)) := by
  unfold isLeap; simp; omega

/-- Closed form of the number of leap years among `1..n`. -/
def leapCount (n : Nat) : Nat := n / 4 - n / 100 + n / 400

theorem leapCount_succ (n : Nat) :
    leapCount (n + 1) = leapCount n + (if isLeap (n + 1) then 1 else 0) := by
  unfold leapCount
  split
  · rename_i h; rw [isLeap_iff] at h; omega
  · rename_i h; rw [isLeap_iff] at h; omega

theorem daysInFirstYears_closed (k : Nat) :
    daysInFirstYears k = 365 * k + leapCount (1969 + k) - leapCount 1969 := by
  induction k with
  | zero => simp [daysInFirstYears]
  | succ k ih =>
    simp only [daysInFirstYears, ih, yearLength_eq]
    have := leapCount_succ (1969 + k)
    have hm : leapCount 1969 ≤ leapCount (1969 + k) := by unfold leapCount; omega
    rw [show 1969 + (k + 1) = 1969 + k + 1 by omega, this, show 1969 + k + 1 = 1970 + k by omega]
    split <;> omega

theorem daysBeforeYear_closed (y : Nat) (h : 1970 ≤ y) :
    daysBeforeYear y =
      (y - 1970) * 365 + ((y - 1) / 4 - 492) - ((y - 1) / 100 - 19) + ((y - 1) / 400 - 4) := by
  unfold daysBeforeYear
  rw [daysInFirstYears_closed]
  unfold leapCount
  rw [show 1969 + (y - 1970) = y - 1 by omega]
  omega


theorem daysBeforeYear_succ (y : Nat) (h : 1970 ≤ y) :
    daysBeforeYear (y + 1) = daysBeforeYear y + yearLength y := by
  unfold daysBeforeYear
  rw [show y + 1 - 1970 = (y - 1970) + 1 by omega]
  simp only [daysInFirstYears]
  rw [show 1970 + (y - 1970) = y by omega]

theorem daysBeforeYear_mono (y y' : Nat) (h : 1970 ≤ y) (hy : y ≤ y') :
    daysBeforeYear y + (y' - y) * 365 ≤ daysBeforeYear y' := by
  induction y', hy using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [daysBeforeYear_succ n (by omega), yearLength_eq]
    rw [show n + 1 - y = (n - y) + 1 by omega]
    split <;> nlinarith

theorem daysInMonth_pos (y m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) : 28 ≤ daysInMonth y m := by
  unfold daysInMonth
  interval_cases m <;> simp <;> split <;> omega

theorem daysBeforeMonth_succ (y m : Nat) (h : 1 ≤ m) :
    daysBeforeMonth y (m + 1) = daysBeforeMonth y m + daysInMonth y m := by
  cases m with
  | zero => omega
  | succ m => rfl

theorem daysBeforeMonth_13 (y : Nat) : daysBeforeMonth y 13 = yearLength y := by
  simp [daysBeforeMonth, daysInMonth, yearLength]; split <;> simp

theorem daysBeforeMonth_mono (y m m' : Nat) (h : 1 ≤ m) (hm : m ≤ m') (hm' : m' ≤ 13) :
    daysBeforeMonth y m + (m' - m) * 28 ≤ daysBeforeMonth y m' := by
  induction m', hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [daysBeforeMonth_succ y n (by omega)]
    have := daysInMonth_pos y n (by omega) (by omega)
    rw [show n + 1 - m = (n - m) + 1 by omega]
    have := ih (by omega)
    nlinarith

/-- A valid date's day number lies within its year and month. -/
theorem daysFromCivil_bounds (y m d : Nat) (hv : ValidDate y m d) :
    daysBeforeYear y + daysBeforeMonth y m ≤ daysFromCivil y m d ∧
    daysFromCivil y m d < daysBeforeYear y + daysBeforeMonth y (m + 1) ∧
    daysBeforeMonth y (m + 1) ≤ yearLength y := by
  obtain ⟨hy, hm1, hm2, hd1, hd2⟩ := hv
  unfold daysFromCivil
  rw [daysBeforeMonth_succ y m hm1]
  refine ⟨by omega, by omega, ?_⟩
  rw [← daysBeforeMonth_succ y m hm1, ← daysBeforeMonth_13]
  have := daysBeforeMonth_mono y (m + 1) 13 (by omega) (by omega) (le_refl _)
  omega

theorem daysFromCivil_inj (y m d y' m' d' : Nat) (hv : ValidDate y m d) (hv' : ValidDate y' m' d')
    (he : daysFromCivil y m d = daysFromCivil y' m' d') : y = y' ∧ m = m' ∧ d = d' := by
  have b := daysFromCivil_bounds y m d hv
  have b' := daysFromCivil_bounds y' m' d' hv'
  have hy : y = y' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := daysBeforeYear_mono (y + 1) y' (by have := hv.1; omega) hlt
      rw [daysBeforeYear_succ y hv.1] at this
      have : daysBeforeMonth y' 1 = 0 := rfl
      have := daysBeforeMonth_mono y' 1 m' (le_refl 1) hv'.2.1 (by have := hv'.2.2.1; omega)
      omega
    · have := daysBeforeYear_mono (y' + 1) y (by have := hv'.1; omega) hlt
      rw [daysBeforeYear_succ y' hv'.1] at this
      have := daysBeforeMonth_mono y 1 m (le_refl 1) hv.2.1 (by have := hv.2.2.1; omega)
      have : daysBeforeMonth y 1 = 0 := rfl
      omega
  subst hy
  have hm : m = m' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := daysBeforeMonth_mono y (m + 1) m' (by omega) hlt (by have := hv'.2.2.1; omega)
      omega
    · have := daysBeforeMonth_mono y (m' + 1) m (by omega) hlt (by have := hv.2.2.1; omega)
      omega
  subst hm
  refine ⟨rfl, rfl, ?_⟩
  unfold daysFromCivil at he
  have := hv.2.2.2.1; have := hv'.2.2.2.1
  omega

theorem civilOf_unique (secs : Nat) (c c' : Civil) :
    CivilOf secs c → CivilOf secs c' → c = c' := by
  rintro ⟨hv, hh, hmi, hs, he⟩ ⟨hv', hh', hmi', hs', he'⟩
  unfold secsOfCivil at he he'
  have hday : daysFromCivil c.year c.month c.day = daysFromCivil c'.year c'.month c'.day := by omega
  obtain ⟨h1, h2, h3⟩ := daysFromCivil_inj _ _ _ _ _ _ hv hv' hday
  have : c.hour = c'.hour ∧ c.minute = c'.minute ∧ c.second = c'.second := by
    rw [hday] at he; omega
  cases c; cases c'; simp_all


/-! ### The formatter's March-based month table -/

/-- Days from March 1 to the first day of the `k`-th month of the March-based year
(`k = 1` is March, `k = 12` is February, `k = 13` is the next March 1). These are
the partial sums of the formatter's table `[31, 30, 31, 30, 31, 31, 30, 31, 30, 31, 31, 29]`. -/
def marchOff : Nat → Int
  | 1 => 0 | 2 => 31 | 3 => 61 | 4 => 92 | 5 => 122 | 6 => 153 | 7 => 184
  | 8 => 214 | 9 => 245 | 10 => 275 | 11 => 306 | 12 => 337 | 13 => 366 | _ => 0

end HumantimeProofs
