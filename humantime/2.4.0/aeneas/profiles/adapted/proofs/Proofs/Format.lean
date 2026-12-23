import HumantimeAdapted
import Proofs.FormatSanity

/-! # Formatter contracts F1 and F2 for `date::format_rfc3339_adapted`

The generated civil date (400/100/4/1-year cycles, then the March-based month walk) is shown
to be a `CivilOf secs` witness, hence equal to `civilOfSecs secs` by `civilOf_unique`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open HumantimeSpec CivilMath

/-! ## Pure calendar facts about the March-based decomposition -/

/-- Leap-year indicator in the form produced by `CivilMath.cycles`. -/
def leapI (y : Int) : Int := if y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0) then 1 else 0

theorem leapI_nat (y : Nat) : leapI (y : Int) = if isLeap y then 1 else 0 := by
  unfold leapI
  by_cases h : isLeap y = true
  · have := (isLeap_iff y).mp h
    rw [if_pos h, if_pos (by omega)]
  · have : ¬ (y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)) := fun h' => h ((isLeap_iff y).mpr h')
    rw [if_neg h, if_neg (by omega)]

theorem daysToMar1_succ (y : Int) :
    daysToMar1 (y + 1) = daysToMar1 y + 365 + leapI (y + 1) := by
  unfold daysToMar1 L leapI
  split <;> omega

theorem daysToMar1_eq (y : Nat) (hy : 1970 ≤ y) :
    daysToMar1 (y : Int) =
      (daysBeforeYear y : Int) + 59 + (if isLeap y then 1 else 0) := by
  induction y, hy using Nat.le_induction with
  | base => decide
  | succ y hy ih =>
    have h1 := daysToMar1_succ (y : Int)
    have h2 := leapI_nat (y + 1)
    push_cast at h2
    rw [daysBeforeYear_succ y hy, yearLength_eq]
    push_cast
    rw [h1, ih, h2]
    split <;> omega

/-- Months March..December of March-based year `y`. -/
theorem civil_marchToDec (D tod y d m : Nat) (htod : tod < 86400) (hy : 1970 ≤ y)
    (hm3 : 3 ≤ m) (hm12 : m ≤ 12)
    (hD : (D : Int) = daysToMar1 y + marchOff (m - 2) + d)
    (hd : (d : Int) < marchOff (m - 1) - marchOff (m - 2)) :
    CivilOf (D * 86400 + tod)
      ⟨y, m, d + 1, tod / 3600, tod % 3600 / 60, tod % 60⟩ := by
  rw [daysToMar1_eq y hy] at hD
  unfold CivilOf ValidDate secsOfCivil daysFromCivil
  dsimp only
  rw [show d + 1 - 1 = d by omega]
  refine ⟨⟨hy, by omega, hm12, by omega, ?_⟩, by omega, by omega, by omega, ?_⟩
  · interval_cases m <;> simp only [marchOff, daysInMonth] at hd ⊢ <;> omega
  · have : (daysBeforeMonth y m : Int) = 59 + (if isLeap y then 1 else 0) + marchOff (m - 2) := by
      interval_cases m <;> simp only [daysBeforeMonth, daysInMonth, marchOff] <;> split <;> omega
    omega

/-- January and February of civil year `y + 1` (months 11 and 12 of March-based year `y`). -/
theorem civil_janFeb (D tod y d m : Nat) (htod : tod < 86400) (hy : 1969 ≤ y)
    (hm1 : 1 ≤ m) (hm2 : m ≤ 2)
    (hD : (D : Int) = daysToMar1 y + marchOff (m + 10) + d)
    (hd : (d : Int) < marchOff (m + 11) - marchOff (m + 10))
    (hleap : m = 2 → d = 28 → isLeap (y + 1) = true) :
    CivilOf (D * 86400 + tod)
      ⟨y + 1, m, d + 1, tod / 3600, tod % 3600 / 60, tod % 60⟩ := by
  have hmar : daysToMar1 (y : Int) + 306 = daysBeforeYear (y + 1) := by
    have h1 := daysToMar1_succ (y : Int)
    have h2 := daysToMar1_eq (y + 1) (by omega)
    have h3 := leapI_nat (y + 1)
    push_cast at h2 h3
    rw [h3] at h1
    omega
  unfold CivilOf ValidDate secsOfCivil daysFromCivil
  dsimp only
  rw [show d + 1 - 1 = d by omega]
  refine ⟨⟨by omega, hm1, by omega, by omega, ?_⟩, by omega, by omega, by omega, ?_⟩
  · interval_cases m
    · simp only [marchOff, daysInMonth] at hd ⊢; omega
    · simp only [marchOff, daysInMonth] at hd ⊢
      split
      · omega
      · rename_i h
        have : d ≠ 28 := fun h28 => h (hleap rfl h28)
        omega
  · interval_cases m <;> simp only [daysBeforeMonth, daysInMonth, marchOff] at hD ⊢ <;> omega

/-- The formatter's date fields, as computed from the March-based year `Y`, the day `r3`
since March 1 and the month index `k` found by the month walk, form a `CivilOf` witness. -/
theorem code_civil (D tod : Nat) (htod : tod < 86400) (Y r3 : Int) (k : Nat)
    (hD : (D : Int) = daysToMar1 Y + r3)
    (hleap : r3 = 365 → (Y + 1) % 4 = 0 ∧ ((Y + 1) % 100 ≠ 0 ∨ (Y + 1) % 400 = 0))
    (hk1 : 1 ≤ k) (hk2 : k ≤ 12) (hlo : marchOff k ≤ r3) (hhi : r3 < marchOff (k + 1)) :
    ∃ c : Civil, CivilOf (D * 86400 + tod) c ∧
      (c.year : Int) = (if (k : Int) + 2 > 12 then Y + 1 else Y) ∧
      (c.month : Int) = (if (k : Int) + 2 > 12 then (k : Int) - 10 else (k : Int) + 2) ∧
      (c.day : Int) = r3 - marchOff k + 1 ∧
      c.hour = tod / 3600 ∧ c.minute = tod % 3600 / 60 ∧ c.second = tod % 60 := by
  have hoff : 0 ≤ marchOff k ∧ marchOff (k + 1) ≤ 366 ∧ (k ≤ 10 → marchOff (k + 1) ≤ 306) ∧
      (11 ≤ k → 306 ≤ marchOff k) ∧ (k = 12 → marchOff k = 337 ∧ marchOff (k + 1) = 366) := by
    interval_cases k <;> simp [marchOff]
  have hY : 1969 ≤ Y := by
    unfold daysToMar1 L at hD; omega
  obtain ⟨y, rfl⟩ : ∃ y : Nat, (y : Int) = Y := ⟨Y.toNat, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d : Nat, (d : Int) = r3 - marchOff k := ⟨(r3 - marchOff k).toNat, by omega⟩
  by_cases hk : k ≤ 10
  · have hy : 1970 ≤ y := by
      by_contra hlt
      have : y = 1969 := by omega
      subst this
      simp only [daysToMar1, L] at hD
      omega
    refine ⟨⟨y, k + 2, d + 1, tod / 3600, tod % 3600 / 60, tod % 60⟩, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · apply civil_marchToDec D tod y d (k + 2) htod hy (by omega) (by omega)
      · rw [show k + 2 - 2 = k by omega]; omega
      · rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]; omega
    · rw [if_neg (show ¬ ((k : Int) + 2 > 12) by omega)]
    · rw [if_neg (show ¬ ((k : Int) + 2 > 12) by omega)]; push_cast; ring
    · push_cast; omega
  · refine ⟨⟨y + 1, k - 10, d + 1, tod / 3600, tod % 3600 / 60, tod % 60⟩, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
    · apply civil_janFeb D tod y d (k - 10) htod (by omega) (by omega) (by omega)
      · rw [show k - 10 + 10 = k by omega]; omega
      · rw [show k - 10 + 10 = k by omega, show k - 10 + 11 = k + 1 by omega]; omega
      · intro hm hd28
        have hk12 : k = 12 := by omega
        obtain ⟨h1, h2⟩ := hoff.2.2.2.2 hk12
        rw [isLeap_iff]
        have := hleap (by omega)
        omega
    · rw [if_pos (show (k : Int) + 2 > 12 by omega)]; push_cast; ring
    · rw [if_pos (show (k : Int) + 2 > 12 by omega)]; dsimp only; omega
    · push_cast; omega

/-! ## The month walk loop -/

theorem months_getElem (i : Nat) (hi : i < 12) :
    (([31#i64, 30#i64, 31#i64, 30#i64, 31#i64, 31#i64, 30#i64, 31#i64, 30#i64, 31#i64, 31#i64,
        29#i64] : List I64)[i]'(by simp; omega)).val = marchOff (i + 2) - marchOff (i + 1) := by
  interval_cases i <;> simp [marchOff]

theorem month_loop_spec (r : I64) (months : Array I64 12#usize)
    (hm : months.val = [31#i64, 30#i64, 31#i64, 30#i64, 31#i64, 31#i64, 30#i64, 31#i64, 30#i64,
      31#i64, 31#i64, 29#i64]) (h0 : 0 ≤ r.val) (h1 : r.val < 366) :
    humantime.date.format_rfc3339_adapted_loop r months 0#i32 0#usize ⦃ rd m =>
      ∃ k : Nat, m.val = (k : Int) ∧ 1 ≤ k ∧ k ≤ 12 ∧ marchOff k ≤ r.val ∧
        r.val < marchOff (k + 1) ∧ rd.val = r.val - marchOff k ⦄ := by
  unfold humantime.date.format_rfc3339_adapted_loop
  apply loop.spec_decr_nat (fun st : I64 × I32 × Usize => 12 - st.2.2.val)
    (fun st => st.2.2.val ≤ 11 ∧ st.2.1.val = (st.2.2.val : Int) ∧
      st.1.val = r.val - marchOff (st.2.2.val + 1) ∧ marchOff (st.2.2.val + 1) ≤ r.val)
  · rintro ⟨rem, mon, i⟩ ⟨hi, hmon, hrem, hle⟩
    dsimp only at hi hmon hrem hle
    simp only [humantime.date.format_rfc3339_adapted_loop.body]
    have hlt : i < 12#usize := by scalar_tac
    simp only [hlt, ite_true]
    step as ⟨ml, hml⟩
    step as ⟨mon1, hmon1⟩
    have hmlv : ml.val = marchOff (i.val + 2) - marchOff (i.val + 1) := by
      rw [hml]; simp only [hm]; exact months_getElem i.val (by omega)
    have h11 : i.val = 11 → marchOff (i.val + 1) = 337 ∧ marchOff (i.val + 2) = 366 := by
      intro h; rw [h]; simp [marchOff]
    have hb : 0 ≤ marchOff (i.val + 1) ∧ marchOff (i.val + 1) ≤ marchOff (i.val + 2) ∧
        marchOff (i.val + 2) ≤ 366 := by
      have : i.val < 12 := by omega
      generalize i.val = n at this ⊢
      interval_cases n <;> simp [marchOff]
    split
    · simp only [spec_ok]
      refine ⟨i.val + 1, by scalar_tac, by omega, by omega, hle, ?_, by scalar_tac⟩
      rw [show i.val + 1 + 1 = i.val + 2 by omega]; scalar_tac
    · step as ⟨rem1, hrem1⟩
      step as ⟨i1, hi1⟩
      rename_i hge
      have hge' : ¬ (rem.val < ml.val) := by scalar_tac
      rw [hi1, show i.val + 1 + 1 = i.val + 2 by omega]
      have : i.val ≠ 11 := fun h => by have := h11 h; omega
      refine ⟨by omega, by scalar_tac, by omega, by omega, by omega⟩
  · simp [marchOff]; scalar_tac

/-! ## F2: out of range -/

/-- **F2.** From the first second of year 10000 on, the formatter returns `none`. -/
theorem format_none (secs : U64) (nanos : U32) (prec : U8) (h : 253402300800 ≤ secs.val) :
    humantime.date.format_rfc3339_adapted secs nanos prec = .ok none := by
  unfold humantime.date.format_rfc3339_adapted
  have : secs >= 253402300800#u64 := by scalar_tac
  rw [if_pos this]

/-! ## F1: in range -/

section F1

/-! Step lemmas for the non-negative signed divisions and the in-range casts of the
formatter body; they are activated only inside this section. -/

theorem I64_div_nonneg_spec {x y : I64} (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    (x / y) ⦃ z => z.val = x.val / y.val ⦄ := by
  have := I64.div_spec (x := x) (y := y) (by omega) (by scalar_tac)
  rw [Int.tdiv_eq_ediv_of_nonneg hx] at this
  exact this

theorem I64_rem_nonneg_spec {x y : I64} (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    (x % y) ⦃ z => z.val = x.val % y.val ⦄ := by
  have := I64.rem_spec x (y := y) (by omega)
  rw [Int.tmod_eq_emod_of_nonneg hx] at this
  exact this

theorem I32_div_nonneg_spec {x y : I32} (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    (x / y) ⦃ z => z.val = x.val / y.val ⦄ := by
  have := I32.div_spec (x := x) (y := y) (by omega) (by scalar_tac)
  rw [Int.tdiv_eq_ediv_of_nonneg hx] at this
  exact this

theorem I32_rem_nonneg_spec {x y : I32} (hx : 0 ≤ x.val) (hy : 0 < y.val) :
    (x % y) ⦃ z => z.val = x.val % y.val ⦄ := by
  have := I32.rem_spec x (y := y) (by omega)
  rw [Int.tmod_eq_emod_of_nonneg hx] at this
  exact this

theorem I64_toU8_spec (x : I64) (h0 : 0 ≤ x.val) (h1 : x.val ≤ 255) :
    lift (IScalar.hcast .U8 x) ⦃ y => (y.val : Int) = x.val ⦄ :=
  IScalar.hcast_inBounds_spec .U8 x ⟨h0, by scalar_tac⟩

theorem I32_toU8_spec (x : I32) (h0 : 0 ≤ x.val) (h1 : x.val ≤ 255) :
    lift (IScalar.hcast .U8 x) ⦃ y => (y.val : Int) = x.val ⦄ :=
  IScalar.hcast_inBounds_spec .U8 x ⟨h0, by scalar_tac⟩

attribute [local step] I64_div_nonneg_spec I64_rem_nonneg_spec I32_div_nonneg_spec I32_rem_nonneg_spec
  I64_toU8_spec I32_toU8_spec UScalar.cast_inBounds_spec

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
/-- **F1.** In range, the formatter returns the buffer whose first `off + 1` bytes are the
documented rendering. -/
theorem format_ok (secs : U64) (nanos : U32) (prec : U8) (hs : secs.val < 253402300800)
    (hn : nanos.val < 10 ^ 9) (hp : prec.val ≤ 4) :
    humantime.date.format_rfc3339_adapted secs nanos prec ⦃ r => ∃ buf off, r = some (buf, off) ∧
      off.val < 30 ∧ (buf.val.map (·.val)).take (off.val + 1) = render secs.val nanos.val prec.val ⦄ := by
  unfold humantime.date.format_rfc3339_adapted
  simp only [global_simps]
  have : ¬ (secs >= 253402300800#u64) := by scalar_tac
  simp only [this, ite_false]
  step as ⟨i, hi⟩
  step with UScalar.hcast_inBounds_spec as ⟨i1, hi1⟩
  step as ⟨days, hdays⟩
  step as ⟨tod, htod⟩
  step as ⟨i2, hi2⟩
  step as ⟨i2', hi2'⟩
  step with I64.div_spec as ⟨qc, hqc⟩
  step with I64.rem_spec as ⟨rem, hrem⟩
  have h400 : i2'.val = 146097 := by scalar_tac
  have hdays' : days.val = ((secs.val / 86400 : Nat) : Int) - 11017 := by scalar_tac
  rw [h400] at hqc hrem
  apply spec_bind (Pₘ := fun p : I64 × I64 => p.1.val = days.val / 146097 ∧ p.2.val = days.val % 146097)
  · have hdl : -11017 ≤ days.val := by omega
    have hqr : (days.val < 0 → qc.val = 0 ∧ rem.val = days.val) ∧
        (0 ≤ days.val → qc.val = days.val / 146097 ∧ rem.val = days.val % 146097) := by
      have hs1 : Int.sign (146097 : Int) = 1 := rfl
      rw [Int.tdiv_eq_ediv] at hqc
      rw [Int.tmod_eq_emod] at hrem
      split_ifs at hqc hrem <;> norm_num at hqc hrem <;> omega
    clear hqc hrem
    split
    · rename_i hneg
      step as ⟨r2, hr2⟩
      step as ⟨q2, hq2⟩
      scalar_tac
    · rename_i hneg
      simp only [spec_ok]
      scalar_tac
  rintro ⟨qc1, rem1⟩ ⟨hqc1, hrem1⟩
  dsimp only at hqc1 hrem1 ⊢
  have hr0 : 0 ≤ rem1.val := by rw [hrem1]; omega
  have hr1 : rem1.val < 146097 := by rw [hrem1]; omega
  have hdq : days.val = 146097 * qc1.val + rem1.val := by rw [hqc1, hrem1]; omega
  clear hqc hrem hqc1 hrem1 qc rem
  step as ⟨i3, hi3⟩
  step as ⟨i3', hi3'⟩
  step as ⟨cc, hcc⟩
  have h100 : i3'.val = 36524 := by scalar_tac
  rw [h100] at hcc
  apply spec_bind (Pₘ := fun c1 : I64 => c1.val = if rem1.val / 36524 = 4 then 3 else rem1.val / 36524)
  · split
    · step as ⟨c2, hc2⟩
      rw [if_pos (show rem1.val / 36524 = 4 by scalar_tac)]; scalar_tac
    · simp only [spec_ok]; rw [if_neg (show ¬ (rem1.val / 36524 = 4) by scalar_tac)]; scalar_tac
  intro c1 hc1
  have hc1b : 0 ≤ c1.val ∧ c1.val ≤ 3 := by rw [hc1]; split <;> omega
  step as ⟨i4, hi4⟩
  step as ⟨rd2, hrd2⟩
  step as ⟨i5, hi5⟩
  step as ⟨i5', hi5'⟩
  have h4y : i5'.val = 1461 := by scalar_tac
  have hrd2b : 0 ≤ rd2.val ∧ rd2.val ≤ 36524 := by
    have := cap100 rem1.val hr0 hr1; simp only at this; rw [hrd2, hi4, h100, hc1]; omega
  step as ⟨qq, hqq⟩
  rw [h4y] at hqq
  apply spec_bind (Pₘ := fun q1 : I64 => q1.val = if rd2.val / 1461 = 25 then 24 else rd2.val / 1461)
  · split
    · step as ⟨q2, hq2⟩
      rw [if_pos (show rd2.val / 1461 = 25 by scalar_tac)]; scalar_tac
    · simp only [spec_ok]; rw [if_neg (show ¬ (rd2.val / 1461 = 25) by scalar_tac)]; scalar_tac
  intro q1 hq1
  have hq1b : 0 ≤ q1.val ∧ q1.val ≤ 24 := by rw [hq1]; split <;> omega
  step as ⟨i6, hi6⟩
  step as ⟨rd3, hrd3⟩
  have hrd3b : 0 ≤ rd3.val ∧ rd3.val ≤ 1460 := by
    have := cap4 rd2.val hrd2b.1 hrd2b.2; simp only at this; rw [hrd3, hi6, h4y, hq1]; omega
  step as ⟨yy, hyy⟩
  apply spec_bind (Pₘ := fun y1 : I64 => y1.val = if rd3.val / 365 = 4 then 3 else rd3.val / 365)
  · split
    · step as ⟨y2, hy2⟩
      rename_i h
      have hv : yy.val = 4 := by rw [h]; rfl
      rw [if_pos (show rd3.val / 365 = 4 by omega)]; omega
    · rename_i h
      have hv : yy.val ≠ 4 := fun e => h (IScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [spec_ok]; rw [if_neg (show ¬ (rd3.val / 365 = 4) by omega)]; omega
  intro y1 hy1
  have hy1b : 0 ≤ y1.val ∧ y1.val ≤ 3 := by rw [hy1]; split <;> omega
  step as ⟨i7, hi7⟩
  step as ⟨rd4, hrd4⟩
  have hcyc := cycles qc1.val rem1.val hr0 hr1
  simp only at hcyc
  rw [← hc1] at hcyc
  rw [show rem1.val - c1.val * 36524 = rd2.val by rw [hrd2, hi4, h100]] at hcyc
  rw [← hq1] at hcyc
  rw [show rd2.val - q1.val * 1461 = rd3.val by rw [hrd3, hi6, h4y]] at hcyc
  rw [← hy1] at hcyc
  rw [show rd3.val - y1.val * 365 = rd4.val by rw [hrd4, hi7]] at hcyc
  obtain ⟨hc_eq, hc_0, hc_1, hc_leap⟩ := hcyc
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨year, hyear⟩
  apply spec_bind (month_loop_spec rd4 _ rfl hc_0 hc_1)
  rintro ⟨rd5, mon⟩ ⟨k, hk, hk1, hk2, hlo, hhi, hrd5⟩
  have hYeq : 2000 + (y1.val + 4 * q1.val + 100 * c1.val + 400 * qc1.val) = year.val := by omega
  rw [hYeq] at hc_eq
  have hleap : rd4.val = 365 → (year.val + 1) % 4 = 0 ∧
      ((year.val + 1) % 100 ≠ 0 ∨ (year.val + 1) % 400 = 0) := by
    intro h
    have := hc_leap h
    rw [show year.val + 1 = 2001 + (y1.val + 4 * q1.val + 100 * c1.val + 400 * qc1.val) by omega]
    exact this
  have hD : ((secs.val / 86400 : Nat) : Int) = daysToMar1 year.val + rd4.val := by omega
  obtain ⟨c, hc, hcy, hcm, hcd, hch, hcmi, hcs⟩ :=
    code_civil (secs.val / 86400) (secs.val % 86400) (Nat.mod_lt _ (by omega)) year.val rd4.val k
      hD hleap hk1 hk2 hlo hhi
  rw [Nat.div_add_mod' secs.val 86400] at hc
  have hceq : c = civilOfSecs secs.val := civilOf_unique _ _ _ hc (civilOfSecs_spec _)
  have hy9999 : c.year ≤ 9999 := by rw [hceq]; exact (civilOfSecs_year_lt secs.val).mp hs
  have hcv := hc.1
  unfold ValidDate at hcv
  have hdim : c.day ≤ 31 := by
    have := hcv.2.2.2.2; unfold daysInMonth at this; split at this <;> (try split at this) <;> omega
  step as ⟨mday, hmday⟩
  step as ⟨i14, hi14⟩
  apply spec_bind (Pₘ := fun p : I64 × I32 => p.1.val = c.year ∧ p.2.val = c.month)
  · split
    · rename_i h
      have h' : (k : Int) + 2 > 12 := by scalar_tac
      rw [if_pos h'] at hcy hcm
      step as ⟨y2, hy2⟩
      step as ⟨m2, hm2⟩
      scalar_tac
    · rename_i h
      have h' : ¬ ((k : Int) + 2 > 12) := by scalar_tac
      rw [if_neg h'] at hcy hcm
      simp only [spec_ok]
      scalar_tac
  rintro ⟨year1, mon1⟩ ⟨hyear1, hmon1⟩
  have hmday' : mday.val = c.day := by omega
  have hrender : render secs.val nanos.val prec.val = renderCivil c prec.val nanos.val := by
    rw [hceq]; rfl
  rw [hrender]
  dsimp only at hyear1 hmon1
  have htod' : tod.val = secs.val % 86400 := htod
  clear hrender hceq hc hcy hcm hcd hD hleap hYeq hc_eq hc_leap hlo hhi hrd5 hmday hyear hi8 hi9 hi10
    hi11 hi12 hi13 hk hrd4 hi7 hy1 hyy hrd3 hi6 hq1 hqq hrd2 hi4 hc1 hcc hdq hdays' hdays hi1 hi htod
    hc_0 hc_1 hrd3b hrd2b hy1b hq1b hc1b hr0 hr1
  step*
  all_goals
    refine ⟨_, _, rfl, by simp, ?_⟩
    subst_vars
    simp [Array.make, renderCivil, digitsPad, fracText]
  all_goals (try (split_ands <;> omega))
  all_goals
    obtain ⟨pv, hpv⟩ : ∃ n, prec.val = n := ⟨_, rfl⟩
    have hp4 : pv ≤ 4 := hpv ▸ hp
    rw [hpv]
    interval_cases pv
    all_goals
      first
      | (exfalso; scalar_tac)
      | (simp; split_ands <;> omega)
      | (by_cases hn0 : nanos.val = 0 <;> simp [hn0] <;>
          first | (exfalso; scalar_tac) | (split_ands <;> omega))

end F1

end HumantimeProofs
