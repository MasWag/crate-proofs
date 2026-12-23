import Proofs.Calendar

/-! Specification sanity obligations for the formatter model (`spec-draft/obligations.json`):
`civilOfSecs_spec`, `civilOfSecs_year_lt`, `render_spec`, `render_length`, stated exactly as
recorded there. -/

namespace HumantimeProofs
open HumantimeSpec

/-- The year walk of `civilOfSecs` keeps the day count and ends inside a year. -/
theorem yearOf_walk (f y days : Nat) (hy : 1970 ≤ y) (hf : days < f) :
    y ≤ (yearOf f y days).1 ∧
      daysBeforeYear (yearOf f y days).1 + (yearOf f y days).2 = daysBeforeYear y + days ∧
      (yearOf f y days).2 < yearLength (yearOf f y days).1 := by
  induction f generalizing y days with
  | zero => omega
  | succ f ih =>
    simp only [yearOf]
    split
    · exact ⟨le_rfl, rfl, by assumption⟩
    · rename_i hge
      have hyl : 365 ≤ yearLength y := by rw [yearLength_eq]; omega
      obtain ⟨h1, h2, h3⟩ := ih (y + 1) (days - yearLength y) (by omega) (by omega)
      rw [daysBeforeYear_succ y hy] at h2
      exact ⟨by omega, by omega, h3⟩

/-- The month walk of `civilOfSecs` keeps the day count and ends inside a month. -/
theorem monthOf_walk (y f m days : Nat) (hm : 1 ≤ m) (hf : m + f = 13)
    (hd : daysBeforeMonth y m + days < yearLength y) :
    1 ≤ (monthOf y f m days).1 ∧ (monthOf y f m days).1 ≤ 12 ∧
      daysBeforeMonth y (monthOf y f m days).1 + (monthOf y f m days).2 =
        daysBeforeMonth y m + days ∧
      (monthOf y f m days).2 < daysInMonth y (monthOf y f m days).1 := by
  induction f generalizing m days with
  | zero =>
    have : m = 13 := by omega
    subst this
    rw [daysBeforeMonth_13] at hd; omega
  | succ f ih =>
    simp only [monthOf]
    split
    · exact ⟨hm, by omega, rfl, by assumption⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih (m + 1) (days - daysInMonth y m) (by omega) (by omega)
        (by rw [daysBeforeMonth_succ y m hm]; omega)
      rw [daysBeforeMonth_succ y m hm] at h3
      exact ⟨h1, h2, by omega, h4⟩

theorem civilOfSecs_spec (secs : Nat) : CivilOf secs (civilOfSecs secs) := by
  have hy := yearOf_walk (secs / 86400 + 1) 1970 (secs / 86400) le_rfl (by omega)
  unfold civilOfSecs
  simp only
  generalize yearOf (secs / 86400 + 1) 1970 (secs / 86400) = p at hy ⊢
  obtain ⟨y, doy⟩ := p
  simp only at hy ⊢
  obtain ⟨hy1, hy2, hy3⟩ := hy
  have hm := monthOf_walk y 12 1 doy le_rfl rfl (by simp only [daysBeforeMonth]; omega)
  generalize monthOf y 12 1 doy = q at hm ⊢
  obtain ⟨m, dom⟩ := q
  simp only at hm ⊢
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hm
  have h1970 : daysBeforeYear 1970 = 0 := rfl
  have hdbm1 : daysBeforeMonth y 1 = 0 := rfl
  have := Nat.div_add_mod secs 86400
  have := Nat.mod_lt secs (show 86400 > 0 by omega)
  unfold CivilOf ValidDate secsOfCivil daysFromCivil
  dsimp only
  rw [show dom + 1 - 1 = dom by omega]
  refine ⟨⟨hy1, hm1, hm2, by omega, by omega⟩, by omega, by omega, by omega, by omega⟩

theorem daysBeforeYear_10000 : daysBeforeYear 10000 = 2932897 := by
  rw [daysBeforeYear_closed 10000 (by omega)]

theorem civilOfSecs_year_lt (secs : Nat) :
    secs < FMT_LIMIT ↔ (civilOfSecs secs).year ≤ 9999 := by
  obtain ⟨hv, hh, hmi, hs, he⟩ := civilOfSecs_spec secs
  obtain ⟨b1, b2, b3⟩ := daysFromCivil_bounds _ _ _ hv
  have hsucc := daysBeforeYear_succ _ hv.1
  have hy1970 := hv.1
  unfold secsOfCivil at he
  have h10 := daysBeforeYear_10000
  unfold FMT_LIMIT
  constructor
  · intro hlt
    by_contra hgt
    have := daysBeforeYear_mono 10000 (civilOfSecs secs).year (by omega) (by omega)
    omega
  · intro hle
    have := daysBeforeYear_mono ((civilOfSecs secs).year + 1) 10000 (by omega) (by omega)
    omega

theorem render_spec (secs nanos prec : Nat) (h : secs < FMT_LIMIT) :
    RenderSpec secs nanos prec (render secs nanos prec) :=
  ⟨civilOfSecs secs, civilOfSecs_spec secs, (civilOfSecs_year_lt secs).mp h, rfl⟩

theorem digitsPad_length (w n : Nat) : (digitsPad w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [digitsPad, ih]

theorem render_length (secs nanos prec : Nat) (hp : prec ≤ 4) :
    (render secs nanos prec).length =
      match prec with
      | 0 => if nanos = 0 then 20 else 30 | 1 => 20 | 2 => 24 | 3 => 27 | _ => 30 := by
  unfold render renderCivil
  interval_cases prec <;> simp [fracText, digitsPad_length] <;> split <;> simp [digitsPad_length]

end HumantimeProofs
