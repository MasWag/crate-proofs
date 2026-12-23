import Proofs.TimestampWeak

open Aeneas Aeneas.Std Aeneas.Std.WP

set_option maxHeartbeats 4000000

namespace HumantimeProofs
open humantime HumantimeSpec

attribute [local step] bytes_eq_spec

/-- T4 (strict): the adapted `parse_rfc3339` equals the observed model on every byte slice. -/
theorem parse_strict_obs (s : Slice U8) :
    date.parse_rfc3339_adapted s ⦃ r => resTs r = parseStrictObs (bytes s) ⦄ := by
  have hL := bytes_length s
  unfold date.parse_rfc3339_adapted
  simp only [Slice.len]
  by_cases hlt : s.length < 20
  · have : Usize.ofNatCore s.val.length (by scalar_tac) < 20#usize := by scalar_tac
    simp only [this, ite_true]
    apply (spec_ok _).mpr
    simp [parseStrictObs, hlt, resTs, errOf]
  have : ¬ Usize.ofNatCore s.val.length (by scalar_tac) < 20#usize := by scalar_tac
  simp only [this, ite_false]
  step as ⟨i2, hi2⟩
  step as ⟨s1, hs1a, hs1b⟩
  step as ⟨s2, hs2⟩
  step as ⟨ew, hew⟩
  have hsuf : bytes s1 = (bytes s).drop (s.length - 6) := by
    simp only [bytes, hs1a, List.map_drop]; congr 1
  have hlit : bytes s2 = bs "+00:00" := by
    rw [hs2, show bs "+00:00" = [43, 48, 48, 58, 48, 48] by decide +kernel]; decide +kernel
  step as ⟨x10, hx10⟩
  have e10 : at_ (bytes s) 10 = x10.val := by simpa using at_eq s 10#usize x10 (by scalar_tac) hx10
  by_cases c84 : x10.val = 84
  swap
  · have : (x10 != 84#u8) = true := by simp; intro h; apply c84; scalar_tac
    simp only [this, ite_true]
    apply (spec_ok _).mpr
    have : ¬ s.length < 20 := hlt
    simp [parseStrictObs, e10, c84, resTs, errOf]
  have : (x10 != 84#u8) = false := by simp; scalar_tac
  simp only [this, Bool.false_eq_true, ite_false]
  step as ⟨i5, hi5⟩
  step as ⟨xl, hxl⟩
  have el : at_ (bytes s) (s.length - 1) = xl.val := by
    have := at_eq s i5 xl (by scalar_tac) hxl
    rw [show i5.val = s.length - 1 by scalar_tac] at this; exact this
  have hmodel : parseStrictObs (bytes s) =
      if at_ (bytes s) (s.length - 1) ≠ 90 ∧ (bytes s).drop (s.length - 6) ≠ bs "+00:00"
      then .err .invalidFormat else parseWeakObs (bytes s) := by
    simp only [parseStrictObs, hL, hlt, e10, c84, ne_eq, not_true_eq_false, false_or, or_false]
  by_cases c90 : xl.val = 90
  · have : (xl != 90#u8) = false := by simp; scalar_tac
    simp only [this, Bool.false_eq_true, ite_false]
    apply spec_mono (parse_weak_obs s)
    intro r hr; rw [hr, hmodel, if_neg (by rw [el]; tauto)]
  · have : (xl != 90#u8) = true := by simp; intro h; apply c90; scalar_tac
    simp only [this, ite_true]
    by_cases hz : bytes s1 = bytes s2
    · have : ew = true := by rw [hew]; simp [hz]
      simp only [this, ite_true]
      apply spec_mono (parse_weak_obs s)
      intro r hr; rw [hr, hmodel, if_neg (by rw [← hsuf, hz, hlit]; tauto)]
    · have : ew = false := by rw [hew]; simp [hz]
      simp only [this, Bool.false_eq_true, ite_false]
      apply (spec_ok _).mpr
      rw [hmodel, if_pos ⟨by rw [el]; exact c90, by rw [← hsuf, ← hlit]; exact hz⟩]; rfl

/-- T5: `Timestamp::from_str` is the weak parser. -/
theorem timestamp_from_str_eq (s : Slice U8) :
    date.timestamp_from_str_adapted s = date.parse_rfc3339_weak_adapted s := rfl

theorem timestamp_from_str_obs (s : Slice U8) :
    date.timestamp_from_str_adapted s ⦃ r => resTs r = parseWeakObs (bytes s) ⦄ :=
  parse_weak_obs s

end HumantimeProofs
