import Proofs.Common

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

theorem is_leap_year_spec (y : U64) : date.is_leap_year y ⦃ b => b = isLeap y.val ⦄ := by
  unfold date.is_leap_year isLeap
  step*
  all_goals (simp_all; try omega)

theorem to_digit_spec (b : U8) :
    date.to_digit_adapted b ⦃ r => r.map (·.val) = if isDigitB b.val then some (b.val - 48) else none ⦄ := by
  unfold date.to_digit_adapted isDigitB
  step*
  all_goals (simp_all; try omega)

theorem two_digits_spec (b1 b2 : U8) :
    date.two_digits_adapted b1 b2 ⦃ r =>
      (isDigitB b1.val ∧ isDigitB b2.val → ∃ v : U64, r = .Ok v ∧ v.val = (b1.val - 48) * 10 + (b2.val - 48)) ∧
      (¬ (isDigitB b1.val ∧ isDigitB b2.val) → r = .Err .InvalidDigit) ⦄ := by
  unfold date.two_digits_adapted
  have h1 := to_digit_spec b1
  have h2 := to_digit_spec b2
  apply spec_bind h1; intro o1 ho1
  cases o1 with
  | none =>
    simp only [Option.map_none] at ho1
    have hd1 : isDigitB b1.val = false := by by_contra h; simp [h] at ho1
    apply (spec_ok _).mpr
    exact ⟨fun ⟨h, _⟩ => by simp [hd1] at h, fun _ => rfl⟩
  | some a =>
    simp only [Option.map_some] at ho1
    have hd1 : isDigitB b1.val := by by_contra h; simp [h] at ho1
    simp only [hd1, ite_true, Option.some.injEq] at ho1
    apply spec_bind h2; intro o2 ho2
    cases o2 with
    | none =>
      simp only [Option.map_none] at ho2
      have hd2 : isDigitB b2.val = false := by by_contra h; simp [h] at ho2
      apply (spec_ok _).mpr
      exact ⟨fun ⟨_, h⟩ => by simp [hd2] at h, fun _ => rfl⟩
    | some b =>
      simp only [Option.map_some] at ho2
      have hd2 : isDigitB b2.val := by by_contra h; simp [h] at ho2
      simp only [hd2, ite_true, Option.some.injEq] at ho2
      have e1 := hd1; have e2 := hd2
      simp only [isDigitB, Bool.and_eq_true, decide_eq_true_eq] at e1 e2
      simp only
      step*

theorem bytes_eq_spec (a b : Slice U8) :
    duration.bytes_eq_adapted a b ⦃ r => r = decide (bytes a = bytes b) ⦄ := by
  unfold duration.bytes_eq_adapted
  dsimp only
  split
  · rename_i hne
    apply (spec_ok _).mpr
    have : a.length ≠ b.length := by simpa [Slice.len] using hne
    have : bytes a ≠ bytes b := fun h => this (by simpa using congrArg List.length h)
    simp [this]
  · rename_i heq
    have hlen : a.length = b.length := by simpa [Slice.len] using heq
    unfold duration.bytes_eq_adapted_loop
    apply loop.spec_decr_nat (fun i : Usize => a.length - i.val)
      (fun i => i.val ≤ a.length ∧ ∀ k < i.val, (bytes a)[k]? = (bytes b)[k]?)
    · rintro i ⟨hle, hpre⟩
      simp only [duration.bytes_eq_adapted_loop.body]
      split
      · rename_i hlt
        have hia : i.val < a.length := by simpa [Slice.len] using hlt
        have hib : i.val < b.length := by omega
        apply spec_bind (Slice.index_usize_spec a i hia); intro x hx
        apply spec_bind (Slice.index_usize_spec b i hib); intro y hy
        split
        · rename_i hxy
          apply (spec_ok _).mpr
          have : (bytes a)[i.val]? ≠ (bytes b)[i.val]? := by
            simp [bytes, List.getElem?_eq_getElem (by simpa [Slice.length] using hia),
              List.getElem?_eq_getElem (by simpa [Slice.length] using hib), ← hx, ← hy]
            have hne : x ≠ y := by simpa using hxy
            intro h; exact hne (by scalar_tac)
          have hne : bytes a ≠ bytes b := fun h => this (by rw [h])
          simp [hne]
        · rename_i hxy
          step as ⟨i', hi'⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro k hk
          by_cases hki : k < i.val
          · exact hpre k hki
          · have : k = i.val := by scalar_tac
            subst this
            simp [bytes, List.getElem?_eq_getElem (by simpa [Slice.length] using hia),
              List.getElem?_eq_getElem (by simpa [Slice.length] using hib), ← hx, ← hy]
            simp_all
      · rename_i hge
        apply (spec_ok _).mpr
        have hi : i.val = a.length := by scalar_tac
        have : bytes a = bytes b := by
          apply List.ext_getElem?
          intro k
          by_cases hk : k < i.val
          · exact hpre k hk
          · have la := bytes_length a
            have lb := bytes_length b
            have h1 : (bytes a)[k]? = none := List.getElem?_eq_none (by omega)
            have h2 : (bytes b)[k]? = none := List.getElem?_eq_none (by omega)
            rw [h1, h2]
        simp [this]
    · exact ⟨by scalar_tac, fun k hk => by scalar_tac⟩

end HumantimeProofs
