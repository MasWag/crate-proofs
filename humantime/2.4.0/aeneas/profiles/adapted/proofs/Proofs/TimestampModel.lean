import Proofs.TimestampSuffix
import Proofs.TimestampCivil

/-! Case lemmas for the observed timestamp model (pure model facts). -/

namespace HumantimeProofs
open HumantimeSpec

def SepOK (L : List Nat) : Prop :=
  at_ L 4 = 45 ∧ at_ L 7 = 45 ∧ (at_ L 10 = 84 ∨ at_ L 10 = 32) ∧ at_ L 13 = 58 ∧ at_ L 16 = 58

def DigitsOK (L : List Nat) : Prop := ∀ k ∈ digitPositions, isDigitB (at_ L k) = true

/-- The fields read from the digit positions. -/
def fieldsOf (L : List Nat) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (num2 L 0 * 100 + num2 L 2, num2 L 5, num2 L 8, num2 L 11, num2 L 14, num2 L 17)

theorem weak_len (L : List Nat) (h : L.length < 19) : parseWeakObs L = .err .invalidFormat := by
  simp [parseWeakObs, tsPrefix, h]

theorem weak_sep (L : List Nat) (h19 : 19 ≤ L.length) (h : ¬ SepOK L) :
    parseWeakObs L = .err .invalidFormat := by
  have h' : ¬ L.length < 19 := by omega
  unfold SepOK at h
  simp only [parseWeakObs, tsPrefix, h', if_false]
  rw [if_pos (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; tauto)]

theorem weak_digit (L : List Nat) (h19 : 19 ≤ L.length) (hs : SepOK L) (h : ¬ DigitsOK L) :
    parseWeakObs L = .err .invalidDigit := by
  have h' : ¬ L.length < 19 := by omega
  obtain ⟨h4, h7, h10, h13, h16⟩ := hs
  have hsep : ¬ (at_ L 4 ≠ 45 ∨ at_ L 7 ≠ 45 ∨ at_ L 10 ∉ [84, 32] ∨ at_ L 13 ≠ 58 ∨ at_ L 16 ≠ 58) := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
  have hany : digitPositions.any (fun i => !isDigitB (at_ L i)) = true := by
    unfold DigitsOK at h; push_neg at h
    obtain ⟨k, hk, hkd⟩ := h
    rw [List.any_eq_true]; exact ⟨k, hk, by simpa using hkd⟩
  simp only [parseWeakObs, tsPrefix, h', if_false, hsep, hany, if_true]

theorem weak_fields (L : List Nat) (h19 : 19 ≤ L.length) (hs : SepOK L) (hd : DigitsOK L) :
    parseWeakObs L =
      (let (y, mo, d, h, mi, se) := fieldsOf L
       if FieldsOK y mo d h mi se then resMapOk (fun ds => tsValue y mo d h mi se ds) (suffixObs L)
       else .err .outOfRange) := by
  have h' : ¬ L.length < 19 := by omega
  obtain ⟨h4, h7, h10, h13, h16⟩ := hs
  have hsep : ¬ (at_ L 4 ≠ 45 ∨ at_ L 7 ≠ 45 ∨ at_ L 10 ∉ [84, 32] ∨ at_ L 13 ≠ 58 ∨ at_ L 16 ≠ 58) := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false]; omega
  have hany : digitPositions.any (fun i => !isDigitB (at_ L i)) = false := by
    rw [Bool.eq_false_iff]; intro hc
    rw [List.any_eq_true] at hc
    obtain ⟨k, hk, hkd⟩ := hc
    have := hd k hk; simp [this] at hkd
  simp only [parseWeakObs, tsPrefix, h', if_false, hsep, hany, fieldsOf, Bool.false_eq_true]
  by_cases hf : FieldsOK (num2 L 0 * 100 + num2 L 2) (num2 L 5) (num2 L 8) (num2 L 11) (num2 L 14) (num2 L 17)
  · simp only [hf, decide_true, if_true]; cases suffixObs L <;> rfl
  · simp only [hf, decide_false, if_false, Bool.false_eq_true]


theorem placeSum_lt (ds : List Nat) (m : Nat) (hm : 1 ≤ m) (hd : ∀ d ∈ ds, d ≤ 9) :
    placeSum m ds < 10 * m := by
  induction ds generalizing m with
  | nil => simp [placeSum]; omega
  | cons d t ih =>
    simp only [placeSum]
    have hd0 : d ≤ 9 := hd d (by simp)
    have h1 : m * d ≤ m * 9 := Nat.mul_le_mul_left _ hd0
    by_cases hm10 : 1 ≤ m / 10
    · have := ih (m / 10) hm10 (fun x hx => hd x (by simp [hx]))
      omega
    · have : m / 10 = 0 := by omega
      rw [this, placeSum_zero]; omega

theorem fracScanObs_digits (len i : Nat) (L : List Nat) (ds : List Nat)
    (h : fracScanObs len i L = .ok ds) : ∀ d ∈ ds, d ≤ 9 := by
  induction L generalizing i ds with
  | nil => simp [fracScanObs] at h; subst h; simp
  | cons b t ih =>
    simp only [fracScanObs] at h
    by_cases h90 : b = 90
    · simp only [h90, ite_true] at h
      by_cases hi : i = len - 1 <;> simp [hi] at h; subst h; simp
    by_cases h43 : b = 43
    · have : (43 : Nat) ≠ 90 := by decide
      simp only [h43, this, ite_true, ite_false] at h
      by_cases hi : i + 6 = len <;> simp [hi] at h; subst h; simp
    by_cases hdig : isDigitB b = true
    · simp only [h43, h90, hdig, if_true, if_false] at h
      cases hr : fracScanObs len (i + 1) t with
      | ok ds' =>
        rw [hr] at h; simp only [Res.ok.injEq] at h; subst h
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · simp [isDigitB] at hdig; omega
        · exact ih (i + 1) ds' hr d hd
      | err e => rw [hr] at h; cases h
    · simp [h43, h90, hdig] at h

theorem suffixObs_nanos_lt (L ds : List Nat) (h : suffixObs L = .ok ds) : nanosOfFrac ds < 1000000000 := by
  rw [nanosOfFrac_eq]
  have hd : ∀ d ∈ ds, d ≤ 9 := by
    unfold suffixObs at h
    split_ifs at h
    · exact fracScanObs_digits _ _ _ _ h
    all_goals (simp at h; subst h; simp)
  have := placeSum_lt ds 100000000 (by norm_num) hd
  omega

theorem daysFromCivil_le (y mo d : Nat) (hv : ValidDate y mo d) (hy : y ≤ 9999) :
    daysFromCivil y mo d ≤ 2932896 := by
  obtain ⟨hy1, hm1, hm2, hd1, hd2⟩ := hv
  unfold daysFromCivil
  rw [ts_daysBeforeYear y hy1, ts_daysBeforeMonth y mo hm1 hm2]
  have hl := ts_isLeap_iff y
  interval_cases mo <;> simp only [daysInMonth] at hd2 <;> by_cases hL : isLeap y = true <;>
    simp_all <;> omega

theorem tsValue_le (y mo d h mi se : Nat) (ds : List Nat) (hf : FieldsOK y mo d h mi se) :
    (tsValue y mo d h mi se ds).1 ≤ 253402300799 := by
  obtain ⟨hv, hy, hh, hmi, hse⟩ := hf
  have := daysFromCivil_le y mo d hv hy
  simp only [tsValue]
  omega

end HumantimeProofs
