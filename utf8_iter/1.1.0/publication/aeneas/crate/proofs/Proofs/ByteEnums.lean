import Core

open Aeneas Aeneas.Std
open utf8_iter.utf_types.utf8

namespace Utf8Iter

-- These bounds come from the byte grammar. Each theorem checks the extracted
-- range computation through its enum constants and unsigned comparisons.

theorem ascii_is (b : U8) :
    Ascii.is b = .ok (decide (0 ≤ b.val ∧ b.val ≤ 127)) := by
  have low : Ascii.to_u8 Ascii.MIN = .ok (0#u8) := by
    rw [Ascii.MIN]
    rfl
  have high : Ascii.to_u8 Ascii.MAX = .ok (127#u8) := by
    rw [Ascii.MAX]
    rfl
  unfold Ascii.is
  simp [low, high, UScalar.le_equiv]

theorem cont_is (b : U8) :
    UnconstrainedContinuation.is b = .ok (decide (128 ≤ b.val ∧ b.val ≤ 191)) := by
  have low : UnconstrainedContinuation.to_u8 UnconstrainedContinuation.MIN = .ok (128#u8) := by
    rw [UnconstrainedContinuation.MIN]
    rfl
  have high : UnconstrainedContinuation.to_u8 UnconstrainedContinuation.MAX = .ok (191#u8) := by
    rw [UnconstrainedContinuation.MAX]
    rfl
  unfold UnconstrainedContinuation.is
  simp [low, high, UScalar.le_equiv]
  split <;> simp_all

theorem lead2_is (b : U8) :
    LeadForTwoByte.is b = .ok (decide (194 ≤ b.val ∧ b.val ≤ 223)) := by
  have low : LeadForTwoByte.to_u8 LeadForTwoByte.MIN = .ok (194#u8) := by
    rw [LeadForTwoByte.MIN]
    rfl
  have high : LeadForTwoByte.to_u8 LeadForTwoByte.MAX = .ok (223#u8) := by
    rw [LeadForTwoByte.MAX]
    rfl
  unfold LeadForTwoByte.is
  simp [low, high, UScalar.le_equiv]
  split <;> simp_all

theorem lead3_is (b : U8) :
    LeadForThreeByte.is b = .ok (decide (224 ≤ b.val ∧ b.val ≤ 239)) := by
  have low : LeadForThreeByte.to_u8 LeadForThreeByte.MIN = .ok (224#u8) := by
    rw [LeadForThreeByte.MIN]
    rfl
  have high : LeadForThreeByte.to_u8 LeadForThreeByte.MAX = .ok (239#u8) := by
    rw [LeadForThreeByte.MAX]
    rfl
  unfold LeadForThreeByte.is
  simp [low, high, UScalar.le_equiv]
  split <;> simp_all

theorem lead4_is (b : U8) :
    LeadForFourByte.is b = .ok (decide (240 ≤ b.val ∧ b.val ≤ 244)) := by
  have low : LeadForFourByte.to_u8 LeadForFourByte.MIN = .ok (240#u8) := by
    rw [LeadForFourByte.MIN]
    rfl
  have high : LeadForFourByte.to_u8 LeadForFourByte.MAX = .ok (244#u8) := by
    rw [LeadForFourByte.MAX]
    rfl
  unfold LeadForFourByte.is
  simp [low, high, UScalar.le_equiv]
  split <;> simp_all

-- Enumerate only the interval of actual variants. In every branch, the
-- extracted discriminant lookup and cast reduce to the original byte.
private def intervalByte {width : Nat} (lower : Nat) (i : Fin width)
    (h : lower + i.val ≤ 255) : U8 :=
  U8.ofNat (lower + i.val) h

private theorem intervalByte_eq {width : Nat} (b : U8) (lower : Nat)
    (hLower : lower ≤ b.val) (hWidth : b.val - lower < width)
    (hByte : lower + (b.val - lower) ≤ 255) :
    intervalByte lower (⟨b.val - lower, hWidth⟩ : Fin width) hByte = b := by
  apply UScalar.eq_of_val_eq
  simp [intervalByte, Nat.add_sub_of_le hLower]

set_option maxHeartbeats 2000000

private theorem ascii_discriminant (i : Fin 128) :
    let b := intervalByte 0 i (by omega)
    ∃ e, Ascii.from_discriminant b = .ok e ∧
      Ascii.to_u8 e = .ok b := by
  fin_cases i <;> exact ⟨_, rfl, rfl⟩

theorem ascii_new (b : U8) (h : 0 ≤ b.val ∧ b.val ≤ 127) :
    ∃ e, Ascii.new_unchecked b = .ok e ∧
      Ascii.to_u8 e = .ok b := by
  have cases := ascii_discriminant ⟨b.val - 0, by omega⟩
  dsimp only at cases
  rw [intervalByte_eq b 0 h.1] at cases
  simpa [Ascii.new_unchecked, ascii_is, h, massert] using cases

private theorem cont_discriminant (i : Fin 64) :
    let b := intervalByte 128 i (by omega)
    ∃ e, UnconstrainedContinuation.from_discriminant b = .ok e ∧
      UnconstrainedContinuation.to_u8 e = .ok b := by
  fin_cases i <;> exact ⟨_, rfl, rfl⟩

theorem cont_new (b : U8) (h : 128 ≤ b.val ∧ b.val ≤ 191) :
    ∃ e, UnconstrainedContinuation.new_unchecked b = .ok e ∧
      UnconstrainedContinuation.to_u8 e = .ok b := by
  have cases := cont_discriminant ⟨b.val - 128, by omega⟩
  dsimp only at cases
  rw [intervalByte_eq b 128 h.1] at cases
  simpa [UnconstrainedContinuation.new_unchecked, cont_is, h, massert] using cases

private theorem lead2_discriminant (i : Fin 30) :
    let b := intervalByte 194 i (by omega)
    ∃ e, LeadForTwoByte.from_discriminant b = .ok e ∧
      LeadForTwoByte.to_u8 e = .ok b := by
  fin_cases i <;> exact ⟨_, rfl, rfl⟩

theorem lead2_new (b : U8) (h : 194 ≤ b.val ∧ b.val ≤ 223) :
    ∃ e, LeadForTwoByte.new_unchecked b = .ok e ∧
      LeadForTwoByte.to_u8 e = .ok b := by
  have cases := lead2_discriminant ⟨b.val - 194, by omega⟩
  dsimp only at cases
  rw [intervalByte_eq b 194 h.1] at cases
  simpa [LeadForTwoByte.new_unchecked, lead2_is, h, massert] using cases

private theorem lead3_discriminant (i : Fin 16) :
    let b := intervalByte 224 i (by omega)
    ∃ e, LeadForThreeByte.from_discriminant b = .ok e ∧
      LeadForThreeByte.to_u8 e = .ok b := by
  fin_cases i <;> exact ⟨_, rfl, rfl⟩

theorem lead3_new (b : U8) (h : 224 ≤ b.val ∧ b.val ≤ 239) :
    ∃ e, LeadForThreeByte.new_unchecked b = .ok e ∧
      LeadForThreeByte.to_u8 e = .ok b := by
  have cases := lead3_discriminant ⟨b.val - 224, by omega⟩
  dsimp only at cases
  rw [intervalByte_eq b 224 h.1] at cases
  simpa [LeadForThreeByte.new_unchecked, lead3_is, h, massert] using cases

private theorem lead4_discriminant (i : Fin 5) :
    let b := intervalByte 240 i (by omega)
    ∃ e, LeadForFourByte.from_discriminant b = .ok e ∧
      LeadForFourByte.to_u8 e = .ok b := by
  fin_cases i <;> exact ⟨_, rfl, rfl⟩

theorem lead4_new (b : U8) (h : 240 ≤ b.val ∧ b.val ≤ 244) :
    ∃ e, LeadForFourByte.new_unchecked b = .ok e ∧
      LeadForFourByte.to_u8 e = .ok b := by
  have cases := lead4_discriminant ⟨b.val - 240, by omega⟩
  dsimp only at cases
  rw [intervalByte_eq b 240 h.1] at cases
  simpa [LeadForFourByte.new_unchecked, lead4_is, h, massert] using cases

end Utf8Iter
