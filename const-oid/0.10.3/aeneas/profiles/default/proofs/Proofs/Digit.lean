import OidCore
import Specs.Oid

open Aeneas Aeneas.Std const_oid
namespace OidProof

private theorem checked_add_some (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c, Usize.checked_add a b = some c ∧ c.val = a.val + b.val := by
  have hs := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b <;> simp_all; omega

private theorem checked_sub_some (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c, Usize.checked_sub a b = some c ∧ c.val = a.val - b.val := by
  have hs := Usize.checked_sub_bv_spec a b
  cases hc : Usize.checked_sub a b <;> simp_all; omega

private theorem checked_mul_some (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c, Usize.checked_mul a b = some c ∧ c.val = a.val * b.val := by
  have hs := Usize.checked_mul_bv_spec a b
  cases hc : Usize.checked_mul a b <;> simp_all; omega

theorem base128_byte_spec (arc : U32) (pos total : Usize)
    (hpos : pos.val < total.val) (htotal : total.val ≤ 5) :
    ∃ b : U8, encoder.base128_byte arc pos total = .ok (.Ok b) ∧
      b.val = OidSpec.octet arc.val pos.val total.val := by
  have hless : pos < total := by scalar_tac
  obtain ⟨next, hnext, hnextval⟩ := checked_add_some pos 1#usize (by scalar_tac)
  obtain ⟨remaining, hremaining, hremainingval⟩ := checked_sub_some total pos (by scalar_tac)
  obtain ⟨digits, hdigits, hdigitsval⟩ := checked_sub_some remaining 1#usize (by scalar_tac)
  obtain ⟨shift, hshift, hshiftval⟩ := checked_mul_some digits 7#usize (by scalar_tac)
  have hshiftNat : shift.val = 7 * (total.val - 1 - pos.val) := by
    change shift.val = digits.val * 7 at hshiftval
    change digits.val = remaining.val - 1 at hdigitsval
    omega
  have hshiftBound : shift.val < 32 := by omega
  have hpow : 2 ^ shift.val = 128 ^ (total.val - 1 - pos.val) := by
    rw [hshiftNat, Nat.pow_mul]
  have hs := U32.ShiftRight_spec arc shift hshiftBound
  obtain ⟨shifted, hshifted, hshiftedVal⟩ :
      ∃ x : U32, (arc >>> shift : Result U32) = .ok x ∧
        x.val = arc.val >>> shift.val := by
    cases h : (arc >>> shift : Result U32) using Result.cases
    · exact ⟨_, rfl, (WP.spec_ok _ |>.mp (h ▸ hs)).1⟩
    · simp [h] at hs
    · simp [h] at hs
  let masked : U32 := shifted &&& 127#u32
  have hmasked : masked.val = shifted.val % 128 := by
    change shifted.val &&& 127 = shifted.val % 128
    exact Nat.and_two_pow_sub_one_eq_mod _ 7
  have hmaskedBound : masked.val < 128 := by omega
  let digit : U8 := UScalar.cast .U8 masked
  have hdigit : digit.val = masked.val := by
    have hbound : masked.val ≤ UScalar.max .U8 := by scalar_tac
    simpa only [digit, lift, WP.spec_ok] using UScalar.cast_inBounds_spec .U8 masked hbound
  have hnextIff : next = total ↔ pos.val + 1 = total.val := by
    change next.val = pos.val + 1 at hnextval
    constructor
    · intro h
      rw [h] at hnextval
      omega
    · intro h
      scalar_tac
  have hvalue : digit.val = (arc.val / 128 ^ (total.val - 1 - pos.val)) % 128 := by
    rw [hdigit, hmasked, hshiftedVal, Nat.shiftRight_eq_div_pow, hpow]
  simp [encoder.base128_byte, massert, hless, hnext, hremaining, hdigits, hshift, lift]
  by_cases hlast : next = total
  · refine ⟨digit ||| 0#u8, ?_, ?_⟩
    · simp [hlast, hshifted, digit, masked]
    · simpa [UScalar.val_or, OidSpec.octet, hnextIff.mp hlast] using hvalue
  · refine ⟨digit ||| 128#u8, ?_, ?_⟩
    · simp [hlast, hshifted, digit, masked]
    · have hlastNat : pos.val + 1 ≠ total.val := mt hnextIff.mpr hlast
      have hor : digit.val ||| 128 = digit.val + 128 :=
        Nat.or_two_pow_eq_add_of_lt (n := 7) (by omega)
      change digit.val ||| 128 = _
      rw [hor, hvalue]
      simp [OidSpec.octet, hlastNat]

end OidProof
