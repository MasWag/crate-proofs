import FastrandCore

open Aeneas Aeneas.Std Result

namespace Fastrand

private theorem success_of_total {α : Type} {operation : Result α} {post : α → Prop}
    (verified : WP.spec operation post) :
    ∃ out, operation = .ok out ∧ post out := by
  cases operation using Result.cases with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp verified⟩
  | vis e k => exact ((WP.spec_vis e k).mp verified).elim
  | div => exact (WP.spec_div.mp verified).elim

private theorem product_lt_square {a b base : Nat} (ha : a < base) (hb : b < base) :
    a * b < base * base :=
  Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (Nat.zero_lt_of_lt hb)

theorem mul_high_u32_exact (a b : Aeneas.Std.U32) :
    ∃ out, fastrand.mul_high_u32 a b = .ok out ∧ out.val = a.val * b.val / 2^32 := by
  have bound : a.val * b.val < 2^64 := product_lt_square a.hBounds b.hBounds
  have highBound : a.val * b.val / 2^32 < 2^32 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr bound
  apply success_of_total
  unfold fastrand.mul_high_u32
  simp only [lift, bind_ok]
  apply WP.spec_bind (U64.mul_spec (by
    rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq, U64.max_eq]
    exact Nat.le_sub_one_of_lt bound))
  intro product productEq
  apply WP.spec_bind (U64.ShiftRight_IScalar_spec product 32#i32 (by decide) (by decide))
  intro hi hiEq
  rw [WP.spec_ok, UScalar.cast_val_eq, hiEq.1, Nat.shiftRight_eq_div_pow]
  have productVal : product.val = a.val * b.val := by
    simpa only [U32.cast_U64_val_eq] using productEq
  change product.val / 2^32 % 2^32 = _
  rw [productVal, Nat.mod_eq_of_lt highBound]

theorem mul_high_u64_exact (a b : Aeneas.Std.U64) :
    ∃ out, fastrand.mul_high_u64 a b = .ok out ∧ out.val = a.val * b.val / 2^64 := by
  have bound : a.val * b.val < 2^128 := product_lt_square a.hBounds b.hBounds
  have highBound : a.val * b.val / 2^64 < 2^64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr bound
  apply success_of_total
  unfold fastrand.mul_high_u64
  simp only [lift, bind_ok]
  apply WP.spec_bind (U128.mul_spec (by
    rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq, U128.max_eq]
    exact Nat.le_sub_one_of_lt bound))
  intro product productEq
  apply WP.spec_bind (U128.ShiftRight_IScalar_spec product 64#i32 (by decide) (by decide))
  intro hi hiEq
  rw [WP.spec_ok, UScalar.cast_val_eq, hiEq.1, Nat.shiftRight_eq_div_pow]
  have productVal : product.val = a.val * b.val := by
    simpa only [U64.cast_U128_val_eq] using productEq
  change product.val / 2^64 % 2^64 = _
  rw [productVal, Nat.mod_eq_of_lt highBound]

private theorem limb_product (base a b : Nat) (base_pos : 0 < base) :
    let aLo := a % base
    let aHi := a / base
    let bLo := b % base
    let bHi := b / base
    aHi * bHi + aHi * bLo / base + aLo * bHi / base +
      ((aHi * bLo) % base + (aLo * bHi) % base + aLo * bLo / base) / base =
      a * b / (base * base) := by
  intro aLo aHi bLo bHi
  let lowLow := aLo * bLo
  let highLow := aHi * bLo
  let lowHigh := aLo * bHi
  let highHigh := aHi * bHi
  let middle := highLow % base + lowHigh % base + lowLow / base
  let high := highHigh + highLow / base + lowHigh / base
  have expanded : a * b = lowLow % base + base * (middle + base * high) := calc
    a * b = (aLo + base * aHi) * (bLo + base * bHi) :=
      congrArg₂ (· * ·) (Nat.mod_add_div a base).symm (Nat.mod_add_div b base).symm
    _ = lowLow + base * (highLow + lowHigh) + base * base * highHigh := by
      dsimp only [lowLow, highLow, lowHigh, highHigh]
      ring
    _ = (lowLow % base + base * (lowLow / base)) +
        base * ((highLow % base + base * (highLow / base)) +
                (lowHigh % base + base * (lowHigh / base))) +
        base * base * highHigh := by
      rw [Nat.mod_add_div, Nat.mod_add_div, Nat.mod_add_div]
    _ = _ := by
      dsimp only [middle, high]
      ring
  change high + middle / base = _
  rw [← Nat.div_div_eq_div_mul, expanded, Nat.add_mul_div_left _ _ base_pos,
    Nat.div_eq_of_lt (Nat.mod_lt _ base_pos), Nat.zero_add, Nat.add_mul_div_left _ _ base_pos]
  exact Nat.add_comm _ _

local notation "B" => (2^64 : Nat)

private theorem shift64 (x : Aeneas.Std.U128) :
    (x >>> 64#i32) ⦃ z => z.val = x.val / B ⦄ := by
  apply WP.spec_mono (U128.ShiftRight_IScalar_spec x 64#i32 (by decide) (by decide))
  intro z hz
  exact hz.1.trans (Nat.shiftRight_eq_div_pow _ _)

private theorem low_limb_val (x : Aeneas.Std.U128) :
    (UScalar.cast .U128 (UScalar.cast .U64 x)).val = x.val % B := by
  rw [U64.cast_U128_val_eq, UScalar.cast_val_eq]
  rfl

private theorem widened_in_limb (x : Aeneas.Std.U64) :
    (UScalar.cast .U128 x).val < B := by
  rw [U64.cast_U128_val_eq]
  exact x.hBounds

private theorem limb_mul {a b : Aeneas.Std.U128} (ha : a.val < B) (hb : b.val < B) :
    a * b ⦃ z => z.val = a.val * b.val ⦄ :=
  U128.mul_spec (by
    rw [U128.max_eq]
    exact Nat.le_sub_one_of_lt (product_lt_square ha hb))

private theorem checked_add {a b : Aeneas.Std.U128} (fits : a.val + b.val < 2^128) :
    a + b ⦃ z => z.val = a.val + b.val ⦄ :=
  U128.add_spec (by
    rw [U128.max_eq]
    exact Nat.le_sub_one_of_lt fits)

theorem mul_high_u128_exact (a b : Aeneas.Std.U128) :
    ∃ out, fastrand.mul_high_u128 a b = .ok out ∧ out.val = a.val * b.val / 2^128 := by
  let aLo := a.val % B
  let aHi := a.val / B
  let bLo := b.val % B
  let bHi := b.val / B
  let lowLow := aLo * bLo
  let highLow := aHi * bLo
  let lowHigh := aLo * bHi
  let highHigh := aHi * bHi
  let middle := highLow % B + lowHigh % B + lowLow / B
  let high := highHigh + highLow / B + lowHigh / B
  have formula : high + middle / B = a.val * b.val / 2^128 :=
    limb_product B a.val b.val (by decide)
  have resultFits : high + middle / B < 2^128 := by
    rw [formula]
    exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (product_lt_square a.hBounds b.hBounds)
  have aHiBound : aHi < B := (Nat.div_lt_iff_lt_mul (by decide)).mpr a.hBounds
  have bHiBound : bHi < B := (Nat.div_lt_iff_lt_mul (by decide)).mpr b.hBounds
  have lowCarryBound : lowLow / B < B :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr
      (product_lt_square (Nat.mod_lt a.val (by decide)) (Nat.mod_lt b.val (by decide)))
  have middleFits : middle < 2^128 := by
    have leftBound : highLow % B < B := Nat.mod_lt _ (by decide)
    have rightBound : lowHigh % B < B := Nat.mod_lt _ (by decide)
    change highLow % B + lowHigh % B + lowLow / B < 2^128
    omega
  apply success_of_total
  unfold fastrand.mul_high_u128
  simp only [lift, bind_ok]
  apply WP.spec_bind (shift64 a)
  intro aShift aShiftVal
  apply WP.spec_bind (shift64 b)
  intro bShift bShiftVal
  have aHighVal : (UScalar.cast .U128 (UScalar.cast .U64 aShift)).val = aHi := by
    rw [low_limb_val, aShiftVal, Nat.mod_eq_of_lt aHiBound]
  have bHighVal : (UScalar.cast .U128 (UScalar.cast .U64 bShift)).val = bHi := by
    rw [low_limb_val, bShiftVal, Nat.mod_eq_of_lt bHiBound]
  apply WP.spec_bind (limb_mul (widened_in_limb _) (widened_in_limb _))
  intro ll llVal
  have llEq : ll.val = lowLow := by rwa [low_limb_val, low_limb_val] at llVal
  apply WP.spec_bind (shift64 ll)
  intro lowCarry lowCarryVal
  apply WP.spec_bind (limb_mul (widened_in_limb _) (widened_in_limb _))
  intro hl hlVal
  have hlEq : hl.val = highLow := by rwa [aHighVal, low_limb_val] at hlVal
  apply WP.spec_bind (limb_mul (widened_in_limb _) (widened_in_limb _))
  intro lh lhVal
  have lhEq : lh.val = lowHigh := by rwa [low_limb_val, bHighVal] at lhVal
  apply WP.spec_bind (checked_add (by
    rw [low_limb_val, low_limb_val, hlEq, lhEq]
    have : highLow % B + lowHigh % B ≤ middle := Nat.le_add_right _ _
    exact this.trans_lt middleFits))
  intro crossSum crossSumVal
  have crossSumEq : crossSum.val = highLow % B + lowHigh % B := by
    rwa [low_limb_val, low_limb_val, hlEq, lhEq] at crossSumVal
  apply WP.spec_bind (checked_add (by
    rwa [crossSumEq, lowCarryVal, llEq]))
  intro mid midVal
  have midEq : mid.val = middle := by rwa [crossSumEq, lowCarryVal, llEq] at midVal
  apply WP.spec_bind (shift64 mid)
  intro carry carryVal
  apply WP.spec_bind (limb_mul (widened_in_limb _) (widened_in_limb _))
  intro hh hhVal
  have hhEq : hh.val = highHigh := by rwa [aHighVal, bHighVal] at hhVal
  apply WP.spec_bind (shift64 hl)
  intro highLowTop highLowTopVal
  apply WP.spec_bind (checked_add (by
    rw [hhEq, highLowTopVal, hlEq]
    exact (Nat.le_add_right _ _).trans_lt ((Nat.le_add_right high _).trans_lt resultFits)))
  intro upperPartial upperPartialVal
  have partialEq : upperPartial.val = highHigh + highLow / B := by
    rwa [hhEq, highLowTopVal, hlEq] at upperPartialVal
  apply WP.spec_bind (shift64 lh)
  intro lowHighTop lowHighTopVal
  apply WP.spec_bind (checked_add (by
    rw [partialEq, lowHighTopVal, lhEq]
    exact (Nat.le_add_right high _).trans_lt resultFits))
  intro upper upperVal
  have upperEq : upper.val = high := by rwa [partialEq, lowHighTopVal, lhEq] at upperVal
  apply WP.spec_mono (checked_add (by rwa [upperEq, carryVal, midEq]))
  intro out outVal
  rw [outVal, upperEq, carryVal, midEq, formula]

end Fastrand
