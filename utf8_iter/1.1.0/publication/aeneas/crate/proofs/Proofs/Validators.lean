import Core
import Proofs.ByteEnums
import Proofs.Grammar

open Aeneas Aeneas.Std Result
open utf8_iter.utf_types.utf8

namespace Utf8Iter
-- The proof checks both parts of the actual generated 384-byte table.
private def trailBits (b : Nat) : Std.U8 :=
  if b < 0x80 ∨ b > 0xbf then 252#u8
  else if b < 0x90 then 84#u8
  else if b < 0xa0 then 148#u8
  else 164#u8

private def leadLane (b : Nat) : Std.U8 :=
  if b < 0x80 then trailBits (128 + b)
  else if b = 0xe0 then 16#u8
  else if b = 0xed then 32#u8
  else if b = 0xf0 then 64#u8
  else if b = 0xf4 then 128#u8
  else if 0xc2 ≤ b ∧ b ≤ 0xf4 then 8#u8
  else 4#u8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem leadLane_check :
    ∀ b : Fin 256, UTF8_DATA.table.val[128 + b.val]! = leadLane b.val := by
  unfold UTF8_DATA
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem trailBits_check :
    ∀ b : Fin 256, UTF8_DATA.table.val[b.val]! = trailBits b.val := by
  unfold UTF8_DATA
  decide

open WP
set_option maxHeartbeats 500000 in
@[step] theorem lookup_spec (b c : Std.U8) :
    Utf8Data.lookup UTF8_DATA b c ⦃ x => x = trailBits c.val &&& leadLane b.val ⦄ := by
  unfold Utf8Data.lookup
  simp only [lift]
  step as ⟨trail, htrail⟩
  step as ⟨index, hindex⟩
  step as ⟨lead, hlead⟩
  have cb : c.val < 256 := by scalar_tac
  have bb : b.val < 256 := by scalar_tac
  rw [htrail, hlead]
  rw [← getElem!_pos, ← getElem!_pos]
  rw [U8.cast_Usize_val_eq, hindex, U8.cast_Usize_val_eq, Nat.add_comm b.val 128]
  rw [trailBits_check ⟨c.val, cb⟩, leadLane_check ⟨b.val, bb⟩]
private def check2 (a b : U8) : U8 := trailBits b.val &&& leadLane a.val

-- The second byte affects validation through four continuation range classes.
private def secondClass (b : Nat) : Fin 4 :=
  if b < 128 ∨ 191 < b then 0
  else if b < 144 then 1
  else if b < 160 then 2
  else 3

private def representative (lane : Fin 4) : Nat :=
  [0, 128, 144, 160][lane.val]!

private def mask (lane : Fin 4) : U8 := trailBits (representative lane)

private theorem trailBits_representative (b : Nat) :
    trailBits b = mask (secondClass b) := by
  unfold trailBits secondClass
  split_ifs <;> rfl

private theorem allowedSecond_representative (a b : Nat) :
    Spec.allowedSecond a b = Spec.allowedSecond a (representative (secondClass b)) := by
  unfold secondClass Spec.allowedSecond
  split
  all_goals
    unfold Spec.between representative
    split_ifs <;> norm_num <;> omega

private def byte (b : Fin 256) : U8 := U8.ofNatCore b.val b.isLt

private theorem byte_val (b : Fin 256) : (byte b).val = b.val := by
  simp [byte]

private theorem byte_id (b : U8) : byte ⟨b.val, by scalar_tac⟩ = b := by
  apply UScalar.eq_of_val_eq
  exact byte_val _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem check2_finite :
    ∀ (a : Fin 256) (lane : Fin 4),
      (mask lane &&& leadLane a.val = 0#u8) ↔
        194 ≤ a.val ∧ a.val ≤ 244 ∧ Spec.allowedSecond a.val (representative lane) = true := by
  decide

private theorem check2_zero (a b : U8) :
    check2 a b = 0#u8 ↔ prefixTwo a b := by
  unfold check2 prefixTwo
  rw [trailBits_representative, allowedSecond_representative a.val b.val]
  exact check2_finite ⟨a.val, by scalar_tac⟩ (secondClass b.val)

private def topTwo (x : U8) : U8 := U8.ofNat (x.val / 64) (by scalar_tac)

private theorem topTwo_spec (x : U8) :
    (x >>> 6#i32) = .ok (topTwo x) := by
  change UScalar.shiftRight_IScalar x 6#i32 = _
  simp [UScalar.shiftRight_IScalar, UScalar.shiftRight]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

def preparedTwo (a b : U8) : PreparedTwoBytes :=
  { first := a, second := b, check := check2 a b }

def preparedThree (a b c : U8) : PreparedThreeBytes :=
  { first := a, second := b, third := c, check := check2 a b ||| topTwo c }

theorem prepared_two_spec (a b : U8) :
    PreparedTwoBytes.new a b ⦃ p => p = preparedTwo a b ⦄ := by
  unfold PreparedTwoBytes.new
  step
  simp_all [preparedTwo, check2]

theorem prepared_three_with_spec (a b c : U8) :
    PreparedThreeBytes.new_with_prepared (preparedTwo a b) c
      ⦃ p => p = preparedThree a b c ⦄ := by
  simp [PreparedThreeBytes.new_with_prepared, topTwo_spec, preparedTwo, preparedThree, lift]

theorem prepared_three_spec (a b c : U8) :
    PreparedThreeBytes.new a b c ⦃ p => p = preparedThree a b c ⦄ := by
  unfold PreparedThreeBytes.new
  step with prepared_two_spec as ⟨p, hp⟩
  subst p
  exact prepared_three_with_spec a b c

theorem prefix_two_spec (a b : U8) :
    PreparedTwoBytes.sequence_prefix (preparedTwo a b)
      ⦃ out => out = decide (prefixTwo a b) ⦄ := by
  simp [PreparedTwoBytes.sequence_prefix, preparedTwo, check2_zero]

private def tagClass (x : U8) : Fin 4 := ⟨x.val / 64, by scalar_tac⟩
private def tagByte (tag : Fin 4) : U8 := U8.ofNat tag.val (by have := tag.isLt; scalar_tac)
private def tagRep (tag : Fin 4) : U8 :=
  U8.ofNat (64 * tag.val) (by have := tag.isLt; scalar_tac)

private theorem topTwo_rep (tag : Fin 4) : topTwo (tagRep tag) = tagByte tag := by
  apply UScalar.eq_of_val_eq
  simp [topTwo, tagRep, tagByte]

private theorem topTwo_tagClass (x : U8) : topTwo x = tagByte (tagClass x) := by
  rfl

private theorem tagClass_cont (x : U8) : (tagClass x).val = 2 ↔ 128 ≤ x.val ∧ x.val ≤ 191 := by
  unfold tagClass
  dsimp
  omega

-- The checks inspect only the lead and combined flags. The third and fourth
-- bytes contribute only their top two bits. Each finite proof therefore covers
-- every original byte by checking representatives of these classes.
private def synthetic (a : Fin 256) (lane tag : Fin 4) : PreparedThreeBytes :=
  { first := byte a, second := 0#u8, third := 0#u8,
    check := mask lane &&& leadLane a.val ||| tagByte tag }

private def leftShift (x : U16) (n : Nat) : U16 := ⟨x.bv.shiftLeft n⟩

private theorem leftShift_four (x : U16) : (x <<< 4#i32) = .ok (leftShift x 4) := by
  change UScalar.shiftLeft_IScalar x 4#i32 = _
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, leftShift]

private theorem leftShift_eight (x : U16) : (x <<< 8#i32) = .ok (leftShift x 8) := by
  change UScalar.shiftLeft_IScalar x 8#i32 = _
  simp [UScalar.shiftLeft_IScalar, UScalar.shiftLeft, leftShift]

private def threeMask (p : PreparedThreeBytes) : Bool :=
  decide ((leftShift (UScalar.cast .U16 (p.first &&& 240#u8)) 4) |||
    UScalar.cast .U16 p.check = 3586#u16)

private def prefixFourMask (p : PreparedThreeBytes) : Bool :=
  decide ((leftShift (UScalar.cast .U16 p.check) 8) |||
    UScalar.cast .U16 (p.first &&& 248#u8) = 752#u16)

private def fourMask (p : PreparedThreeBytes) (top : U8) : Bool :=
  decide ((leftShift (UScalar.cast .U16 p.check) 8) |||
    UScalar.cast .U16 ((p.first &&& 248#u8) ||| top) = 754#u16)

private theorem three_mask_eq (p : PreparedThreeBytes) :
    ThreeByteSequence.is_with_prepared p = .ok (threeMask p) := by
  simp [ThreeByteSequence.is_with_prepared, threeMask, lift, leftShift_four]

private theorem prefix_four_mask_eq (p : PreparedThreeBytes) :
    PreparedThreeBytes.prefix_of_four_byte p = .ok (prefixFourMask p) := by
  simp [PreparedThreeBytes.prefix_of_four_byte, prefixFourMask, lift, leftShift_eight]

private theorem four_mask_eq (p : PreparedThreeBytes) (d : U8) :
    FourByteSequence.is_with_prepared p d = .ok (fourMask p (topTwo d)) := by
  unfold FourByteSequence.is_with_prepared
  rw [topTwo_spec]
  simp [fourMask, lift, leftShift_eight]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem three_finite :
    ∀ (a : Fin 256) (lane tag : Fin 4),
      threeMask (synthetic a lane tag) =
        decide (224 ≤ a.val ∧ a.val ≤ 239 ∧
          (194 ≤ a.val ∧ a.val ≤ 244 ∧ Spec.allowedSecond a.val (representative lane) = true)
          ∧ tag.val = 2) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem prefix_four_finite :
    ∀ (a : Fin 256) (lane tag : Fin 4),
      prefixFourMask (synthetic a lane tag) =
        decide (240 ≤ a.val ∧ a.val ≤ 244 ∧
          (194 ≤ a.val ∧ a.val ≤ 244 ∧ Spec.allowedSecond a.val (representative lane) = true)
          ∧ tag.val = 2) := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem four_finite :
    ∀ (a : Fin 256) (lane tag last : Fin 4),
      fourMask (synthetic a lane tag) (tagByte last) =
        decide ((240 ≤ a.val ∧ a.val ≤ 244 ∧
          (194 ≤ a.val ∧ a.val ≤ 244 ∧ Spec.allowedSecond a.val (representative lane) = true)
          ∧ tag.val = 2) ∧ last.val = 2) := by
  decide

private theorem three_is_eq (a b c : U8) :
    ThreeByteSequence.is_with_prepared (preparedThree a b c) = .ok (decide (validThree a b c)) := by
  rw [three_mask_eq]
  congr 1
  have h := three_finite ⟨a.val, by scalar_tac⟩ (secondClass b.val) (tagClass c)
  simp only [threeMask, synthetic, byte_id] at h
  simp only [threeMask, preparedThree, check2, trailBits_representative, topTwo_tagClass,
    validThree, prefixTwo, ← tagClass_cont, allowedSecond_representative a.val b.val]
  exact h

theorem prefix_four_spec (a b c : U8) :
    PreparedThreeBytes.prefix_of_four_byte (preparedThree a b c)
      ⦃ out => out = decide (prefixFour a b c) ⦄ := by
  have h := prefix_four_finite ⟨a.val, by scalar_tac⟩ (secondClass b.val) (tagClass c)
  simp only [prefixFourMask, synthetic, byte_id] at h
  rw [prefix_four_mask_eq]
  simp only [spec_ok, prefixFourMask, preparedThree, check2, trailBits_representative, topTwo_tagClass,
    prefixFour, prefixTwo, ← tagClass_cont, allowedSecond_representative a.val b.val]
  exact h

private theorem four_is_eq (a b c d : U8) :
    FourByteSequence.is_with_prepared (preparedThree a b c) d =
      .ok (decide (validFour a b c d)) := by
  rw [four_mask_eq]
  congr 1
  have h := four_finite ⟨a.val, by scalar_tac⟩ (secondClass b.val) (tagClass c) (tagClass d)
  simp only [fourMask, synthetic, byte_id] at h
  simp only [fourMask, preparedThree, check2, trailBits_representative,
    topTwo_tagClass, validFour, prefixFour, prefixTwo, ← tagClass_cont,
    allowedSecond_representative a.val b.val]
  exact h


def asciiView (x : Ascii) (a : U8) : Prop :=
  x.to_u8 = .ok a

def twoView (x : TwoByteSequence) (a b : U8) : Prop :=
  x.first.to_u8 = .ok a ∧ x.second.to_u8 = .ok b

def threeView (x : ThreeByteSequence) (a b c : U8) : Prop :=
  x.first.to_u8 = .ok a ∧ x.second.to_u8 = .ok b ∧ x.third.to_u8 = .ok c

def fourView (x : FourByteSequence) (a b c d : U8) : Prop :=
  x.first.to_u8 = .ok a ∧ x.second.to_u8 = .ok b ∧
    x.third.to_u8 = .ok c ∧ x.fourth.to_u8 = .ok d

private theorem prefixTwo_trail {a b : U8} (h : prefixTwo a b) :
    128 ≤ b.val ∧ b.val ≤ 191 := by
  have h := h.2.2
  unfold Spec.allowedSecond at h
  split at h
  all_goals
    simp [Spec.between] at h
    omega

theorem ascii_try_spec (a : U8) : Ascii.try_new a
    ⦃ out => match out with
      | .Ok x => a.val ≤ 127 ∧ asciiView x a
      | .Err _ => ¬ (a.val ≤ 127) ⦄ := by
  unfold Ascii.try_new
  rw [ascii_is]
  by_cases h : a.val ≤ 127
  · obtain ⟨x, hx, hv⟩ := ascii_new a ⟨Nat.zero_le _, h⟩
    simp [h, hx, asciiView, hv]
  · simp [h]

private theorem two_is_eq (a b : U8) :
    TwoByteSequence.is a b = .ok (decide (validTwo a b)) := by
  unfold TwoByteSequence.is
  rw [lead2_is]
  by_cases h : 194 ≤ a.val ∧ a.val ≤ 223
  · simp [h, validTwo, cont_is]
  · simp [h, show ¬ validTwo a b by intro hv; exact h ⟨hv.1, hv.2.1⟩]

theorem two_try_spec (a b : U8) : TwoByteSequence.try_new a b
    ⦃ out => match out with
      | .Ok x => validTwo a b ∧ twoView x a b
      | .Err _ => ¬ validTwo a b ⦄ := by
  unfold TwoByteSequence.try_new
  rw [two_is_eq]
  by_cases h : validTwo a b
  · obtain ⟨x, hx, hxa⟩ := lead2_new a ⟨h.1, h.2.1⟩
    obtain ⟨y, hy, hyb⟩ := cont_new b h.2.2
    simp [h, TwoByteSequence.new_unchecked, two_is_eq, hx, hy, twoView, hxa, hyb, massert]
  · simp [h]

private theorem three_is_spec (a b c : U8) :
    ThreeByteSequence.is a b c ⦃ out => out = decide (validThree a b c) ⦄ := by
  unfold ThreeByteSequence.is
  step with prepared_three_spec as ⟨p, hp⟩
  subst p
  rw [three_is_eq]
  simp

theorem three_try_spec (a b c : U8) :
    ThreeByteSequence.try_new_with_prepared (preparedThree a b c)
      ⦃ out => match out with
        | .Ok x => validThree a b c ∧ threeView x a b c
        | .Err _ => ¬ validThree a b c ⦄ := by
  unfold ThreeByteSequence.try_new_with_prepared
  rw [three_is_eq]
  by_cases h : validThree a b c
  · obtain ⟨x, hx, hxa⟩ := lead3_new a ⟨h.1, h.2.1⟩
    obtain ⟨y, hy, hyb⟩ := cont_new b (prefixTwo_trail h.2.2.1)
    obtain ⟨z, hz, hzc⟩ := cont_new c h.2.2.2
    simp [h]
    unfold ThreeByteSequence.new_unchecked
    simp only [preparedThree]
    step with three_is_spec as ⟨valid, hv⟩
    simp [h] at hv
    simp [hv, hx, hy, hz, threeView, hxa, hyb, hzc, massert]
  · simp [h]

private theorem four_is_spec (a b c d : U8) :
    FourByteSequence.is a b c d ⦃ out => out = decide (validFour a b c d) ⦄ := by
  unfold FourByteSequence.is
  step with prepared_three_spec as ⟨p, hp⟩
  subst p
  rw [four_is_eq]
  simp

theorem four_try_spec (a b c d : U8) :
    FourByteSequence.try_new_with_prepared (preparedThree a b c) d
      ⦃ out => match out with
        | .Ok x => validFour a b c d ∧ fourView x a b c d
        | .Err _ => ¬ validFour a b c d ⦄ := by
  unfold FourByteSequence.try_new_with_prepared
  rw [four_is_eq]
  by_cases h : validFour a b c d
  · obtain ⟨w, hw, hwa⟩ := lead4_new a ⟨h.1.1, h.1.2.1⟩
    obtain ⟨x, hx, hxb⟩ := cont_new b (prefixTwo_trail h.1.2.2.1)
    obtain ⟨y, hy, hyc⟩ := cont_new c h.1.2.2.2
    obtain ⟨z, hz, hzd⟩ := cont_new d h.2
    simp [h]
    unfold FourByteSequence.new_unchecked
    simp only [preparedThree]
    step with four_is_spec as ⟨valid, hv⟩
    simp [h] at hv
    simp [hv, hw, hx, hy, hz, fourView, hwa, hxb, hyc, hzd, massert]
  · simp [h]

end Utf8Iter
