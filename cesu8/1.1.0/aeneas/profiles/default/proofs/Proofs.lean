import CesuHelpers
import Specs

open Aeneas Aeneas.Std Result
open Cesu8.Spec

namespace Cesu8.Proof

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private theorem mask6 (x : Nat) : x &&& 63 = x % 64 :=
  Nat.and_two_pow_sub_one_eq_mod x 6

private theorem join12 (a : Nat) (h : a < 4096) : 53248 ||| a = 53248 + a :=
  (Nat.two_pow_add_eq_or_of_lt (i := 12) h 13).symm

private theorem join6 (a b : Nat) (h : b < 64) : (64 * a) ||| b = 64 * a + b :=
  (Nat.two_pow_add_eq_or_of_lt (i := 6) h a).symm

private theorem tag7 (a : Nat) (h : a < 128) : 128 ||| a = 128 + a := by
  rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (n := 7) h, Nat.add_comm]

private theorem tag5 (a : Nat) (h : a < 32) : 224 ||| a = 224 + a :=
  (Nat.two_pow_add_eq_or_of_lt (i := 5) h 7).symm

@[step]
theorem dec_surrogate_spec (second third : Aeneas.Std.U8) :
    cesu8.dec_surrogate second third ⦃ out =>
      out.val = surrogateUnit second.val third.val ⦄ := by
  unfold cesu8.dec_surrogate
  repeat step
  simp only [UScalar.val_or, i3_post, i5_post, U8.cast_U32_val_eq, i4_post,
    i2_post, i1_post, i_post, UScalar.val_and, cesu8.CONT_MASK]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [show (63#u8 : Aeneas.Std.U8).val = 63 by decide,
    show (53248#u32 : Aeneas.Std.U32).val = 53248 by decide,
    show U32.size = 4294967296 by simp [U32.size, U32.numBits]]
  change (53248 ||| (64 * (second.val &&& 63)) % 4294967296) ||| (third.val &&& 63) = _
  simp only [mask6]
  rw [Nat.mod_eq_of_lt (by omega : 64 * (second.val % 64) < 4294967296),
    join12 _ (by omega)]
  have h := join6 (832 + second.val % 64) (third.val % 64) (by omega)
  rw [Nat.mul_add] at h
  simpa [surrogateUnit] using h

private theorem mask_field (x high low : Nat) :
    (x &&& ((2^high - 1) <<< low)) >>> low = (x / 2^low) % 2^high := by
  rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow ((2^high - 1) <<< low),
    Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem enc_surrogate_spec (u : Aeneas.Std.U16)
    (lo : 0xD800 ≤ u.val) (hi : u.val ≤ 0xDFFF) :
    cesu8.enc_surrogate u ⦃ out =>
      out.val.map UScalar.val = unitBytes u.val ⦄ := by
  unfold cesu8.enc_surrogate
  repeat step
  change [i3.val, i7.val, i10.val] = _
  simp only [i3_post, i7_post, i10_post,
    i2_post, i6_post, i9_post, UScalar.val_or, UScalar.cast_val_eq, i1_post, i5_post,
    i_post, i4_post, i8_post, UScalar.val_and, cesu8.TAG_CONT_U8]
  change [224 ||| (((u.val &&& 61440) >>> 12) % 256),
    128 ||| (((u.val &&& 4032) >>> 6) % 256),
    128 ||| ((u.val &&& 63) % 256)] = _
  rw [show (u.val &&& 61440) >>> 12 = (u.val / 4096) % 16 from mask_field _ 4 12,
    show (u.val &&& 4032) >>> 6 = (u.val / 64) % 64 from mask_field _ 6 6, mask6]
  rw [Nat.mod_eq_of_lt (by omega : u.val / 4096 < 16)]
  repeat rw [Nat.mod_eq_of_lt (by omega : _ < 256)]
  rw [tag5 _ (by omega), tag7 _ (by omega), tag7 _ (by omega)]
  simp [unitBytes, cont, show ¬u.val < 128 by omega, show ¬u.val < 2048 by omega]

theorem width_spec (b : Aeneas.Std.U8) :
    cesu8.unicode.utf8_char_width b ⦃ out => out.val = width b.val ⦄ := by
  unfold cesu8.unicode.utf8_char_width
  repeat step
  subst i
  rw [U8.cast_Usize_val_eq, i1_post]
  simp only [U8.cast_Usize_val_eq]
  have tableCorrect : ∀ j : Fin 256,
      (cesu8.unicode.UTF8_CHAR_WIDTH.val[j.val]).val = width j.val := by
    unfold cesu8.unicode.UTF8_CHAR_WIDTH
    decide
  exact tableCorrect ⟨b.val, by scalar_tac⟩

theorem dec_surrogates_spec (second third fifth sixth : Aeneas.Std.U8)
    (sLo : 160 ≤ second.val) (sHi : second.val ≤ 175)
    (_tLo : 128 ≤ third.val) (_tHi : third.val ≤ 191)
    (fLo : 176 ≤ fifth.val) (fHi : fifth.val ≤ 191)
    (xLo : 128 ≤ sixth.val) (xHi : sixth.val ≤ 191) :
    cesu8.dec_surrogates second third fifth sixth ⦃ out =>
      out.val.map UScalar.val = utf8Scalar
        (pairScalar (surrogateUnit second.val third.val) (surrogateUnit fifth.val sixth.val)) ⦄ := by
  unfold cesu8.dec_surrogates
  have hs : second.val % 64 = second.val - 128 := by omega
  have hf : fifth.val % 64 = fifth.val - 128 := by omega
  have high : 55296 ≤ surrogateUnit second.val third.val ∧
      surrogateUnit second.val third.val ≤ 56319 := by
    unfold surrogateUnit
    omega
  have low : 56320 ≤ surrogateUnit fifth.val sixth.val ∧
      surrogateUnit fifth.val sixth.val ≤ 57343 := by
    unfold surrogateUnit
    omega
  step
  step
  step
  step
  step
  step
  have shifted : i1.val = 1024 * i.val := by
    rw [i1_post, Nat.shiftLeft_eq, Nat.mul_comm]
    rw [show U32.size = 4294967296 by simp [U32.size, U32.numBits]]
    exact Nat.mod_eq_of_lt (by omega)
  have combined : i3.val = 1024 * i.val + i2.val := by
    rw [i3_post, UScalar.val_or, shifted]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 10) (by omega : i2.val < 1024) i.val).symm
  repeat step
  have scalarValue : c.val =
      pairScalar (surrogateUnit second.val third.val) (surrogateUnit fifth.val sixth.val) := by
    rw [c_post, combined, i_post, i2_post, s1_post, s2_post]
    unfold pairScalar
    rw [Nat.add_assoc]
  have scalarMin : 65536 ≤ c.val := by omega
  have scalarMax : c.val ≤ 1114111 := by omega
  change [i7.val, i11.val, i15.val, i18.val] = _
  simp only [i7_post, i11_post, i15_post, i18_post, i6_post, i10_post, i14_post, i17_post,
    UScalar.val_or, UScalar.cast_val_eq, i5_post, i9_post, i13_post,
    i4_post, i8_post, i12_post, i16_post, UScalar.val_and, cesu8.TAG_CONT_U8]
  change [240 ||| (((c.val &&& 1835008) >>> 18) % 256),
    128 ||| (((c.val &&& 258048) >>> 12) % 256),
    128 ||| (((c.val &&& 4032) >>> 6) % 256),
    128 ||| ((c.val &&& 63) % 256)] = _
  rw [show (c.val &&& 1835008) >>> 18 = (c.val / 262144) % 8 from mask_field _ 3 18,
    show (c.val &&& 258048) >>> 12 = (c.val / 4096) % 64 from mask_field _ 6 12,
    show (c.val &&& 4032) >>> 6 = (c.val / 64) % 64 from mask_field _ 6 6, mask6]
  rw [Nat.mod_eq_of_lt (by omega : c.val / 262144 < 8)]
  repeat rw [Nat.mod_eq_of_lt (by omega : _ < 256)]
  rw [(Nat.two_pow_add_eq_or_of_lt (i := 4) (by omega : c.val / 262144 < 16) 15).symm,
    tag7 _ (by omega), tag7 _ (by omega), tag7 _ (by omega), ← scalarValue]
  simp [utf8Scalar, cont, show ¬c.val < 65536 by omega]

end Cesu8.Proof
