import Core

open Aeneas Aeneas.Std
open base64ct

namespace Base64Proofs

def lineBytes : line_ending.LineEnding → List Nat
  | .CR => [13]
  | .LF => [10]
  | .CRLF => [13, 10]

theorem line_bytes_spec (ending : line_ending.LineEnding) :
    ∃ bytes, line_ending.LineEnding.as_bytes ending = .ok bytes ∧
      bytes.val.map (·.val) = lineBytes ending := by
  cases ending <;> simp [line_ending.LineEnding.as_bytes, lineBytes,
    line_ending.CHAR_CR, line_ending.CHAR_LF, Array.to_slice, Array.make]

theorem line_len_spec (ending : line_ending.LineEnding) :
    ∃ n, line_ending.LineEnding.len ending = .ok n ∧ n.val = (lineBytes ending).length := by
  obtain ⟨bytes, hbytes, hval⟩ := line_bytes_spec ending
  refine ⟨bytes.len, ?_, ?_⟩
  · simp [line_ending.LineEnding.len, hbytes]
  · simpa using congrArg List.length hval

theorem decoded_len_spec (n : Usize) :
    encoding.decoded_len n ⦃ out => out.val = 3 * n.val / 4 ⦄ := by
  unfold encoding.decoded_len
  step*

def encodedLength (n : Nat) (padded : Bool) : Nat :=
  if padded then 4 * ((n + 2) / 3) else (4 * n + 2) / 3

private theorem bv_clear_low (w : Nat) (h : w = 32 ∨ w = 64) (x : BitVec w) :
    x &&& ~~~(3#w) = (x >>> 2) <<< 2 := by
  rw [BitVec.shiftLeft_ushiftRight]
  congr 1
  rcases h with h | h <;> subst w <;> decide +kernel

private theorem clear_low (x : Usize) :
    (x &&& ~~~3#usize).val = 4 * (x.val / 4) := by
  have h := bv_clear_low UScalarTy.Usize.numBits
    (by simpa only [UScalarTy.Usize_numBits_eq] using System.Platform.numBits_eq)
    (show BitVec UScalarTy.Usize.numBits from x.bv)
  change (x &&& ~~~3#usize).bv.toNat = _
  rw [UScalar.bv_and, UScalar.bv_not]
  have hc : (3#usize).bv = (3#UScalarTy.Usize.numBits) := by
    apply BitVec.eq_of_toNat_eq
    change (3#usize).val = _
    simp [BitVec.toNat_ofNat]
    rcases System.Platform.numBits_eq with h32 | h64
    · simp [h32]
    · simp [h64]
  rw [hc, h, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  change (x.val / 4 * 4) % 2 ^ UScalarTy.Usize.numBits = _
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := x.bv.isLt
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem encoded_len_inner_spec (n : Usize) (padded : Bool) :
    encoding.encoded_len_inner n padded ⦃ out =>
      match out with
      | none => Usize.max < 4 * n.val
      | some len => 4 * n.val ≤ Usize.max ∧ len.val = encodedLength n.val padded ⦄ := by
  have hmax : 1 ≤ Usize.max := by scalar_tac
  unfold encoding.encoded_len_inner
  step*
  · rw [i3_post, i2_post, clear_low]
    simp only [encodedLength, ↓reduceIte]
    have hopt : o = some q := by assumption
    rw [hopt] at o_post
    rcases o_post with ⟨hb, hq, _⟩
    omega
  case hmax =>
    have hopt : o = some q := by assumption
    rw [hopt] at o_post
    have hb : (i1 != 0#usize).toNat ≤ 1 := by cases (i1 != 0#usize) <;> decide
    rw [i_post, i2_post]
    omega
  · have hopt : o = some q := by assumption
    rw [hopt] at o_post
    rcases o_post with ⟨hb, hq, _⟩
    simp only [encodedLength, Bool.false_eq_true, ↓reduceIte]
    by_cases he : i1 = 0#usize
    · have hz : i1.val = 0 := by simpa using congrArg UScalar.val he
      simp [he] at i2_post
      omega
    · have hbne : (i1 != 0#usize) = true := bne_iff_ne.mpr he
      simp [hbne] at i2_post
      have hz : i1.val ≠ 0 := by simpa [UScalar.eq_equiv] using he
      omega

end Base64Proofs
