import IndexedProofs

open Cesu8.IndexedSpec

namespace Cesu8.Indexed

private theorem token_codepoint (v : Variant) {input output : List Nat}
    (token : CanonicalChunk v input output) :
    ∃ point, Char.isValidCharNat point ∧ input = encodeScalar v point ∧ output = utf8Scalar point := by
  cases token with
  | ascii b small nonzero =>
    refine ⟨b, Or.inl (by omega), ?_, ?_⟩
    have noEscape : ¬ (v = .java ∧ b = 0) := fun h => nonzero h.1 h.2
    · simp [encodeScalar, unitBytes, small, noEscape, show b < 65536 by omega]
    · simp [utf8Scalar, unitBytes, small, show b < 65536 by omega]
  | javaNul hv =>
    exact ⟨0, Or.inl (by decide), by simp [encodeScalar, hv], by simp [utf8Scalar, unitBytes]⟩
  | two a b lead tail =>
    let p := 64 * (a - 192) + (b - 128)
    have bounds : 128 ≤ p ∧ p < 2048 := by dsimp [p]; omega
    have bytesEq : unitBytes p = [a,b] := by
      simp [unitBytes, show ¬p < 128 by omega, bounds.2, cont]
      dsimp [p]
      omega
    refine ⟨p, Or.inl (by omega), ?_, ?_⟩
    · simp [encodeScalar, show p ≠ 0 by omega, show p < 65536 by omega, bytesEq]
    · simp [utf8Scalar, show p < 65536 by omega, bytesEq]
  | three a b c mid tail lead =>
    let p := 4096 * (a - 224) + 64 * (b - 128) + (c - 128)
    have bounds : 2048 ≤ p ∧ p < 65536 := by dsimp [p]; omega
    have valid : Char.isValidCharNat p := by dsimp [Char.isValidCharNat, p]; omega
    have bytesEq : unitBytes p = [a,b,c] := by
      simp [unitBytes, show ¬p < 128 by omega, show ¬p < 2048 by omega, cont]
      dsimp [p]
      omega
    refine ⟨p, valid, ?_, ?_⟩
    · simp [encodeScalar, show p ≠ 0 by omega, bounds.2, bytesEq]
    · simp [utf8Scalar, bounds.2, bytesEq]
  | pair b c e f highLead highTail lowLead lowTail =>
    let hi := surrogateUnit b c
    let lo := surrogateUnit e f
    have high : 55296 ≤ hi ∧ hi ≤ 56319 := by dsimp [hi, surrogateUnit]; omega
    have low : 56320 ≤ lo ∧ lo ≤ 57343 := by dsimp [lo, surrogateUnit]; omega
    let p := pairScalar hi lo
    have bounds : 65536 ≤ p ∧ p < 1114112 := by dsimp [p, pairScalar]; omega
    have highTag : 55296 + (p - 65536) / 1024 = hi := by dsimp [p, pairScalar]; omega
    have lowTag : 56320 + (p - 65536) % 1024 = lo := by dsimp [p, pairScalar]; omega
    have highBytes : unitBytes hi = [237,b,c] := by
      simp [unitBytes, show ¬hi < 128 by omega, show ¬hi < 2048 by omega, cont]
      dsimp [hi, surrogateUnit]
      omega
    have lowBytes : unitBytes lo = [237,e,f] := by
      simp [unitBytes, show ¬lo < 128 by omega, show ¬lo < 2048 by omega, cont]
      dsimp [lo, surrogateUnit]
      omega
    refine ⟨p, Or.inr ⟨by omega, bounds.2⟩, ?_, ?_⟩
    · simp [encodeScalar, show p ≠ 0 by omega, show ¬p < 65536 by omega,
        cesuSurrogates, highTag, lowTag, highBytes, lowBytes]
    · simp [utf8Scalar, show ¬p < 65536 by omega, p, hi, lo]

private theorem canonicalChunk_scalar (v : Variant) {input output : List Nat}
    (token : CanonicalChunk v input output) :
    ∃ c : Char, input = encodeScalar v c.toNat ∧ output = utf8Scalar c.toNat := by
  obtain ⟨p, valid, he, hu⟩ := token_codepoint v token
  let c : Char := ⟨UInt32.ofNatLT p (Char.isValidUInt32 p valid), Char.isValidChar_of_isValidCharNat p valid⟩
  have cp : c.toNat = p := by simp [c, Char.toNat]
  exact ⟨c, by simpa only [cp] using he, by simpa only [cp] using hu⟩

theorem canonicalDecode_text (v : Variant) {input output : List Nat}
    (grammar : CanonicalDecode v input output) :
    ∃ text : Text, input = encode v text ∧ output = utf8 text := by
  induction grammar with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons token _ ih =>
    obtain ⟨c, ce, cu⟩ := canonicalChunk_scalar v token
    obtain ⟨rest, re, ru⟩ := ih
    exact ⟨c :: rest, by simp [encode, ce, re], by simp [utf8, cu, ru]⟩

theorem canonicalDecode_iff_text (v : Variant) (input output : List Nat) :
    CanonicalDecode v input output ↔ ∃ text : Text, input = encode v text ∧ output = utf8 text := by
  refine ⟨canonicalDecode_text v, ?_⟩
  rintro ⟨text, rfl, rfl⟩
  exact canonical_text_grammar v text

theorem fallbackResult_iff_text (v : Variant) (input initial finalBytes : List Nat)
    (accepted : Bool) :
    fallbackResult v input initial finalBytes accepted ↔
      fallbackTextResult v input initial finalBytes accepted := by
  cases accepted
  · simp only [fallbackResult, fallbackTextResult, Bool.false_eq_true, ite_false]
    constructor
    · intro h text htext
      apply h (utf8 text)
      exact (canonicalDecode_iff_text v input (utf8 text)).mpr ⟨text, htext, rfl⟩
    · intro h output canonical
      obtain ⟨text, htext, _⟩ := canonicalDecode_text v canonical
      exact h text htext
  · simp only [fallbackResult, fallbackTextResult, ite_true]
    constructor
    · rintro ⟨output, canonical, result⟩
      obtain ⟨text, htext, rendered⟩ := canonicalDecode_text v canonical
      exact ⟨text, htext, result.trans (congrArg (initial ++ ·) rendered)⟩
    · rintro ⟨text, htext, result⟩
      exact ⟨utf8 text, (canonicalDecode_iff_text v input (utf8 text)).mpr ⟨text, htext, rfl⟩, result⟩

end Cesu8.Indexed
