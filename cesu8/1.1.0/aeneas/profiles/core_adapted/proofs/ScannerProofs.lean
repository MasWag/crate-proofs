import IndexedProofs

open Aeneas Aeneas.Std Result
open Cesu8.IndexedSpec

namespace Cesu8.Indexed

private theorem scalarCompatibility (v : Variant) (point : Nat) (bounded : point ≤ 0x10FFFF) :
    byteCompatible v (utf8Scalar point) ↔
      point < 0x10000 ∧ (v = .java → point ≠ 0) := by
  have contClass (n : Nat) : Cesu8.IndexedSpec.cont n < 0xF0 ∧
      Cesu8.IndexedSpec.cont n ≠ 0 := by
    unfold Cesu8.IndexedSpec.cont
    omega
  by_cases bmp : point < 65536
  · by_cases ascii : point < 128
    · simp [utf8Scalar, unitBytes, bmp, ascii, byteCompatible]
      omega
    · by_cases two : point < 2048
      · have lead : 192 + point / 64 < 240 ∧ 192 + point / 64 ≠ 0 := by omega
        have tail := contClass point
        simp [utf8Scalar, unitBytes, bmp, ascii, two, byteCompatible, tail.2]
        omega
      · have lead : 224 + point / 4096 < 240 ∧ 224 + point / 4096 ≠ 0 := by omega
        have mid := contClass (point / 64)
        have tail := contClass point
        simp [utf8Scalar, unitBytes, bmp, ascii, two, byteCompatible, mid.2, tail.2]
        omega
  · simp only [utf8Scalar, bmp, ite_false, utf8Four, false_and, iff_false]
    intro good
    have lead := (good _ (List.mem_cons_self)).1
    omega

theorem byteCompatible_utf8_iff (v : Variant) (text : Text) :
    byteCompatible v (utf8 text) ↔ compatible v text := by
  unfold byteCompatible utf8 compatible
  constructor
  · intro h c mem
    apply (scalarCompatibility v c.toNat ?_).mp
    · intro b hb
      exact h b (List.mem_flatMap.mpr ⟨c, mem, hb⟩)
    · have hc := c.valid
      change c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000 at hc
      omega
  · intro h b mem
    obtain ⟨c, hc, hb⟩ := List.mem_flatMap.mp mem
    have bound : c.toNat ≤ 0x10FFFF := by
      have valid := c.valid
      change c.toNat < 0xD800 ∨ 0xDFFF < c.toNat ∧ c.toNat < 0x110000 at valid
      omega
    exact (scalarCompatibility v c.toNat bound).mpr (h c hc) b hb

theorem valid_standard_text_spec (bytes : Slice Aeneas.Std.U8) (text : Text)
    (input : bytes.val.map UScalar.val = utf8 text) :
    cesu8.valid_cesu8_bytes bytes ⦃ out => out = true ↔ compatible .standard text ⦄ := by
  apply WP.spec_mono (valid_standard_spec bytes)
  intro out h
  rw [input, byteCompatible_utf8_iff] at h
  exact h

theorem valid_java_text_spec (bytes : Slice Aeneas.Std.U8) (text : Text)
    (input : bytes.val.map UScalar.val = utf8 text) :
    cesu8.valid_java_cesu8_bytes bytes ⦃ out => out = true ↔ compatible .java text ⦄ := by
  apply WP.spec_mono (valid_java_spec bytes)
  intro out h
  rw [input, byteCompatible_utf8_iff] at h
  exact h

theorem encoding_eq_utf8_of_compatible (v : Variant) (text : Text) (compat : compatible v text) :
    encode v text = utf8 text := by
  induction text with
  | nil => rfl
  | cons c cs ih =>
    have head := compat c (by simp)
    have tail : compatible v cs := fun ch hmem => compat ch (by simp [hmem])
    have noEscape : ¬ (v = .java ∧ c.toNat = 0) := fun h => head.2 h.1 h.2
    change encodeScalar v c.toNat ++ encode v cs = utf8Scalar c.toNat ++ utf8 cs
    simp [encodeScalar, utf8Scalar, head.1, noEscape, ih tail]

private theorem scalar_encoding_lengths (v : Variant) (point : Nat) :
    (utf8Scalar point).length ≤ (encodeScalar v point).length ∧
    ((encodeScalar v point).length = (utf8Scalar point).length ↔
      point < 65536 ∧ (v = .java → point ≠ 0)) := by
  by_cases escape : v = .java ∧ point = 0
  · obtain ⟨hv, hp⟩ := escape
    simp [hp, hv, encodeScalar, utf8Scalar, unitBytes]
  · by_cases bmp : point < 65536
    · simp [encodeScalar, utf8Scalar, escape, bmp]
      exact fun hv hp => escape ⟨hv, hp⟩
    · simp [encodeScalar, utf8Scalar, escape, bmp, utf8Four, cesuSurrogates, unitBytes,
        show ¬55296 + (point - 65536) / 1024 < 128 by omega,
        show ¬55296 + (point - 65536) / 1024 < 2048 by omega,
        show ¬56320 + (point - 65536) % 1024 < 128 by omega,
        show ¬56320 + (point - 65536) % 1024 < 2048 by omega]

private theorem encodingLengths (v : Variant) (text : Text) :
    (utf8 text).length ≤ (encode v text).length ∧
    ((encode v text).length = (utf8 text).length → compatible v text) := by
  induction text with
  | nil => simp [encode, utf8, compatible]
  | cons c cs ih =>
    have head := scalar_encoding_lengths v c.toNat
    change (utf8Scalar c.toNat ++ utf8 cs).length ≤ (encodeScalar v c.toNat ++ encode v cs).length ∧
      ((encodeScalar v c.toNat ++ encode v cs).length =
        (utf8Scalar c.toNat ++ utf8 cs).length → compatible v (c :: cs))
    simp only [List.length_append]
    refine ⟨by omega, fun len ch mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | inTail
    · exact head.2.mp (by omega)
    · exact ih.2 (by omega) ch inTail

theorem encoding_eq_utf8_iff_compatible (v : Variant) (text : Text) :
    encode v text = utf8 text ↔ compatible v text := by
  exact ⟨fun h => (encodingLengths v text).2 (congrArg List.length h),
    encoding_eq_utf8_of_compatible v text⟩

theorem encode_decode_text_roundtrip (variant : cesu8.Variant)
    (bytes : Slice Aeneas.Std.U8) (initial : alloc.vec.Vec Aeneas.Std.U8) (text : Text)
    (input : bytes.val.map UScalar.val = utf8 text)
    (encodeCapacity : bytes.val.length + bytes.val.length ≤ Usize.max)
    (decodeCapacity : initial.val.length + (encode (rustVariant variant) text).length ≤ Usize.max) :
    ∃ encoded out,
      cesu8.encode_bytes bytes variant = ok encoded ∧
      cesu8.decode_from_iter initial (alloc.vec.Vec.deref encoded) variant = ok (true, out) ∧
      encoded.val.map UScalar.val = encode (rustVariant variant) text ∧
      out.val.map UScalar.val = initial.val.map UScalar.val ++ bytes.val.map UScalar.val := by
  have h := encode_utf8_text_spec variant bytes text input encodeCapacity
  generalize hex : cesu8.encode_bytes bytes variant = result at h ⊢
  cases result using Result.cases with
  | ret encoded =>
    rw [WP.spec_ok] at h
    have hd : (alloc.vec.Vec.deref encoded).val.map UScalar.val = encode (rustVariant variant) text := by simpa [alloc.vec.Vec.deref, Slice.from_val] using h
    have bound := congrArg List.length hd
    simp only [List.length_map] at bound
    obtain ⟨out, decoded, contents⟩ := decode_canonical_text_spec variant
      (alloc.vec.Vec.deref encoded) initial text hd (by omega)
    exact ⟨encoded, out, rfl, decoded, h, by simpa [input] using contents⟩
  | vis effect k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

end Cesu8.Indexed
