import CesuIndexed
import IndexedSpecs

open Aeneas Aeneas.Std Result ControlFlow
open Cesu8.IndexedSpec

namespace Cesu8.Indexed

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

@[local step] theorem width_spec (b : Aeneas.Std.U8) :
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

private def noFour (bytes : Slice Aeneas.Std.U8) (start : Nat) : Prop :=
  ∀ j, start ≤ j → (hj : j < bytes.val.length) →
    bytes.val[j].val < 240 ∨ 244 < bytes.val[j].val

private def noNul (bytes : Slice Aeneas.Std.U8) (start : Nat) : Prop :=
  ∀ j, start ≤ j → (hj : j < bytes.val.length) → bytes.val[j].val ≠ 0

private theorem noFour_here (bytes : Slice Aeneas.Std.U8) (i : Nat)
    (hi : i < bytes.val.length) :
    noFour bytes i ↔ (bytes.val[i].val < 240 ∨ 244 < bytes.val[i].val) ∧ noFour bytes (i + 1) := by
  constructor
  · intro h
    exact ⟨h i (by omega) hi, fun j hj hlen => h j (by omega) hlen⟩
  · rintro ⟨head, tail⟩ j hj hlen
    by_cases hEq : j = i
    · subst j
      exact head
    · exact tail j (by omega) hlen

private theorem noNul_here (bytes : Slice Aeneas.Std.U8) (i : Nat)
    (hi : i < bytes.val.length) :
    noNul bytes i ↔ bytes.val[i].val ≠ 0 ∧ noNul bytes (i + 1) := by
  constructor
  · intro h
    exact ⟨h i (by omega) hi, fun j hj hlen => h j (by omega) hlen⟩
  · rintro ⟨head, tail⟩ j hj hlen
    by_cases hEq : j = i
    · subst j
      exact head
    · exact tail j (by omega) hlen

private theorem valid_std_loop (bytes : Slice Aeneas.Std.U8) (start : Usize)
    (expected : Prop) (h : noFour bytes start.val ↔ expected) :
    cesu8.valid_cesu8_bytes_loop bytes start ⦃ out => out = true ↔ expected ⦄ := by
  unfold cesu8.valid_cesu8_bytes_loop
  apply loop.spec_decr_nat (measure := fun i => bytes.val.length - i.val)
    (inv := fun i => noFour bytes i.val ↔ expected)
  · intro i inv
    unfold cesu8.valid_cesu8_bytes_loop.body
    by_cases hi : i.val < bytes.val.length
    · rw [ite_eq_left (by scalar_tac : i < bytes.len)]
      step
      step
      have atIndex := noFour_here bytes i.val hi
      rw [← byte_post] at atIndex
      have widthRange : ∀ j : Fin 256, 3 < width j.val ↔ 240 ≤ j.val ∧ j.val ≤ 244 := by decide
      have contRange : ∀ j : Fin 256, j.val &&& 192 = 128 → j.val < 240 := by decide
      have byteBound : byte.val < 256 := by scalar_tac
      have hw := widthRange ⟨byte.val, byteBound⟩
      change 3 < width byte.val ↔ _ at hw
      have advance (hGood : byte.val < 240 ∨ 244 < byte.val) :
          (noFour bytes index1.val ↔ expected) ∧
            bytes.val.length - index1.val < bytes.val.length - i.val := by
        rw [index1_post]
        exact ⟨(atIndex.trans (and_iff_right hGood)).symm.trans inv, by omega⟩
      step*
      rename_i hCont
      have masked : i2.val = cesu8.TAG_CONT_U8.val := by simpa using hCont
      rw [i2_post, UScalar.val_and, i1_post] at masked
      have maskVal : (~~~cesu8.CONT_MASK).val = 192 := by
        unfold cesu8.CONT_MASK
        decide
      have tagVal : cesu8.TAG_CONT_U8.val = 128 := by
        unfold cesu8.TAG_CONT_U8
        decide
      rw [maskVal, tagVal] at masked
      exact advance (.inl (contRange ⟨byte.val, byteBound⟩ masked))

    · rw [ite_eq_right (by scalar_tac : ¬i < bytes.len)]
      simp only [WP.spec_ok, true_iff]
      exact inv.mp (fun j hj hj' => by omega)
  · exact h

@[local step] private theorem valid_standard_bytes (bytes : Slice Aeneas.Std.U8) :
    cesu8.valid_cesu8_bytes bytes ⦃ out => out = true ↔ noFour bytes 0 ⦄ := by
  unfold cesu8.valid_cesu8_bytes
  exact valid_std_loop bytes 0#usize _ Iff.rfl

private theorem valid_java_loop (bytes : Slice Aeneas.Std.U8) (start : Usize)
    (expected : Prop) (h : noNul bytes start.val ∧ noFour bytes 0 ↔ expected) :
    cesu8.valid_java_cesu8_bytes_loop bytes start ⦃ out => out = true ↔ expected ⦄ := by
  unfold cesu8.valid_java_cesu8_bytes_loop
  apply loop.spec_decr_nat (measure := fun i => bytes.val.length - i.val)
    (inv := fun i => noNul bytes i.val ∧ noFour bytes 0 ↔ expected)
  · intro i inv
    unfold cesu8.valid_java_cesu8_bytes_loop.body
    by_cases hi : i.val < bytes.val.length
    · rw [ite_eq_left (by scalar_tac : i < bytes.len)]
      step
      have atIndex := noNul_here bytes i.val hi
      rw [← i1_post] at atIndex
      step*
    · rw [ite_eq_right (by scalar_tac : ¬i < bytes.len)]
      have empty : noNul bytes i.val := fun j hj hj' => by omega
      step*
  · exact h

@[local step] private theorem valid_java_bytes (bytes : Slice Aeneas.Std.U8) :
    cesu8.valid_java_cesu8_bytes bytes ⦃ out => out = true ↔ noNul bytes 0 ∧ noFour bytes 0 ⦄ := by
  unfold cesu8.valid_java_cesu8_bytes
  exact valid_java_loop bytes 0#usize _ Iff.rfl

private theorem compatible_iff (variant : Variant) (bytes : Slice Aeneas.Std.U8) :
    byteCompatible variant (bytes.val.map UScalar.val) ↔
      noFour bytes 0 ∧ (variant = .java → noNul bytes 0) := by
  unfold byteCompatible noFour noNul
  constructor
  · intro h
    constructor
    · intro i _ hi
      exact (h _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)).1
    · intro hv i _ hi
      exact (h _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)).2 hv
  · rintro ⟨four, nul⟩ item hitem
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hitem
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hb
    subst b
    exact ⟨four i (by omega) hi, fun hv => nul hv i (by omega) hi⟩

theorem valid_standard_spec (bytes : Slice Aeneas.Std.U8) :
    cesu8.valid_cesu8_bytes bytes ⦃ out =>
      out = true ↔ byteCompatible .standard (bytes.val.map UScalar.val) ⦄ := by
  have comp : byteCompatible .standard (bytes.val.map UScalar.val) ↔ noFour bytes 0 := by
    rw [compatible_iff]
    simp
  step
  exact out_post.trans comp.symm

theorem valid_java_spec (bytes : Slice Aeneas.Std.U8) :
    cesu8.valid_java_cesu8_bytes bytes ⦃ out =>
      out = true ↔ byteCompatible .java (bytes.val.map UScalar.val) ⦄ := by
  have comp : byteCompatible .java (bytes.val.map UScalar.val) ↔ noNul bytes 0 ∧ noFour bytes 0 := by
    rw [compatible_iff]
    simp [and_comm]
  step
  exact out_post.trans comp.symm

def rustVariant : cesu8.Variant → Variant
  | .Standard => .standard
  | .Java => .java

private theorem variant_test (variant : cesu8.Variant) :
    cesu8.Variant.Insts.CoreCmpPartialEqVariant.eq variant .Java =
      .ok (decide (rustVariant variant = .java)) := by
  cases variant <;>
    simp [cesu8.Variant.Insts.CoreCmpPartialEqVariant.eq, rustVariant,
      cesu8.Variant.read_discriminant]

private theorem decoder_ascii_loop (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (ascii : asciiInput (bytes.val.map UScalar.val)) (decoded : alloc.vec.Vec Aeneas.Std.U8)
    (i : Usize) (expected : List Aeneas.Std.U8) (accepted : Prop)
    (expectedBound : expected.length ≤ Usize.max)
    (bounded : i.val ≤ bytes.val.length)
    (contents : decoded.val ++ bytes.val.drop i.val = expected)
    (verdict : (rustVariant variant = .java →
      0 ∉ (bytes.val.drop i.val).map UScalar.val) ↔ accepted) :
    cesu8.decode_from_iter_loop decoded bytes variant i ⦃ out =>
      (out.1 = true ↔ accepted) ∧ (out.1 = true → out.2.val = expected) ⦄ := by
  unfold cesu8.decode_from_iter_loop
  apply loop.spec_decr_nat (measure := fun state => bytes.val.length - state.2.val)
    (inv := fun (out, idx) => idx.val ≤ bytes.val.length ∧
      out.val ++ bytes.val.drop idx.val = expected ∧
      ((rustVariant variant = .java →
        0 ∉ (bytes.val.drop idx.val).map UScalar.val) ↔ accepted))
  · rintro ⟨out, idx⟩ ⟨hidx, acc, vInv⟩
    dsimp only at *
    unfold cesu8.decode_from_iter_loop.body
    by_cases hi : idx.val < bytes.val.length
    · have unequal : idx ≠ bytes.len := by scalar_tac
      simp only [ite_eq_right unequal]
      step
      step
      have hiByte : byte.val < 128 := by
        rw [byte_post]
        exact ascii _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
      have sh := List.drop_eq_getElem_cons hi
      rw [← byte_post] at sh
      rw [sh] at acc vInv
      have accBound : out.val.length < Usize.max := by
        have lengths := congrArg List.length acc
        simp only [List.length_append, List.length_cons] at lengths
        omega
      rw [variant_test]
      have asciiLt : byte < 128#u8 := by scalar_tac
      simp only [ite_eq_left asciiLt]
      by_cases hv : rustVariant variant = .java
      · simp only [hv, decide_true, bind_ok, ite_true]
        by_cases hz : byte = 0#u8
        · rw [ite_eq_left hz]
          have z : byte.val = 0 := by scalar_tac
          simp [hv, z] at vInv
          simpa using vInv
        · rw [ite_eq_right hz]
          have nz : byte.val ≠ 0 := by scalar_tac
          have tn : (rustVariant variant = .java →
              0 ∉ (bytes.val.drop (idx.val + 1)).map UScalar.val) ↔ accepted := by
            simpa [hv, nz, Ne.symm nz] using vInv
          step
          refine ⟨by omega, ?_, ?_, by omega⟩
          · simpa [index1_post, decoded1_post, List.append_assoc] using acc
          · simpa [index1_post, hv] using tn
      · simp only [hv, decide_false, bind_ok, Bool.false_eq_true, ite_false]
        have tn : (rustVariant variant = .java →
            0 ∉ (bytes.val.drop (idx.val + 1)).map UScalar.val) ↔ accepted := by
          simpa [hv] using vInv
        step
        refine ⟨by omega, ?_, ?_, by omega⟩
        · simpa [index1_post, decoded1_post, List.append_assoc] using acc
        · simpa [index1_post, hv] using tn
    · have equal : idx = bytes.len := by scalar_tac
      rw [ite_eq_left equal]
      have suffix : bytes.val.drop idx.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [suffix] at acc vInv
      simpa using And.intro (vInv.mp (by simp)) acc
  · exact ⟨bounded, contents, verdict⟩

theorem decode_ascii_spec (bytes : Slice Aeneas.Std.U8) (variant : cesu8.Variant)
    (decoded : alloc.vec.Vec Aeneas.Std.U8)
    (ascii : asciiInput (bytes.val.map UScalar.val))
    (lengthBound : decoded.val.length + bytes.val.length ≤ Usize.max) :
    cesu8.decode_from_iter decoded bytes variant ⦃ out =>
      fallbackAsciiResult (rustVariant variant) (bytes.val.map UScalar.val)
        (decoded.val.map UScalar.val) (out.2.val.map UScalar.val) out.1 ⦄ := by
  unfold cesu8.decode_from_iter
  have h := decoder_ascii_loop variant bytes ascii decoded 0#usize
      (decoded.val ++ bytes.val) (rustVariant variant = .java →
        0 ∉ bytes.val.map UScalar.val) (by simpa) (by simp) (by simp) (by simp)
  apply WP.spec_mono h
  rintro ⟨status, output⟩ ⟨hstatus, hout⟩
  refine ⟨hstatus, fun accepted => ?_⟩
  rw [hout accepted, List.map_append]

private theorem encoder_ascii_loop (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (ascii : asciiInput (bytes.val.map UScalar.val)) (encoded : alloc.vec.Vec Aeneas.Std.U8)
    (i : Usize) (expected : List Nat) (expectedBound : expected.length ≤ Usize.max)
    (contents : encoded.val.map UScalar.val ++
      encodeAscii (rustVariant variant) ((bytes.val.drop i.val).map UScalar.val) = expected) :
    cesu8.encode_bytes_loop0 bytes variant encoded i ⦃ out =>
      out.val.map UScalar.val = expected ⦄ := by
  unfold cesu8.encode_bytes_loop0
  apply loop.spec_decr_nat (measure := fun state => bytes.val.length - state.2.val)
    (inv := fun (out, idx) => out.val.map UScalar.val ++
      encodeAscii (rustVariant variant) ((bytes.val.drop idx.val).map UScalar.val) = expected)
  · rintro ⟨out, idx⟩ acc
    dsimp only at *
    unfold cesu8.encode_bytes_loop0.body
    by_cases hi : idx.val < bytes.val.length
    · rw [ite_eq_left (by scalar_tac : idx < bytes.len)]
      step
      have hiByte : b.val < 128 := by
        rw [b_post]
        exact ascii _ (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
      have sh := List.drop_eq_getElem_cons hi
      rw [← b_post] at sh
      rw [sh] at acc
      rw [variant_test]
      have asciiLt : b < 128#u8 := by scalar_tac
      simp only [ite_eq_left asciiLt]
      by_cases hv : rustVariant variant = .java
      · simp only [hv, decide_true, bind_ok, ite_true]
        by_cases hz : b = 0#u8
        · rw [ite_eq_left hz]
          have z : b.val = 0 := by scalar_tac
          simp [hv, z, encodeAscii] at acc
          have lengths := congrArg List.length acc
          simp only [List.length_append, List.length_map, List.length_cons] at lengths
          step*
          · rw [encoded1_post, List.length_append]
            simp only [List.length_singleton]
            omega
          · refine ⟨?_, by omega⟩
            simpa [i2_post, encoded2_post, encoded1_post, List.map_append,
              List.append_assoc, encodeAscii] using acc
        · rw [ite_eq_right hz]
          have nz : b.val ≠ 0 := by scalar_tac
          simp [hv, nz, encodeAscii] at acc
          have lengths := congrArg List.length acc
          simp only [List.length_append, List.length_map, List.length_cons] at lengths
          step*
          refine ⟨?_, by omega⟩
          simpa [i2_post, encoded2_post, List.map_append, List.append_assoc, encodeAscii] using acc
      · simp only [hv, decide_false, bind_ok, Bool.false_eq_true, ite_false]
        simp [hv, encodeAscii] at acc
        have lengths := congrArg List.length acc
        simp only [List.length_append, List.length_map, List.length_cons] at lengths
        step*
        refine ⟨?_, by omega⟩
        simpa [i2_post, encoded2_post, List.map_append, List.append_assoc, encodeAscii, hv] using acc
    · rw [ite_eq_right (by scalar_tac : ¬idx < bytes.len)]
      have suffix : bytes.val.drop idx.val = [] := List.drop_eq_nil_of_le (by omega)
      simpa [suffix, encodeAscii] using acc
  · exact contents

private theorem ascii_encoded_length (v : Variant) (bytes : List Nat) :
    (encodeAscii v bytes).length ≤ bytes.length + bytes.length := by
  induction bytes with
  | nil => simp [encodeAscii]
  | cons b bs ih =>
    by_cases h : v = .java ∧ b = 0
    <;> simp [encodeAscii, h] at ih ⊢
    <;> omega

theorem encode_ascii_spec (bytes : Slice Aeneas.Std.U8) (variant : cesu8.Variant)
    (ascii : asciiInput (bytes.val.map UScalar.val))
    (lengthBound : bytes.val.length + bytes.val.length ≤ Usize.max) :
    cesu8.encode_bytes bytes variant ⦃ out =>
      out.val.map UScalar.val = encodeAscii (rustVariant variant) (bytes.val.map UScalar.val) ⦄ := by
  unfold cesu8.encode_bytes
  step
  step
  · cases System.Platform.numBits_eq <;> scalar_tac
  · apply encoder_ascii_loop variant bytes ascii
    · exact (ascii_encoded_length (rustVariant variant) (bytes.val.map UScalar.val)).trans
        (by simpa using lengthBound)
    · simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

private theorem copy_window_loop (bytes : Slice Aeneas.Std.U8)
    (out : alloc.vec.Vec Aeneas.Std.U8) (i w j : Usize)
    (endBound : i.val + w.val ≤ bytes.val.length)
    (expected : List Aeneas.Std.U8) (capacity : expected.length ≤ Usize.max)
    (contents : out.val ++ (bytes.val.drop j.val).take (i.val + w.val - j.val) = expected) :
    cesu8.encode_bytes_loop0_loop0 bytes out i w j ⦃ result =>
      result.val = expected ⦄ := by
  unfold cesu8.encode_bytes_loop0_loop0
  apply loop.spec_decr_nat (measure := fun state => i.val + w.val - state.2.val)
    (inv := fun (curr, idx) =>
      curr.val ++ (bytes.val.drop idx.val).take (i.val + w.val - idx.val) = expected)
  · rintro ⟨curr, idx⟩ acc
    dsimp only at *
    unfold cesu8.encode_bytes_loop0_loop0.body
    step
    by_cases hidx : idx.val < i.val + w.val
    · rw [ite_eq_left (by scalar_tac : idx < i1)]
      have hi : idx.val < bytes.val.length := by omega
      step
      rw [List.drop_eq_getElem_cons hi, ← i2_post,
        show i.val + w.val - idx.val = (i.val + w.val - (idx.val + 1)) + 1 by omega,
        List.take_succ_cons] at acc
      have lengthFact := congrArg List.length acc
      simp only [List.length_append, List.length_cons] at lengthFact
      have pushBound : curr.val.length < Usize.max := by omega
      step
      step
      refine ⟨?_, by omega⟩
      simpa [encoded1_post, j1_post, List.append_assoc] using acc
    · rw [ite_eq_right (by scalar_tac : ¬idx < i1)]
      have finish : i.val + w.val - idx.val = 0 := by omega
      simpa [finish] using acc
  · exact contents

@[local step] private theorem copy_short_standard {bytes : Slice Aeneas.Std.U8}
    {out : alloc.vec.Vec Aeneas.Std.U8} {i w : Usize}
    (endBound : i.val + w.val ≤ bytes.val.length)
    (capacity : out.val.length + w.val ≤ Usize.max) :
    cesu8.encode_bytes_loop0_loop1 bytes out i w i ⦃ result =>
      result.val = out.val ++ (bytes.val.drop i.val).take w.val ⦄ := by
  change cesu8.encode_bytes_loop0_loop0 bytes out i w i ⦃ result => _ ⦄
  apply copy_window_loop bytes out i w i endBound
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · simp

@[local step] private theorem copy_short_java {bytes : Slice Aeneas.Std.U8}
    {out : alloc.vec.Vec Aeneas.Std.U8} {i w : Usize}
    (endBound : i.val + w.val ≤ bytes.val.length)
    (capacity : out.val.length + w.val ≤ Usize.max) :
    cesu8.encode_bytes_loop0_loop0 bytes out i w i ⦃ result =>
      result.val = out.val ++ (bytes.val.drop i.val).take w.val ⦄ :=
  copy_short_standard endBound capacity

theorem encode_short_step_spec (bytes : Slice Aeneas.Std.U8) (variant : cesu8.Variant)
    (encoded : alloc.vec.Vec Aeneas.Std.U8) (i : Usize)
    (hi : i.val < bytes.val.length)
    (leadMin : 194 ≤ bytes.val[i.val].val) (leadMax : bytes.val[i.val].val ≤ 239)
    (endBound : i.val + width bytes.val[i.val].val ≤ bytes.val.length)
    (capacity : encoded.val.length + width bytes.val[i.val].val ≤ Usize.max) :
    cesu8.encode_bytes_loop0.body bytes variant encoded i ⦃ out =>
      match out with
      | .cont (vec, next) =>
          let w := width bytes.val[i.val].val
          next.val = i.val + w ∧ vec.val = encoded.val ++ (bytes.val.drop i.val).take w
      | .done _ => False ⦄ := by
  unfold cesu8.encode_bytes_loop0.body
  rw [ite_eq_left (by scalar_tac : i < bytes.len)]
  step
  rw [← b_post] at leadMin leadMax endBound capacity ⊢
  have hw : 2 ≤ width b.val ∧ width b.val ≤ 3 := by
    unfold width
    split <;> try omega
    split <;> try omega
    split <;> omega
  have notAscii : ¬ b < 128#u8 := by scalar_tac
  have notZero : b ≠ 0#u8 := by scalar_tac
  rw [variant_test]
  by_cases hv : rustVariant variant = .java
  · simp only [hv, decide_true, bind_ok, ite_true, ite_eq_right notZero, ite_eq_right notAscii]
    step*
  · simp only [hv, decide_false, bind_ok, Bool.false_eq_true, ite_false, ite_eq_right notAscii]
    step*

private theorem twoByteMask (b : Aeneas.Std.U8) (lo : 128 ≤ b.val) (hi : b.val ≤ 191) :
    b &&& ~~~cesu8.CONT_MASK = cesu8.TAG_CONT_U8 := by
  have test : ∀ n : Fin 256, 128 ≤ n.val → n.val ≤ 191 →
      U8.ofNatCore n.val n.isLt &&& ~~~cesu8.CONT_MASK = cesu8.TAG_CONT_U8 := by
    simp (config := {failIfUnchanged := false}) only [cesu8.CONT_MASK, cesu8.TAG_CONT_U8]
    decide +revert
  have h := test ⟨b.val, by scalar_tac⟩ lo hi
  have eq : U8.ofNatCore b.val (by scalar_tac) = b := by
    scalar_tac
  rwa [eq] at h

theorem decode_two_byte_step (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (decoded : alloc.vec.Vec Aeneas.Std.U8) (index : Usize) (first second : Aeneas.Std.U8)
    (inputBound : index.val + 2 ≤ bytes.val.length)
    (outputBound : decoded.val.length + 2 ≤ Usize.max)
    (hfirst : bytes.val[index.val]'(by omega) = first)
    (hsecond : bytes.val[index.val + 1]'(by omega) = second)
    (firstLo : 194 ≤ first.val) (firstHi : first.val ≤ 223)
    (secondLo : 128 ≤ second.val) (secondHi : second.val ≤ 191) :
    ∃ out next,
      cesu8.decode_from_iter_loop.body bytes variant decoded index = ok (cont (out, next)) ∧
      out.val = decoded.val ++ [first, second] ∧ next.val = index.val + 2 := by
  suffices h : cesu8.decode_from_iter_loop.body bytes variant decoded index ⦃ r =>
      ∃ out next, r = cont (out, next) ∧ out.val = decoded.val ++ [first, second] ∧
        next.val = index.val + 2 ⦄ by
    generalize cesu8.decode_from_iter_loop.body bytes variant decoded index = result at h ⊢
    cases result using Result.cases with
    | ret r =>
      rw [Aeneas.Std.WP.spec_ok] at h
      obtain ⟨out, next, rfl, ho, hn⟩ := h
      exact ⟨out, next, rfl, ho, hn⟩
    | vis effect k => simp only [Aeneas.Std.WP.spec_vis] at h
    | div => simp only [Aeneas.Std.WP.spec_div] at h
  unfold cesu8.decode_from_iter_loop.body
  have hne : index ≠ bytes.len := by scalar_tac
  simp only [ite_eq_right hne]
  step
  step
  have beq : byte = first := byte_post.trans hfirst
  rw [beq]
  rw [variant_test]
  have nonzero : first ≠ 0#u8 := by scalar_tac
  have nonascii : ¬ first < 128#u8 := by scalar_tac
  have nonjavaNul : first ≠ 192#u8 := by scalar_tac
  have nextne : index1 ≠ bytes.len := by scalar_tac
  by_cases hv : rustVariant variant = .java
  all_goals
    simp only [hv, decide_true, decide_false, bind_ok, ite_true, Bool.false_eq_true,
      ite_false, ite_eq_right nonzero, ite_eq_right nonascii, ite_eq_right nonjavaNul]
    step
    simp only [ite_eq_right nextne]
    step
    step
    have sEq : byte1 = second := by
      rw [byte1_post]
      simp only [index1_post]
      exact hsecond
    rw [sEq]
    simp only [lift, bind_ok, twoByteMask second secondLo secondHi, ite_true]
    have widthTwo : w.val = 2 := by
      rw [w_post]
      simp [width, show ¬ first.val < 128 by omega, firstLo, firstHi]
    simp only [widthTwo]
    step
    step
    · simp only [decoded1_post, List.length_append, List.length_singleton]
      omega
    · exact ⟨_, _, rfl, by simp [decoded1_post, decoded2_post, List.append_assoc],
        by omega⟩

theorem decode_java_nul_step (bytes : Slice Aeneas.Std.U8)
    (decoded : alloc.vec.Vec Aeneas.Std.U8) (index : Usize)
    (inputBound : index.val + 2 ≤ bytes.val.length)
    (outputBound : decoded.val.length + 1 ≤ Usize.max)
    (hfirst : bytes.val[index.val]'(by omega) = 192#u8)
    (hsecond : bytes.val[index.val + 1]'(by omega) = 128#u8) :
    ∃ out next,
      cesu8.decode_from_iter_loop.body bytes .Java decoded index = ok (cont (out, next)) ∧
      out.val = decoded.val ++ [0#u8] ∧ next.val = index.val + 2 := by
  suffices h : cesu8.decode_from_iter_loop.body bytes .Java decoded index ⦃ r =>
      ∃ out next, r = cont (out, next) ∧ out.val = decoded.val ++ [0#u8] ∧
        next.val = index.val + 2 ⦄ by
    generalize cesu8.decode_from_iter_loop.body bytes .Java decoded index = result at h ⊢
    cases result using Result.cases with
    | ret r =>
      rw [Aeneas.Std.WP.spec_ok] at h
      obtain ⟨out, next, rfl, ho, hn⟩ := h
      exact ⟨out, next, rfl, ho, hn⟩
    | vis effect k => simp only [Aeneas.Std.WP.spec_vis] at h
    | div => simp only [Aeneas.Std.WP.spec_div] at h
  unfold cesu8.decode_from_iter_loop.body
  have hne : index ≠ bytes.len := by scalar_tac
  simp only [ite_eq_right hne]
  step
  step
  rw [byte_post, hfirst, variant_test]
  have nonzero : (192#u8 : Aeneas.Std.U8) ≠ 0#u8 := by decide
  have nonascii : ¬ (192#u8 : Aeneas.Std.U8) < 128#u8 := by decide
  have nextne : index1 ≠ bytes.len := by scalar_tac
  simp only [rustVariant, decide_true, bind_ok, ite_true, ite_eq_right nonzero,
    ite_eq_right nonascii, ite_eq_right nextne]
  step
  step
  have sEq : byte1 = 128#u8 := by
    rw [byte1_post]
    simp only [index1_post]
    exact hsecond
  rw [sEq]
  change (do let out ← decoded.push 0#u8; ok (cont (out, index2))) ⦃ r => _ ⦄
  step
  exact ⟨_, _, rfl, out_post, by omega⟩

theorem decode_bmp_three_byte_step (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (decoded : alloc.vec.Vec Aeneas.Std.U8) (index : Usize) (first second third : Aeneas.Std.U8)
    (inputBound : index.val + 3 ≤ bytes.val.length)
    (outputBound : decoded.val.length + 3 ≤ Usize.max)
    (hfirst : bytes.val[index.val]'(by omega) = first)
    (hsecond : bytes.val[index.val + 1]'(by omega) = second)
    (hthird : bytes.val[index.val + 2]'(by omega) = third)
    (secondLo : 128 ≤ second.val) (secondHi : second.val ≤ 191)
    (thirdLo : 128 ≤ third.val) (thirdHi : third.val ≤ 191)
    (canonicalLead : (first.val = 224 ∧ 160 ≤ second.val) ∨
      (225 ≤ first.val ∧ first.val ≤ 236) ∨
      (first.val = 237 ∧ second.val ≤ 159) ∨
      (238 ≤ first.val ∧ first.val ≤ 239)) :
    ∃ out next,
      cesu8.decode_from_iter_loop.body bytes variant decoded index = ok (cont (out, next)) ∧
      out.val = decoded.val ++ [first, second, third] ∧ next.val = index.val + 3 := by
  suffices h : cesu8.decode_from_iter_loop.body bytes variant decoded index ⦃ r =>
      ∃ out next, r = cont (out, next) ∧ out.val = decoded.val ++ [first, second, third] ∧
        next.val = index.val + 3 ⦄ by
    generalize cesu8.decode_from_iter_loop.body bytes variant decoded index = result at h ⊢
    cases result using Result.cases with
    | ret r =>
      rw [Aeneas.Std.WP.spec_ok] at h
      obtain ⟨out, next, rfl, ho, hn⟩ := h
      exact ⟨out, next, rfl, ho, hn⟩
    | vis effect k => simp only [Aeneas.Std.WP.spec_vis] at h
    | div => simp only [Aeneas.Std.WP.spec_div] at h
  have firstLo : 224 ≤ first.val := by omega
  have firstHi : first.val ≤ 239 := by omega
  unfold cesu8.decode_from_iter_loop.body
  have hne : index ≠ bytes.len := by scalar_tac
  simp only [ite_eq_right hne]
  step
  step
  have beq : byte = first := byte_post.trans hfirst
  rw [beq]
  rw [variant_test]
  have nonzero : first ≠ 0#u8 := by scalar_tac
  have nonascii : ¬ first < 128#u8 := by scalar_tac
  have nonjavaNul : first ≠ 192#u8 := by scalar_tac
  have nextne : index1 ≠ bytes.len := by scalar_tac
  by_cases hv : rustVariant variant = .java
  all_goals
    simp only [hv, decide_true, decide_false, bind_ok, ite_true, Bool.false_eq_true,
      ite_false, ite_eq_right nonzero, ite_eq_right nonascii, ite_eq_right nonjavaNul]
    step
    simp only [ite_eq_right nextne]
    step
    step
    have sEq : byte1 = second := by
      rw [byte1_post]
      simp only [index1_post]
      exact hsecond
    rw [sEq]
    simp only [lift, bind_ok, twoByteMask second secondLo secondHi, ite_true]
    have widthThree : w.val = 3 := by
      rw [w_post]
      simp [width, show ¬ first.val < 128 by omega,
        show ¬ (194 ≤ first.val ∧ first.val ≤ 223) by omega, firstLo, firstHi]
    have nextne2 : index2 ≠ bytes.len := by scalar_tac
    simp only [widthThree, ite_eq_right nextne2]
    step
    step
    have tEq : byte2 = third := by
      rw [byte2_post]
      simp only [index2_post, index1_post]
      exact hthird
    rw [tEq]
    simp only [twoByteMask third thirdLo thirdHi, ite_true]
    have secondContMin : 128#u8 ≤ second := by scalar_tac
    have secondContMax : second ≤ 191#u8 := by scalar_tac
    split <;> first
    | have secondMin : 160#u8 ≤ second := by
        change (224 = 224 ∧ 160 ≤ second.val) ∨
          (225 ≤ 224 ∧ 224 ≤ 236) ∨ (224 = 237 ∧ second.val ≤ 159) ∨
          (238 ≤ 224 ∧ 224 ≤ 239) at canonicalLead
        rw [UScalar.le_equiv]
        change 160 ≤ second.val
        omega
      simp only [ite_eq_left secondMin, ite_eq_left secondContMax]
    | have secondMax : second ≤ 159#u8 := by
        change (237 = 224 ∧ 160 ≤ second.val) ∨
          (225 ≤ 237 ∧ 237 ≤ 236) ∨ (237 = 237 ∧ second.val ≤ 159) ∨
          (238 ≤ 237 ∧ 237 ≤ 239) at canonicalLead
        rw [UScalar.le_equiv]
        change second.val ≤ 159
        omega
      simp only [ite_eq_left secondContMin, ite_eq_left secondMax]
    | rename_i not224 not237
      have notSpecial : first.val ≠ 224 ∧ first.val ≠ 237 := by
        constructor <;> intro hval
        · exact not224 (UScalar.val_eq_imp _ _ hval)
        · exact not237 (UScalar.val_eq_imp _ _ hval)
      by_cases low : first ≤ 236#u8 <;> first
      | have lowPositive : first ≤ 236#u8 := low
        have lo : 225#u8 ≤ first := by scalar_tac
        simp only [ite_eq_left lo, ite_eq_left lowPositive, ite_eq_left secondContMin,
          ite_eq_left secondContMax]
      | have lo : 238#u8 ≤ first := by scalar_tac
        have hi : first ≤ 239#u8 := by scalar_tac
        simp only [ite_eq_right low, ite_eq_left lo, ite_eq_left hi,
          ite_eq_left secondContMin, ite_eq_left secondContMax]
    all_goals
      step as ⟨out1, out1Len⟩
      have bound2 : out1.val.length + 1 ≤ Usize.max := by
        simp only [out1Len, List.length_append, List.length_singleton]
        omega
      step as ⟨out2, out2Len⟩
      have bound3 : out2.val.length + 1 ≤ Usize.max := by
        simp only [out2Len, out1Len, List.length_append, List.length_singleton]
        omega
      step as ⟨out3, out3Len⟩
      exact ⟨_, _, rfl, by simp [out1Len, out2Len, out3Len, List.append_assoc], by omega⟩

private theorem mask6 (x : Nat) : x &&& 63 = x % 64 :=
  Nat.and_two_pow_sub_one_eq_mod x 6

private theorem join12 (a : Nat) (h : a < 4096) : 53248 ||| a = 53248 + a :=
  (Nat.two_pow_add_eq_or_of_lt (i := 12) h 13).symm

private theorem join6 (a b : Nat) (h : b < 64) : (64 * a) ||| b = 64 * a + b :=
  (Nat.two_pow_add_eq_or_of_lt (i := 6) h a).symm

private theorem tag7 (a : Nat) (h : a < 128) : 128 ||| a = 128 + a := by
  rw [Nat.or_comm, Nat.or_two_pow_eq_add_of_lt (n := 7) h, Nat.add_comm]

@[local step]
private theorem dec_surrogate_spec (second third : Aeneas.Std.U8) :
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

theorem dec_surrogates_spec (second third fifth sixth : Aeneas.Std.U8)
    (sLo : 160 ≤ second.val) (sHi : second.val ≤ 175)
    (_tLo : 128 ≤ third.val) (_tHi : third.val ≤ 191)
    (fLo : 176 ≤ fifth.val) (fHi : fifth.val ≤ 191)
    (xLo : 128 ≤ sixth.val) (xHi : sixth.val ≤ 191) :
    cesu8.dec_surrogates second third fifth sixth ⦃ out =>
      out.val.map UScalar.val = utf8Four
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
  simp [utf8Four, Cesu8.IndexedSpec.cont]

theorem decode_surrogate_pair_step (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (decoded : alloc.vec.Vec Aeneas.Std.U8) (index : Usize)
    (second third fifth sixth : Aeneas.Std.U8)
    (inputBound : index.val + 6 ≤ bytes.val.length)
    (outputBound : decoded.val.length + 4 ≤ Usize.max)
    (hfirst : bytes.val[index.val]'(by omega) = 237#u8)
    (hsecond : bytes.val[index.val + 1]'(by omega) = second)
    (hthird : bytes.val[index.val + 2]'(by omega) = third)
    (hfourth : bytes.val[index.val + 3]'(by omega) = 237#u8)
    (hfifth : bytes.val[index.val + 4]'(by omega) = fifth)
    (hsixth : bytes.val[index.val + 5]'(by omega) = sixth)
    (secondLo : 160 ≤ second.val) (secondHi : second.val ≤ 175)
    (thirdLo : 128 ≤ third.val) (thirdHi : third.val ≤ 191)
    (fifthLo : 176 ≤ fifth.val) (fifthHi : fifth.val ≤ 191)
    (sixthLo : 128 ≤ sixth.val) (sixthHi : sixth.val ≤ 191) :
    ∃ out next,
      cesu8.decode_from_iter_loop.body bytes variant decoded index = ok (cont (out, next)) ∧
      out.val.map UScalar.val = decoded.val.map UScalar.val ++ Cesu8.IndexedSpec.utf8Four
        (Cesu8.IndexedSpec.pairScalar (Cesu8.IndexedSpec.surrogateUnit second.val third.val)
          (Cesu8.IndexedSpec.surrogateUnit fifth.val sixth.val)) ∧ next.val = index.val + 6 := by
  suffices h : cesu8.decode_from_iter_loop.body bytes variant decoded index ⦃ r =>
      ∃ out next, r = cont (out, next) ∧
        out.val.map UScalar.val = decoded.val.map UScalar.val ++ Cesu8.IndexedSpec.utf8Four
          (Cesu8.IndexedSpec.pairScalar (Cesu8.IndexedSpec.surrogateUnit second.val third.val)
            (Cesu8.IndexedSpec.surrogateUnit fifth.val sixth.val)) ∧ next.val = index.val + 6 ⦄ by
    generalize cesu8.decode_from_iter_loop.body bytes variant decoded index = result at h ⊢
    cases result using Result.cases with
    | ret r =>
      rw [Aeneas.Std.WP.spec_ok] at h
      obtain ⟨out, next, rfl, ho, hn⟩ := h
      exact ⟨out, next, rfl, ho, hn⟩
    | vis effect k => simp only [Aeneas.Std.WP.spec_vis] at h
    | div => simp only [Aeneas.Std.WP.spec_div] at h
  unfold cesu8.decode_from_iter_loop.body
  have hne : index ≠ bytes.len := by scalar_tac
  simp only [ite_eq_right hne]
  step
  step
  rw [byte_post, hfirst]
  rw [variant_test]
  have nonzero : (237#u8 : Aeneas.Std.U8) ≠ 0#u8 := by scalar_tac
  have nonascii : ¬ (237#u8 : Aeneas.Std.U8) < 128#u8 := by scalar_tac
  have nonjavaNul : (237#u8 : Aeneas.Std.U8) ≠ 192#u8 := by scalar_tac
  have nextne : index1 ≠ bytes.len := by scalar_tac
  by_cases hv : rustVariant variant = .java
  all_goals
    simp only [hv, decide_true, decide_false, bind_ok, ite_true, Bool.false_eq_true,
      ite_false, ite_eq_right nonzero, ite_eq_right nonascii, ite_eq_right nonjavaNul]
    step
    simp only [ite_eq_right nextne]
    step
    step
    have sEq : byte1 = second := by
      rw [byte1_post]
      simp only [index1_post]
      exact hsecond
    rw [sEq]
    simp only [lift, bind_ok, twoByteMask second (by omega) (by omega), ite_true]
    have widthThree : w.val = 3 := by
      rw [w_post]
      decide
    have nextne2 : index2 ≠ bytes.len := by scalar_tac
    simp only [widthThree, ite_eq_right nextne2]
    step
    step
    have tEq : byte2 = third := by
      rw [byte2_post]
      simp only [index2_post, index1_post]
      exact hthird
    rw [tEq]
    simp only [twoByteMask third thirdLo thirdHi, ite_true]
    have secondNotBmp : ¬second ≤ 159#u8 := by scalar_tac
    have secondSurrogateMin : 160#u8 ≤ second := by scalar_tac
    have secondSurrogateMax : second ≤ 175#u8 := by scalar_tac
    have nextne3 : index3 ≠ bytes.len := by scalar_tac
    change (if 128#u8 ≤ second then _ else _) ⦃ r => _ ⦄
    have secondContMin : 128#u8 ≤ second := by scalar_tac
    simp only [ite_eq_left secondContMin, ite_eq_right secondNotBmp,
      ite_eq_left secondSurrogateMin, ite_eq_left secondSurrogateMax, ite_eq_right nextne3]
    step
    step
    have fEq : byte3 = 237#u8 := by
      rw [byte3_post]
      simp only [index3_post, index2_post, index1_post]
      convert hfourth using 2
    rw [fEq]
    have nextne4 : index4 ≠ bytes.len := by scalar_tac
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, ite_eq_right nextne4]
    step
    step
    have fifthEq : byte4 = fifth := by
      rw [byte4_post]
      simp only [index4_post, index3_post, index2_post, index1_post]
      convert hfifth using 2
    rw [fifthEq]
    have fifthNotLow : ¬fifth < 176#u8 := by scalar_tac
    have fifthNotHigh : ¬191#u8 < fifth := by scalar_tac
    have nextne5 : index5 ≠ bytes.len := by scalar_tac
    simp only [twoByteMask fifth (by omega) fifthHi, ite_true, ite_eq_right fifthNotLow,
      ite_eq_right fifthNotHigh, ite_eq_right nextne5]
    step
    step
    have sixthEq : byte5 = sixth := by
      rw [byte5_post]
      simp only [index5_post, index4_post, index3_post, index2_post, index1_post]
      convert hsixth using 2
    rw [sixthEq]
    simp only [twoByteMask sixth sixthLo sixthHi, ite_true]
    step with dec_surrogates_spec second third fifth sixth secondLo secondHi
      thirdLo thirdHi fifthLo fifthHi sixthLo sixthHi as ⟨surrogateBytes, surrogateBytesSpec⟩
    step as ⟨out0, out0Eq⟩
    step as ⟨acc1, acc1Eq⟩
    step as ⟨out1, out1Eq⟩
    have bound2 : acc1.val.length + 1 ≤ Usize.max := by
      simp only [acc1Eq, List.length_append, List.length_singleton]
      omega
    step as ⟨acc2, acc2Eq⟩
    step as ⟨out2, out2Eq⟩
    have bound3 : acc2.val.length + 1 ≤ Usize.max := by
      simp only [acc2Eq, acc1Eq, List.length_append, List.length_singleton]
      omega
    step as ⟨acc3, acc3Eq⟩
    step as ⟨out3, out3Eq⟩
    have bound4 : acc3.val.length + 1 ≤ Usize.max := by
      simp only [acc3Eq, acc2Eq, acc1Eq, List.length_append, List.length_singleton]
      omega
    step as ⟨acc4, acc4Eq⟩
    have allBytes : [out0, out1, out2, out3] = surrogateBytes.val := by
      apply List.ext_getElem
      · simp
      · intro n hn _
        simp only [List.length_cons, List.length_nil] at hn
        have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> assumption
    refine ⟨_, _, rfl, ?_, by omega⟩
    have appended : acc4.val = decoded.val ++ [out0, out1, out2, out3] := by
      simp [acc4Eq, acc3Eq, acc2Eq, acc1Eq, List.append_assoc]
    rw [appended, allBytes, List.map_append, surrogateBytesSpec]

private theorem tag5 (a : Nat) (h : a < 32) : 224 ||| a = 224 + a :=
  (Nat.two_pow_add_eq_or_of_lt (i := 5) h 7).symm

@[local step] private theorem enc_surrogate_spec (u : Aeneas.Std.U16)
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
  simp [unitBytes, Cesu8.IndexedSpec.cont, show ¬u.val < 128 by omega, show ¬u.val < 2048 by omega]

private theorem prefix_payload {low : Nat} (n high : Nat) (h : low < 2^n) :
    (2^n * high + low) &&& (2^n - 1) = low := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

private theorem u32_shift_value (x k : Nat) (h : x * 2^k < 4294967296) :
    (x <<< k) % U32.size = x * 2^k := by
  rw [Nat.shiftLeft_eq, show U32.size = 4294967296 by simp [U32.size, U32.numBits],
    Nat.mod_eq_of_lt h]

private theorem four_digit_sum (scalar : Nat) :
    262144 * (scalar / 262144) + 4096 * ((scalar / 4096) % 64) +
      64 * ((scalar / 64) % 64) + scalar % 64 = scalar := by
  omega

theorem encode_supplementary_step_spec (bytes : Slice Aeneas.Std.U8)
    (variant : cesu8.Variant) (encoded : alloc.vec.Vec Aeneas.Std.U8) (i : Usize)
    (point : Nat) (scalarLo : 65536 ≤ point) (scalarHi : point ≤ 1114111)
    (endBound : i.val + 4 ≤ bytes.val.length)
    (capacity : encoded.val.length + 6 ≤ Usize.max)
    (inputWindow : ((bytes.val.drop i.val).take 4).map UScalar.val = utf8Four point) :
    cesu8.encode_bytes_loop0.body bytes variant encoded i ⦃ result =>
      match result with
      | .cont (vec, next) =>
          next.val = i.val + 4 ∧ vec.val.map UScalar.val =
            encoded.val.map UScalar.val ++ cesuSurrogates point
      | .done _ => False ⦄ := by
  have atByte (k : Nat) (hk : k < 4) :
      (bytes.val[i.val + k]'(by omega)).val =
        (utf8Four point)[k]'(by simp [utf8Four]; omega) := by
    have ht : k < (((bytes.val.drop i.val).take 4).map UScalar.val).length := by
      simp [List.length_take]
      omega
    have h := List.getElem_of_eq inputWindow (i := k) ht
    simpa using h
  have leadEq : (bytes.val[i.val]'(by omega)).val = 240 + point / 262144 := by
    simpa [utf8Four] using atByte 0 (by decide)
  unfold cesu8.encode_bytes_loop0.body
  rw [ite_eq_left (by scalar_tac : i < bytes.len)]
  step
  have bv := congrArg UScalar.val b_post
  rw [leadEq] at bv
  have leadWidth : width b.val = 4 := by
    rw [bv]
    simp [width, show ¬240 + point / 262144 < 128 by omega,
      show ¬(194 ≤ 240 + point / 262144 ∧ 240 + point / 262144 ≤ 223) by omega,
      show ¬(224 ≤ 240 + point / 262144 ∧ 240 + point / 262144 ≤ 239) by omega,
      show 240 ≤ 240 + point / 262144 ∧ 240 + point / 262144 ≤ 244 by omega]
  have notAscii : ¬ b < 128#u8 := by scalar_tac
  have notZero : b ≠ 0#u8 := by scalar_tac
  rw [variant_test]
  by_cases hv : rustVariant variant = .java
  all_goals
    simp only [hv, decide_true, decide_false, bind_ok, ite_true, Bool.false_eq_true,
      ite_false, ite_eq_right notZero, ite_eq_right notAscii]
    step
    have w4 : w = 4#usize := by scalar_tac
    step
    step
    step
    rw [ite_eq_right (by simp [w4] : ¬ (w != 4#usize) = true)]
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    have secondVal : i8.val = 128 + (point / 4096) % 64 := by
      have hv := congrArg UScalar.val i8_post
      simp only [i7_post] at hv
      rw [hv]
      simpa [utf8Four, Cesu8.IndexedSpec.cont] using atByte 1 (by decide)
    have thirdVal : i14.val = 128 + (point / 64) % 64 := by
      have hv := congrArg UScalar.val i14_post
      simp only [i13_post] at hv
      rw [hv]
      simpa [utf8Four, Cesu8.IndexedSpec.cont] using atByte 2 (by decide)
    have fourthVal : i20.val = 128 + point % 64 := by
      have hv := congrArg UScalar.val i20_post
      simp only [i19_post] at hv
      rw [hv]
      simpa [utf8Four, Cesu8.IndexedSpec.cont] using atByte 3 (by decide)
    have contMask : cesu8.CONT_MASK.val = 63 := by unfold cesu8.CONT_MASK; decide
    have leadDigit : i4.val = point / 262144 := by
      rw [i4_post, UScalar.val_and, bv]
      exact prefix_payload 3 30 (by omega)
    have secondDigit : i9.val = (point / 4096) % 64 := by
      rw [i9_post, UScalar.val_and, secondVal, contMask]
      exact prefix_payload 6 2 (by omega)
    have thirdDigit : i15.val = (point / 64) % 64 := by
      rw [i15_post, UScalar.val_and, thirdVal, contMask]
      exact prefix_payload 6 2 (by omega)
    have fourthDigit : i21.val = point % 64 := by
      rw [i21_post, UScalar.val_and, fourthVal, contMask]
      exact prefix_payload 6 2 (by omega)
    have shiftLead : i6.val = 262144 * (point / 262144) := by
      rw [i6_post, i5_post, U8.cast_U32_val_eq, leadDigit, u32_shift_value _ _ (by omega)]
      omega
    have shiftSecond : i11.val = 4096 * ((point / 4096) % 64) := by
      rw [i11_post, i10_post, U8.cast_U32_val_eq, secondDigit, u32_shift_value _ _ (by omega)]
      omega
    have shiftThird : i17.val = 64 * ((point / 64) % 64) := by
      rw [i17_post, i16_post, U8.cast_U32_val_eq, thirdDigit, u32_shift_value _ _ (by omega)]
      omega
    have combine (n high low : Nat) (loBound : low < 2^n) :
        (2^n * high) ||| low = 2^n * high + low :=
      (Nat.two_pow_add_eq_or_of_lt loBound high).symm
    have highTwo : i12.val = 4096 * (64 * (point / 262144) + (point / 4096) % 64) := by
      rw [i12_post, UScalar.val_or, shiftLead, shiftSecond]
      have h := combine 18 (point / 262144) (4096 * ((point / 4096) % 64))
        (by omega)
      rw [show 2^18 = 262144 by decide] at h
      rw [h]
      omega
    have highThree : i18.val =
        64 * (4096 * (point / 262144) + 64 * ((point / 4096) % 64) + (point / 64) % 64) := by
      rw [i18_post, UScalar.val_or, highTwo, shiftThird]
      have h := combine 12 (64 * (point / 262144) + (point / 4096) % 64)
        (64 * ((point / 64) % 64)) (by omega)
      rw [show 2^12 = 4096 by decide] at h
      rw [h]
      omega
    have assembled : scalar.val = point := by
      rw [scalar_post, UScalar.val_or, highThree, i22_post, U8.cast_U32_val_eq, fourthDigit]
      have h := combine 6
        (4096 * (point / 262144) + 64 * ((point / 4096) % 64) + point / 64 % 64)
        (point % 64) (by omega)
      rw [show 2^6 = 64 by decide] at h
      rw [h]
      have := four_digit_sum point
      omega
    step
    step
    step
    step
    step
    step
    step
    step
    step
    step
    have highValue : i25.val = 55296 + (point - 65536) / 1024 := by
      rw [i25_post, UScalar.val_or, i24_post, UScalar.cast_val_eq, i23_post,
        Nat.shiftRight_eq_div_pow, c_post, assembled]
      change (((point - 65536) / 1024) % 65536) ||| 55296 = _
      rw [Nat.mod_eq_of_lt (by omega : (point - 65536) / 1024 < 65536), Nat.or_comm]
      exact combine 10 54 _ (by omega)
    have lowValue : i28.val = 56320 + (point - 65536) % 1024 := by
      rw [i28_post, UScalar.val_or, i27_post, UScalar.cast_val_eq, i26_post,
        UScalar.val_and, c_post, assembled]
      change (((point - 65536) &&& 1023) % 65536) ||| 56320 = _
      rw [show (point - 65536) &&& 1023 = (point - 65536) % 1024
        from Nat.and_two_pow_sub_one_eq_mod _ 10,
        Nat.mod_eq_of_lt (by omega : (point - 65536) % 1024 < 65536), Nat.or_comm]
      exact combine 10 55 _ (by omega)
    have highSlot : i29 = i25 := by
      rw [i29_post]
      simp [s2_post, s1_post, Array.set_val_eq]
    have storedHigh : i29.val = 55296 + (point - 65536) / 1024 := by
      rw [highSlot, highValue]
    step
    step
    have lowSlot : i30 = i28 := by
      rw [i30_post]
      simp [s2_post, Array.set_val_eq]
    have storedLow : i30.val = 56320 + (point - 65536) % 1024 := by
      rw [lowSlot, lowValue]
    step
    step as ⟨h0, h0Eq⟩
    step as ⟨acc1, acc1Eq⟩
    step as ⟨h1, h1Eq⟩
    have cap2 : acc1.val.length + 1 ≤ Usize.max := by
      simp only [acc1Eq, List.length_append, List.length_singleton]
      omega
    step as ⟨acc2, acc2Eq⟩
    step as ⟨h2, h2Eq⟩
    have cap3 : acc2.val.length + 1 ≤ Usize.max := by
      simp only [acc2Eq, acc1Eq, List.length_append, List.length_singleton]
      omega
    step as ⟨acc3, acc3Eq⟩
    step as ⟨l0, l0Eq⟩
    have cap4 : acc3.val.length + 1 ≤ Usize.max := by
      simp only [acc3Eq, acc2Eq, acc1Eq, List.length_append, List.length_singleton]
      omega
    step as ⟨acc4, acc4Eq⟩
    step as ⟨l1, l1Eq⟩
    have cap5 : acc4.val.length + 1 ≤ Usize.max := by
      simp only [acc4Eq, acc3Eq, acc2Eq, acc1Eq, List.length_append, List.length_singleton]
      omega
    step as ⟨acc5, acc5Eq⟩
    step as ⟨l2, l2Eq⟩
    have cap6 : acc5.val.length + 1 ≤ Usize.max := by
      simp only [acc5Eq, acc4Eq, acc3Eq, acc2Eq, acc1Eq, List.length_append, List.length_singleton]
      omega
    step as ⟨acc6, acc6Eq⟩
    have highBytes : [h0, h1, h2] = high.val := by
      apply List.ext_getElem
      · simp
      · intro n hn _
        simp only [List.length_cons, List.length_nil] at hn
        have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> assumption
    have lowBytes : [l0, l1, l2] = low.val := by
      apply List.ext_getElem
      · simp
      · intro n hn _
        simp only [List.length_cons, List.length_nil] at hn
        have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases hcases with rfl | rfl | rfl <;> assumption
    have appended : acc6.val = encoded.val ++ ([h0,h1,h2] ++ [l0,l1,l2]) := by
      simp [acc6Eq, acc5Eq, acc4Eq, acc3Eq, acc2Eq, acc1Eq, List.append_assoc]
    refine ⟨by simpa [w4] using i2_post, ?_⟩
    rw [appended, highBytes, lowBytes, List.map_append, List.map_append,
      high_post, low_post, storedHigh, storedLow]
    rfl

theorem decode_ascii_byte_step (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (decoded : alloc.vec.Vec Aeneas.Std.U8) (index : Usize) (asciiByte : Aeneas.Std.U8)
    (inputBound : index.val < bytes.val.length)
    (outputBound : decoded.val.length + 1 ≤ Usize.max)
    (hbyte : bytes.val[index.val]'inputBound = asciiByte)
    (ascii : asciiByte.val < 128)
    (noJavaZero : rustVariant variant = .java → asciiByte.val ≠ 0) :
    ∃ out next,
      cesu8.decode_from_iter_loop.body bytes variant decoded index = ok (cont (out, next)) ∧
      out.val = decoded.val ++ [asciiByte] ∧ next.val = index.val + 1 := by
  suffices h : cesu8.decode_from_iter_loop.body bytes variant decoded index ⦃ r =>
      ∃ out next, r = cont (out, next) ∧ out.val = decoded.val ++ [asciiByte] ∧
        next.val = index.val + 1 ⦄ by
    generalize cesu8.decode_from_iter_loop.body bytes variant decoded index = result at h ⊢
    cases result using Result.cases with
    | ret r =>
      rw [Aeneas.Std.WP.spec_ok] at h
      obtain ⟨out, next, rfl, ho, hn⟩ := h
      exact ⟨out, next, rfl, ho, hn⟩
    | vis effect k => simp only [Aeneas.Std.WP.spec_vis] at h
    | div => simp only [Aeneas.Std.WP.spec_div] at h
  unfold cesu8.decode_from_iter_loop.body
  have hne : index ≠ bytes.len := by scalar_tac
  simp only [ite_eq_right hne]
  step
  step
  rw [byte_post, hbyte, variant_test]
  have asciiLt : asciiByte < 128#u8 := by scalar_tac
  by_cases hv : rustVariant variant = .java
  · have nonzero : asciiByte ≠ 0#u8 := by
      have := noJavaZero hv
      scalar_tac
    simp only [hv, decide_true, bind_ok, ite_true, ite_eq_right nonzero, ite_eq_left asciiLt]
    step
    exact ⟨_, _, rfl, decoded1_post, index1_post⟩
  · simp only [hv, decide_false, bind_ok, Bool.false_eq_true, ite_false, ite_eq_left asciiLt]
    step
    exact ⟨_, _, rfl, decoded1_post, index1_post⟩

private theorem decode_canonical_chunk (variant : cesu8.Variant)
    (bytes : Slice Aeneas.Std.U8) (decoded : alloc.vec.Vec Aeneas.Std.U8) (index : Usize)
    (input output rest : List Nat)
    (token : CanonicalChunk (rustVariant variant) input output)
    (suffix : (bytes.val.map UScalar.val).drop index.val = input ++ rest)
    (capacity : decoded.val.length + input.length ≤ Usize.max) :
    ∃ out next,
      cesu8.decode_from_iter_loop.body bytes variant decoded index = ok (cont (out, next)) ∧
      out.val.map UScalar.val = decoded.val.map UScalar.val ++ output ∧
      next.val = index.val + input.length := by
  have enough : index.val + input.length ≤ bytes.val.length := by
    have lengths := congrArg List.length suffix
    simp only [List.length_drop, List.length_map, List.length_append] at lengths
    have nonempty : 0 < input.length := by cases token <;> simp
    omega
  let byteAt (n : Nat) (hn : n < input.length) : Aeneas.Std.U8 :=
    bytes.val[index.val + n]'(by omega)
  have bv (n : Nat) (hn : n < input.length) :
      (byteAt n hn).val = input[n] := by
    have atSuffix : n < ((bytes.val.map UScalar.val).drop index.val).length := by
      rw [suffix, List.length_append]
      omega
    calc
      (byteAt n hn).val = ((bytes.val.map UScalar.val).drop index.val)[n]'atSuffix := by
        simp only [byteAt, List.getElem_drop, List.getElem_map]
      _ = (input ++ rest)[n]'(by simp only [List.length_append]; omega) := by
        simp only [suffix]
      _ = input[n] := List.getElem_append_left hn
  cases token with
  | ascii b hb hv =>
    have h0 : (byteAt 0 (by simp)).val = b := bv 0 (by simp)
    obtain ⟨out, next, run, bytesEq, nextEq⟩ :=
      decode_ascii_byte_step variant bytes decoded index (byteAt 0 (by simp))
        (by simp at enough; omega) capacity rfl (by omega) (by simpa [h0] using hv)
    exact ⟨out, next, run, by simp [bytesEq, h0], nextEq⟩
  | javaNul hv =>
    have jav : variant = .Java := by cases variant <;> simp [rustVariant] at hv ⊢
    subst variant
    have h0 := bv 0 (by simp)
    have h1 := bv 1 (by simp)
    have leadEq : byteAt 0 (by simp) = 192#u8 := UScalar.val_eq_imp _ _ h0
    have trailEq : byteAt 1 (by simp) = 128#u8 := UScalar.val_eq_imp _ _ h1
    obtain ⟨out, next, run, bytesEq, nextEq⟩ :=
      decode_java_nul_step bytes decoded index enough
        (by simp at capacity; omega) leadEq trailEq
    exact ⟨out, next, run, by simp [bytesEq], nextEq⟩
  | two a b ha hb =>
    have h0 : (byteAt 0 (by simp)).val = a := bv 0 (by simp)
    have h1 : (byteAt 1 (by simp)).val = b := bv 1 (by simp)
    obtain ⟨out, next, run, bytesEq, nextEq⟩ :=
      decode_two_byte_step variant bytes decoded index
        (byteAt 0 (by simp)) (byteAt 1 (by simp)) enough capacity rfl rfl
        (by omega) (by omega) (by omega) (by omega)
    exact ⟨out, next, run, by simp [bytesEq, h0, h1], nextEq⟩
  | three a b c hb hc hab =>
    have h0 : (byteAt 0 (by simp)).val = a := bv 0 (by simp)
    have h1 : (byteAt 1 (by simp)).val = b := bv 1 (by simp)
    have h2 : (byteAt 2 (by simp)).val = c := bv 2 (by simp)
    obtain ⟨out, next, run, bytesEq, nextEq⟩ :=
      decode_bmp_three_byte_step variant bytes decoded index
        (byteAt 0 (by simp)) (byteAt 1 (by simp)) (byteAt 2 (by simp))
        enough capacity rfl rfl rfl (by omega) (by omega) (by omega) (by omega)
        (by simpa only [h0, h1] using hab)
    exact ⟨out, next, run, by simp [bytesEq, h0, h1, h2], nextEq⟩
  | pair b c e f hb hc he hf =>
    have lead1 : byteAt 0 (by simp) = 237#u8 := UScalar.val_eq_imp _ _ (bv 0 (by simp))
    have h1 : (byteAt 1 (by simp)).val = b := bv 1 (by simp)
    have h2 : (byteAt 2 (by simp)).val = c := bv 2 (by simp)
    have lead2 : byteAt 3 (by simp) = 237#u8 := UScalar.val_eq_imp _ _ (bv 3 (by simp))
    have h4 : (byteAt 4 (by simp)).val = e := bv 4 (by simp)
    have h5 : (byteAt 5 (by simp)).val = f := bv 5 (by simp)
    obtain ⟨out, next, run, bytesEq, nextEq⟩ :=
      decode_surrogate_pair_step variant bytes decoded index (byteAt 1 (by simp))
        (byteAt 2 (by simp)) (byteAt 4 (by simp)) (byteAt 5 (by simp)) enough
        (by simp at capacity; omega) lead1 rfl rfl lead2 rfl rfl
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    exact ⟨out, next, run, by simpa only [h1, h2, h4, h5] using bytesEq, nextEq⟩

private theorem canonicalChunk_length_le {v : Variant} {input output : List Nat}
    (token : CanonicalChunk v input output) : output.length ≤ input.length := by
  cases token <;> simp [utf8Four]

theorem decode_canonical_input_spec (variant : cesu8.Variant)
    (bytes : Slice Aeneas.Std.U8) (decoded : alloc.vec.Vec Aeneas.Std.U8)
    (expected : List Nat)
    (canonical : CanonicalDecode (rustVariant variant) (bytes.val.map UScalar.val) expected)
    (capacity : decoded.val.length + bytes.val.length ≤ Usize.max) :
    ∃ out, cesu8.decode_from_iter decoded bytes variant = ok (true, out) ∧
      out.val.map UScalar.val = decoded.val.map UScalar.val ++ expected := by
  suffices h : cesu8.decode_from_iter decoded bytes variant ⦃ result =>
      result.1 = true ∧ result.2.val.map UScalar.val = decoded.val.map UScalar.val ++ expected ⦄ by
    generalize cesu8.decode_from_iter decoded bytes variant = result at h ⊢
    cases result using Result.cases with
    | ret r =>
      rcases r with ⟨accepted, out⟩
      rw [Aeneas.Std.WP.spec_ok] at h
      rcases h with ⟨rfl, eq⟩
      exact ⟨out, rfl, eq⟩
    | vis effect k => simp only [Aeneas.Std.WP.spec_vis] at h
    | div => simp only [Aeneas.Std.WP.spec_div] at h
  unfold cesu8.decode_from_iter cesu8.decode_from_iter_loop
  let target := decoded.val.map UScalar.val ++ expected
  apply loop.spec_decr_nat (measure := fun state => bytes.val.length - state.2.val)
    (inv := fun (acc, idx) => ∃ input output : List Nat,
      idx.val ≤ bytes.val.length ∧
      (bytes.val.map UScalar.val).drop idx.val = input ∧
      acc.val.length + input.length ≤ Usize.max ∧
      CanonicalDecode (rustVariant variant) input output ∧
      acc.val.map UScalar.val ++ output = target)
  · rintro ⟨acc, idx⟩ ⟨input, output, bounded, suffix, room, grammar, assembled⟩
    dsimp only at *
    cases grammar with
    | nil =>
      have lengths := congrArg List.length suffix
      simp only [List.length_drop, List.length_map, List.length_nil] at lengths
      have atEnd : idx = bytes.len := by scalar_tac
      unfold cesu8.decode_from_iter_loop.body
      simp only [ite_eq_left atEnd, Aeneas.Std.WP.spec_ok, List.append_nil] at assembled ⊢
      exact ⟨True.intro, assembled⟩
    | cons token tail =>
      rename_i first rendered rest remainder
      have tokenPositive : 0 < first.length := by cases token <;> simp
      have inputCapacity : acc.val.length + first.length ≤ Usize.max := by
        simp only [List.length_append] at room
        omega
      obtain ⟨nextAcc, nextIdx, body, appended, advance⟩ :=
        decode_canonical_chunk variant bytes acc idx first rendered rest token suffix inputCapacity
      have nextBound : nextIdx.val ≤ bytes.val.length := by
        have lengths := congrArg List.length suffix
        simp only [List.length_drop, List.length_map, List.length_append] at lengths
        omega
      rw [body, Aeneas.Std.WP.spec_ok]
      refine ⟨⟨rest, remainder, nextBound, ?_, ?_, tail, ?_⟩, by dsimp only; omega⟩
      · rw [advance, ← List.drop_drop, suffix, List.drop_append]
        simp
      · have lengths := congrArg List.length appended
        simp only [List.length_map, List.length_append] at lengths
        have renderBound := canonicalChunk_length_le token
        dsimp only
        simp only [List.length_append] at room
        omega
      · rw [appended, List.append_assoc]
        exact assembled
  · exact ⟨bytes.val.map UScalar.val, expected, by simp, by simp,
      by simpa using capacity, canonical, rfl⟩

private theorem canonical_supplementary_token (v : Variant) (c : Nat)
    (min : 65536 ≤ c) (max : c < 1114112) :
    CanonicalChunk v (cesuSurrogates c) (utf8Four c) := by
  let high := 55296 + (c - 65536) / 1024
  let low := 56320 + (c - 65536) % 1024
  have highBounds : 55296 ≤ high ∧ high ≤ 56319 := by dsimp [high]; omega
  have lowBounds : 56320 ≤ low ∧ low ≤ 57343 := by dsimp [low]; omega
  have highBytes : unitBytes high = [237, Cesu8.IndexedSpec.cont (high / 64), Cesu8.IndexedSpec.cont high] := by
    simp only [unitBytes, ite_eq_right (show ¬high < 128 by omega),
      ite_eq_right (show ¬high < 2048 by omega)]
    rw [show 224 + high / 4096 = 237 by omega]
  have lowBytes : unitBytes low = [237, Cesu8.IndexedSpec.cont (low / 64), Cesu8.IndexedSpec.cont low] := by
    simp only [unitBytes, ite_eq_right (show ¬low < 128 by omega),
      ite_eq_right (show ¬low < 2048 by omega)]
    rw [show 224 + low / 4096 = 237 by omega]
  have highInvert : surrogateUnit (Cesu8.IndexedSpec.cont (high / 64)) (Cesu8.IndexedSpec.cont high) = high := by
    unfold surrogateUnit Cesu8.IndexedSpec.cont
    omega
  have lowInvert : surrogateUnit (Cesu8.IndexedSpec.cont (low / 64)) (Cesu8.IndexedSpec.cont low) = low := by
    unfold surrogateUnit Cesu8.IndexedSpec.cont
    omega
  have pairInvert : pairScalar high low = c := by
    unfold pairScalar high low
    omega
  change CanonicalChunk v (unitBytes high ++ unitBytes low) (utf8Four c)
  rw [highBytes, lowBytes]
  have expected : pairScalar (surrogateUnit (Cesu8.IndexedSpec.cont (high / 64)) (Cesu8.IndexedSpec.cont high))
      (surrogateUnit (Cesu8.IndexedSpec.cont (low / 64)) (Cesu8.IndexedSpec.cont low)) = c := by
    rw [highInvert, lowInvert, pairInvert]
  have token := CanonicalChunk.pair (v := v) (Cesu8.IndexedSpec.cont (high / 64)) (Cesu8.IndexedSpec.cont high)
    (Cesu8.IndexedSpec.cont (low / 64)) (Cesu8.IndexedSpec.cont low)
    (by unfold Cesu8.IndexedSpec.cont; omega) (by unfold Cesu8.IndexedSpec.cont; omega)
    (by unfold Cesu8.IndexedSpec.cont; omega) (by unfold Cesu8.IndexedSpec.cont; omega)
  rw [expected] at token
  exact token

private theorem canonical_scalar_token (v : Variant) (c : Nat) (valid : Char.isValidCharNat c) :
    CanonicalChunk v (encodeScalar v c) (utf8Scalar c) := by
  by_cases javaNul : v = .java ∧ c = 0
  · obtain ⟨java, zero⟩ := javaNul
    subst c
    simpa [encodeScalar, utf8Scalar, unitBytes, java] using CanonicalChunk.javaNul (v := v) java
  by_cases bmp : c < 65536
  · simp only [encodeScalar, utf8Scalar, ite_eq_right javaNul, ite_eq_left bmp]
    by_cases ascii : c < 128
    · simp only [unitBytes, ite_eq_left ascii]
      exact CanonicalChunk.ascii _ ascii (fun java hz => javaNul ⟨java, hz⟩)
    by_cases two : c < 2048
    · simp only [unitBytes, ite_eq_right ascii, ite_eq_left two]
      apply CanonicalChunk.two
      · omega
      · unfold Cesu8.IndexedSpec.cont
        omega
    simp only [unitBytes, ite_eq_right ascii, ite_eq_right two]
    apply CanonicalChunk.three
    · unfold Cesu8.IndexedSpec.cont
      omega
    · unfold Cesu8.IndexedSpec.cont
      omega
    · unfold Cesu8.IndexedSpec.cont
      omega
  · simp only [encodeScalar, utf8Scalar, ite_eq_right javaNul, ite_eq_right bmp]
    exact canonical_supplementary_token v c (by omega) (by rcases valid with h | ⟨_, h⟩ <;> omega)

theorem canonical_text_grammar (v : Variant) (text : Text) :
    CanonicalDecode v (encode v text) (utf8 text) := by
  induction text with
  | nil => exact CanonicalDecode.nil
  | cons c rest ih =>
    apply CanonicalDecode.cons _ ih
    exact canonical_scalar_token v c.toNat c.valid

theorem decode_canonical_text_spec (variant : cesu8.Variant)
    (bytes : Slice Aeneas.Std.U8) (decoded : alloc.vec.Vec Aeneas.Std.U8)
    (text : Text)
    (encodedInput : bytes.val.map UScalar.val = encode (rustVariant variant) text)
    (capacity : decoded.val.length + bytes.val.length ≤ Usize.max) :
    ∃ out, cesu8.decode_from_iter decoded bytes variant = ok (true, out) ∧
      out.val.map UScalar.val = decoded.val.map UScalar.val ++ utf8 text := by
  apply decode_canonical_input_spec variant bytes decoded (utf8 text) _ capacity
  rw [encodedInput]
  exact canonical_text_grammar (rustVariant variant) text

private theorem ascii_character_step (bytes : Slice Aeneas.Std.U8) (variant : cesu8.Variant)
    (encoded : alloc.vec.Vec Aeneas.Std.U8) (i : Usize) (hi : i.val < bytes.val.length)
    (point : Nat) (ascii : point < 128) (atPoint : bytes.val[i.val].val = point)
    (capacity : encoded.val.length + (encodeScalar (rustVariant variant) point).length ≤ Usize.max) :
    cesu8.encode_bytes_loop0.body bytes variant encoded i ⦃ result =>
      match result with
      | .cont (out, next) => next.val = i.val + 1 ∧
          out.val.map UScalar.val = encoded.val.map UScalar.val ++ encodeScalar (rustVariant variant) point
      | .done _ => False ⦄ := by
  unfold cesu8.encode_bytes_loop0.body
  rw [ite_eq_left (by scalar_tac : i < bytes.len)]
  step
  have bv : b.val = point := (congrArg UScalar.val b_post).trans atPoint
  have asciiLt : b < 128#u8 := by scalar_tac
  rw [variant_test]
  by_cases hv : rustVariant variant = .java
  · simp only [hv, decide_true, bind_ok, ite_true, ite_eq_left asciiLt]
    by_cases hz : b = 0#u8
    · rw [ite_eq_left hz]
      have z : point = 0 := by scalar_tac
      simp [encodeScalar, hv, z] at capacity ⊢
      step as ⟨acc1, acc1Eq⟩
      have cap2 : acc1.val.length + 1 ≤ Usize.max := by
        simp only [acc1Eq, List.length_append, List.length_singleton]
        omega
      step as ⟨acc2, acc2Eq⟩
      step as ⟨next, nextEq⟩
      exact ⟨nextEq, by simp [acc2Eq, acc1Eq, List.append_assoc]⟩
    · rw [ite_eq_right hz]
      have nz : point ≠ 0 := by scalar_tac
      simp [encodeScalar, hv, nz, unitBytes, ascii, show point < 65536 by omega] at capacity ⊢
      step as ⟨acc, accEq⟩
      step as ⟨next, nextEq⟩
      exact ⟨nextEq, by simp [accEq, bv]⟩
  · simp only [hv, decide_false, bind_ok, Bool.false_eq_true, ite_false, ite_eq_left asciiLt]
    simp [encodeScalar, hv, unitBytes, ascii, show point < 65536 by omega] at capacity ⊢
    step as ⟨acc, accEq⟩
    step as ⟨next, nextEq⟩
    exact ⟨nextEq, by simp [accEq, bv]⟩

private theorem utf8_width_pos (point : Nat) : 0 < (utf8Scalar point).length := by
  unfold utf8Scalar unitBytes utf8Four
  split
  · split
    · simp
    · split <;> simp
  · simp

private theorem char_max (scalar : Char) : scalar.toNat ≤ 1114111 := by
  have h := scalar.valid
  change scalar.toNat < 0xD800 ∨ 0xDFFF < scalar.toNat ∧ scalar.toNat < 0x110000 at h
  omega

private theorem encode_character_step (bytes : Slice Aeneas.Std.U8) (variant : cesu8.Variant)
    (encoded : alloc.vec.Vec Aeneas.Std.U8) (i : Usize) (scalar : Char)
    (endBound : i.val + (utf8Scalar scalar.toNat).length ≤ bytes.val.length)
    (capacity : encoded.val.length + (encodeScalar (rustVariant variant) scalar.toNat).length ≤ Usize.max)
    (window : ((bytes.val.drop i.val).take (utf8Scalar scalar.toNat).length).map UScalar.val =
        utf8Scalar scalar.toNat) :
    cesu8.encode_bytes_loop0.body bytes variant encoded i ⦃ result =>
      match result with
      | .cont (out, next) => next.val = i.val + (utf8Scalar scalar.toNat).length ∧
          out.val.map UScalar.val = encoded.val.map UScalar.val ++
            encodeScalar (rustVariant variant) scalar.toNat
      | .done _ => False ⦄ := by
  let point := scalar.toNat
  change cesu8.encode_bytes_loop0.body bytes variant encoded i ⦃ result =>
    match result with
    | .cont (out, next) => next.val = i.val + (utf8Scalar point).length ∧
        out.val.map UScalar.val = encoded.val.map UScalar.val ++
          encodeScalar (rustVariant variant) point
    | .done _ => False ⦄
  change i.val + (utf8Scalar point).length ≤ bytes.val.length at endBound
  change encoded.val.length + (encodeScalar (rustVariant variant) point).length ≤ Usize.max at capacity
  change ((bytes.val.drop i.val).take (utf8Scalar point).length).map UScalar.val = utf8Scalar point at window
  have hmax : point ≤ 1114111 := char_max scalar
  have positive := utf8_width_pos point
  have inRange : i.val < bytes.val.length := by omega
  have firstHit : 0 < (((bytes.val.drop i.val).take (utf8Scalar point).length).map
      UScalar.val).length := by rw [window]; exact positive
  have firstEq := List.getElem_of_eq window (i := 0) firstHit
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, Nat.add_zero] at firstEq
  by_cases ascii : point < 128
  · have small : utf8Scalar point = [point] := by
      simp [utf8Scalar, unitBytes, ascii, show point < 65536 by omega]
    have leadEq : bytes.val[i.val].val = point := by simpa [small] using firstEq
    simpa [small] using ascii_character_step bytes variant encoded i inRange point ascii leadEq capacity
  · by_cases bmp : point < 65536
    · have unity : encodeScalar (rustVariant variant) point = utf8Scalar point := by
        simp [encodeScalar, utf8Scalar, bmp, show point ≠ 0 by omega]
      have short : 194 ≤ bytes.val[i.val].val ∧ bytes.val[i.val].val ≤ 239 ∧
          width bytes.val[i.val].val = (utf8Scalar point).length := by
        by_cases two : point < 2048
        · have fmt : utf8Scalar point = [192 + point / 64, Cesu8.IndexedSpec.cont point] := by
            simp [utf8Scalar, unitBytes, ascii, bmp, two]
          have leadEq : bytes.val[i.val].val = 192 + point / 64 := by simpa [fmt] using firstEq
          rw [leadEq, fmt]
          simp only [width, List.length_cons, List.length_nil]
          split <;> try omega
          split <;> omega
        · have fmt : utf8Scalar point =
            [224 + point / 4096, Cesu8.IndexedSpec.cont (point / 64), Cesu8.IndexedSpec.cont point] := by
            simp [utf8Scalar, unitBytes, ascii, bmp, two]
          have leadEq : bytes.val[i.val].val = 224 + point / 4096 := by simpa [fmt] using firstEq
          rw [leadEq, fmt]
          simp only [width, List.length_cons, List.length_nil]
          split <;> try omega
          split <;> try omega
          split <;> omega
      obtain ⟨lo, hi, w⟩ := short
      have h := encode_short_step_spec bytes variant encoded i inRange lo hi
        (by rw [w]; exact endBound) (by rw [w, ← unity]; exact capacity)
      apply WP.spec_mono h
      intro result spec
      cases result with
      | done => exact spec
      | cont state =>
        rcases state with ⟨out, next⟩
        obtain ⟨nextEq, added⟩ := spec
        refine ⟨by simpa [w] using nextEq, ?_⟩
        rw [added, List.map_append, w, window, unity]
    · have size : (utf8Scalar point).length = 4 := by simp [utf8Scalar, utf8Four, bmp]
      have shape : utf8Scalar point = utf8Four point := by simp [utf8Scalar, bmp]
      have exp : encodeScalar (rustVariant variant) point = cesuSurrogates point := by
        simp [encodeScalar, bmp, show point ≠ 0 by omega]
      have len : (cesuSurrogates point).length = 6 := by
        simp [cesuSurrogates, unitBytes,
          show ¬55296 + (point - 65536) / 1024 < 128 by omega,
          show ¬55296 + (point - 65536) / 1024 < 2048 by omega,
          show ¬56320 + (point - 65536) % 1024 < 128 by omega,
          show ¬56320 + (point - 65536) % 1024 < 2048 by omega]
      have h := encode_supplementary_step_spec bytes variant encoded i point (by omega) hmax
        (by omega) (by rwa [exp,len] at capacity) (by rwa [size,shape] at window)
      simpa [size, exp] using h

private theorem scalar_encoding_length (v : Variant) (point : Nat) :
    (encodeScalar v point).length ≤ 2 * (utf8Scalar point).length := by
  by_cases hz : v = .java ∧ point = 0
  · obtain ⟨hv, hp⟩ := hz
    simp [hp, hv, encodeScalar, utf8Scalar, unitBytes]
  · by_cases bmp : point < 65536
    · simp [encodeScalar, utf8Scalar, hz, bmp]
      omega
    · simp [encodeScalar, utf8Scalar, utf8Four, cesuSurrogates, hz, bmp, unitBytes,
        show ¬55296 + (point - 65536) / 1024 < 128 by omega,
        show ¬55296 + (point - 65536) / 1024 < 2048 by omega,
        show ¬56320 + (point - 65536) % 1024 < 128 by omega,
        show ¬56320 + (point - 65536) % 1024 < 2048 by omega]

private theorem text_encoding_length (v : Variant) (text : Text) :
    (encode v text).length ≤ 2 * (utf8 text).length := by
  induction text with
  | nil => simp [encode, utf8]
  | cons first rest ih =>
    have charLength := scalar_encoding_length v first.toNat
    simp only [encode, utf8, List.flatMap_cons, List.length_append] at ih ⊢
    omega

private theorem encode_text_loop (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (encoded : alloc.vec.Vec Aeneas.Std.U8) (idx : Usize) (text : Text) (expected : List Nat)
    (idxBound : idx.val ≤ bytes.val.length)
    (suffix : (bytes.val.map UScalar.val).drop idx.val = utf8 text)
    (assembled : encoded.val.map UScalar.val ++ encode (rustVariant variant) text = expected)
    (room : expected.length ≤ Usize.max) :
    cesu8.encode_bytes_loop0 bytes variant encoded idx ⦃ out =>
      out.val.map UScalar.val = expected ⦄ := by
  unfold cesu8.encode_bytes_loop0
  apply loop.spec_decr_nat (measure := fun state => bytes.val.length - state.2.val)
    (inv := fun (acc, cursor) => ∃ rest : Text,
      cursor.val ≤ bytes.val.length ∧
      (bytes.val.map UScalar.val).drop cursor.val = utf8 rest ∧
      acc.val.map UScalar.val ++ encode (rustVariant variant) rest = expected)
  · rintro ⟨acc, cursor⟩ ⟨rest, bounded, remaining, accContents⟩
    dsimp only at *
    cases rest with
    | nil =>
      have hl := congrArg List.length remaining
      simp only [List.length_drop, List.length_map, utf8, List.flatMap_nil, List.length_nil] at hl
      have atEnd : ¬cursor < bytes.len := by scalar_tac
      unfold cesu8.encode_bytes_loop0.body
      rw [ite_eq_right atEnd]
      simpa [encode] using accContents
    | cons first rest =>
      have hPositive := utf8_width_pos first.toNat
      have hRemaining : (bytes.val.map UScalar.val).drop cursor.val =
          utf8Scalar first.toNat ++ utf8 rest := by simpa [utf8] using remaining
      have lengths := congrArg List.length hRemaining
      simp only [List.length_drop, List.length_map, List.length_append] at lengths
      have windowBound : cursor.val + (utf8Scalar first.toNat).length ≤ bytes.val.length := by omega
      have contents : acc.val.map UScalar.val ++
          (encodeScalar (rustVariant variant) first.toNat ++ encode (rustVariant variant) rest) = expected := by
        simpa [encode] using accContents
      have outLengths := congrArg List.length contents
      simp only [List.length_append, List.length_map] at outLengths
      have needed : acc.val.length + (encodeScalar (rustVariant variant) first.toNat).length ≤ Usize.max := by omega
      have window : ((bytes.val.drop cursor.val).take (utf8Scalar first.toNat).length).map UScalar.val =
          utf8Scalar first.toNat := by
        rw [List.map_take, List.map_drop, hRemaining]
        simp
      have h := encode_character_step bytes variant acc cursor first windowBound needed window
      apply WP.spec_mono h
      intro result post
      cases result with
      | done => exact False.elim post
      | cont progress =>
        rcases progress with ⟨nextAcc, nextCursor⟩
        rcases post with ⟨advance, added⟩
        refine ⟨⟨rest, by dsimp only; omega, ?_, ?_⟩, by dsimp only; omega⟩
        · rw [advance, ← List.drop_drop, hRemaining, List.drop_append]
          simp
        · rw [added, List.append_assoc]
          exact contents
  · exact ⟨_, idxBound, suffix, assembled⟩

theorem encode_utf8_text_spec (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (text : Text) (input : bytes.val.map UScalar.val = utf8 text)
    (capacity : bytes.val.length + bytes.val.length ≤ Usize.max) :
    cesu8.encode_bytes bytes variant ⦃ out =>
      out.val.map UScalar.val = encode (rustVariant variant) text ⦄ := by
  have lengthEq := congrArg List.length input
  simp only [List.length_map] at lengthEq
  have needed := text_encoding_length (rustVariant variant) text
  have room : (encode (rustVariant variant) text).length ≤ Usize.max := by omega
  unfold cesu8.encode_bytes
  step
  step
  · cases System.Platform.numBits_eq <;> scalar_tac
  · apply encode_text_loop variant bytes _ _ text
    · simp
    · simpa using input
    · simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]
    · exact room

theorem decode_bad_lead_step (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (decoded : alloc.vec.Vec Aeneas.Std.U8) (index : Usize) (lead : Aeneas.Std.U8)
    (inputBound : index.val < bytes.val.length)
    (hbyte : bytes.val[index.val]'inputBound = lead)
    (nonAscii : 128 ≤ lead.val)
    (noJavaNul : rustVariant variant = .java → lead.val ≠ 192)
    (badWidth : width lead.val = 0 ∨ width lead.val = 4) :
    cesu8.decode_from_iter_loop.body bytes variant decoded index = ok (done (false, decoded)) := by
  suffices h : cesu8.decode_from_iter_loop.body bytes variant decoded index ⦃ r =>
      r = done (false, decoded) ⦄ by
    generalize cesu8.decode_from_iter_loop.body bytes variant decoded index = result at h ⊢
    cases result using Result.cases with
    | ret r =>
      rw [Aeneas.Std.WP.spec_ok] at h
      rw [h]
    | vis effect k => simp only [Aeneas.Std.WP.spec_vis] at h
    | div => simp only [Aeneas.Std.WP.spec_div] at h
  unfold cesu8.decode_from_iter_loop.body
  have hne : index ≠ bytes.len := by scalar_tac
  simp only [ite_eq_right hne]
  step
  step
  rw [byte_post, hbyte, variant_test]
  have nonzero : lead ≠ 0#u8 := by scalar_tac
  have nonascii : ¬ lead < 128#u8 := by scalar_tac
  by_cases hv : rustVariant variant = .java <;> first
  | have isJava : rustVariant variant = .java := hv
    have notNul : lead ≠ 192#u8 := by
      have := noJavaNul isJava
      scalar_tac
    simp only [isJava, decide_true, bind_ok, ite_true, ite_eq_right nonzero,
      ite_eq_right nonascii, ite_eq_right notNul]
  | simp only [hv, decide_false, bind_ok, Bool.false_eq_true, ite_false, ite_eq_right nonascii]
  all_goals
    step as ⟨w, w_post⟩
    by_cases last : index1 = bytes.len
    · rw [ite_eq_left last]
      exact (Aeneas.Std.WP.spec_ok _).mpr rfl
    · rw [ite_eq_right last]
      step
      step
      simp only [lift, bind_ok]
      rcases badWidth with invalid | four
      · have w0 : w.val = 0 := w_post.trans invalid
        simp only [w0, ite_self, Aeneas.Std.WP.spec_ok]
      · have w4 : w.val = 4 := w_post.trans four
        simp only [w4, ite_self, Aeneas.Std.WP.spec_ok]

end Cesu8.Indexed
