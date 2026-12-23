/-
  Default profile: contracts on unchanged release bodies.
  Contract ids refer to ../specification.md §5.1.
-/
import Proofs.Consts
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-! ## Character predicates (C-CHAR-*) -/

/-- C-CHAR-IS-SYMBOL. -/
theorem character_is_symbol (ch : Character) :
    Character.is_symbol ch =
      ok (match ch with | Character.Symbol v => some v | _ => none) := by
  cases ch <;> rfl

/-- C-CHAR-IS-PADDING. -/
theorem character_is_padding (ch : Character) :
    ∃ b, Character.is_padding ch = ok b ∧ (b = true ↔ ch = Character.Padding) := by
  cases ch <;> simp [Character.is_padding]

/-- C-CHAR-IS-IGNORED. -/
theorem character_is_ignored (ch : Character) :
    ∃ b, Character.is_ignored ch = ok b ∧ (b = true ↔ ch = Character.Ignored) := by
  cases ch <;> simp [Character.is_ignored]

/-- C-CHAR-IS-INVALID. -/
theorem character_is_invalid (ch : Character) :
    ∃ b, Character.is_invalid ch = ok b ∧ (b = true ↔ ch = Character.Invalid) := by
  cases ch <;> simp [Character.is_invalid]

/-! ## Block sizes -/

@[simp] theorem encLen_1 : encLen 1 = 1 := by decide
@[simp] theorem decLen_1 : decLen 1 = 8 := by decide
@[simp] theorem encLen_2 : encLen 2 = 1 := by decide
@[simp] theorem decLen_2 : decLen 2 = 4 := by decide
@[simp] theorem encLen_3 : encLen 3 = 3 := by decide
@[simp] theorem decLen_3 : decLen 3 = 8 := by decide
@[simp] theorem encLen_4 : encLen 4 = 1 := by decide
@[simp] theorem decLen_4 : decLen 4 = 2 := by decide
@[simp] theorem encLen_5 : encLen 5 = 5 := by decide
@[simp] theorem decLen_5 : decLen 5 = 8 := by decide
@[simp] theorem encLen_6 : encLen 6 = 3 := by decide
@[simp] theorem decLen_6 : decLen 6 = 4 := by decide

/-! ## Table facts -/

theorem bytes_getD {e : Slice Std.U8} {i : Nat} (h : i < e.val.length) :
    (bytes e).getD i 0 = e.val[i].val := by
  simp [bytes, List.getD_eq_getElem?_getD, h]

theorem bytes_length (e : Slice Std.U8) : (bytes e).length = e.val.length := by
  simp [bytes]

structure Facts (e : Slice Std.U8) (P : Params) : Prop where
  bit_lo : 1 ≤ P.bit
  bit_hi : P.bit ≤ 6
  len : e.val.length = 514 + (tableTail P).length
  sym : ∀ i < 256, (bytes e).getD i 0 = P.symbols.getD (i % 2 ^ P.bit) 0
  val : ∀ c < 256, (bytes e).getD (256 + c) 0 = classByte (P.classify c)
  symlt : ∀ c < 256, (match P.classify c with | .symbol v => v < 2 ^ P.bit | _ => true) = true
  pad : (bytes e).getD 512 0 = P.pad.getD 128
  padlt : P.pad.all (· < 128) = true
  hdr : (bytes e).getD 513 0 = headerByte P
  tail : (bytes e).drop 514 = tableTail P
  wrap : (match P.wrap with
   | some (w, sep) => 0 < w && w < 256 && !sep.isEmpty && sep.length < 256 &&
       w % decLen P.bit == 0 && sep.length ≤ w
   | none => true) = true

theorem facts_of_valid {e : Slice Std.U8} {P : Params} (h : Valid (bytes e) P = true) :
    Facts e P := by
  simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h5'⟩, h6⟩, h6'⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, by rw [← bytes_length]; exact h3, h4, h5, h5', h6, h6', h7, h8, h9⟩

theorem header_bits (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (m c : Bool) :
    let h := b + (if m then 8 else 0) + (if c then 16 else 0)
    h % 8 = b ∧ (h &&& 7) = b ∧ ((h &&& 8) != 0) = m ∧ ((h &&& 16) != 0) = c ∧ h < 256 := by
  interval_cases b <;> cases m <;> cases c <;> decide

theorem Facts.idx {e : Slice Std.U8} {P : Params} (F : Facts e P) {i : Nat} (hi : i < 514) :
    i < e.val.length := by
  have := F.len; omega

theorem spec_result_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ value, m = ok value ∧ p value := by
  cases m using Result.cases with
  | ret value => exact ⟨value, rfl, WP.spec_ok value |>.mp h⟩
  | vis effect k => exact False.elim ((WP.spec_vis effect k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

theorem lt_numBits {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ System.Platform.numBits := by
  cases System.Platform.numBits_eq <;> simp_all <;> omega

theorem Facts.bit_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.bit e ⦃ b => b.val = P.bit ⦄ := by
  have h513 := F.hdr
  rw [bytes_getD (F.idx (by decide))] at h513
  have hh := header_bits P.bit F.bit_lo F.bit_hi P.msb P.ctbEff
  have hl : 513 < e.length := F.idx (by decide)
  have h6 := F.bit_hi
  unfold Encoding.bit
  step*
  have h7 : (7#u8 : Std.U8).val = 7 := rfl
  simp only [UScalar.cast_val_eq, i1_post, UScalar.val_and, i_post, h513, h7]
  simp only [headerByte] at *
  rw [hh.2.1]
  exact Nat.mod_eq_of_lt (lt_numBits (by omega))

theorem Facts.byte {e : Slice Std.U8} {P : Params} (F : Facts e P) {i : Nat}
    (hi : i < e.val.length) : e.val[i].val = (bytes e).getD i 0 := (bytes_getD hi).symm

theorem tableTail_len_le {P : Params} (h : P.wrap = none) : (tableTail P).length ≤ 1 := by
  simp only [tableTail, h]; split <;> simp

theorem Facts.wrap_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.wrap e ⦃ o =>
      match P.wrap with
      | none => o = none
      | some (w, sep) => ∃ c s, o = some (c, s) ∧ c.val = w ∧ s.val.map (·.val) = sep ⦄ := by
  have ht := F.tail
  have hw := F.wrap
  have hlen := F.len
  unfold Encoding.wrap
  cases hP : P.wrap with
  | none =>
    have := tableTail_len_le hP
    have hc : Slice.len e ≤ 515#usize := by
      have : (Slice.len e).val = e.val.length := by simp [Slice.len, Slice.length]
      scalar_tac
    simp only [hc, if_true, WP.spec_ok]
  | some ws =>
    obtain ⟨w, sep⟩ := ws
    simp only [hP, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      ne_eq, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨hw0, hw1⟩, hs0⟩, hs1⟩, _⟩, _⟩ := hw
    have htl : tableTail P = w :: sep := by simp [tableTail, hP]
    rw [htl] at ht hlen
    have hsl : sep.length ≥ 1 := by cases sep <;> simp_all
    have hl : ¬ Slice.len e ≤ 515#usize := by
      have : (Slice.len e).val = e.val.length := by simp [Slice.len, Slice.length]
      simp at hlen; scalar_tac
    have h514 : (bytes e).getD 514 0 = w := by
      have : ((bytes e).drop 514).getD 0 0 = w := by rw [ht]; rfl
      simpa using this
    rw [bytes_getD (by simp at hlen; omega)] at h514
    have hdrop : ((bytes e).drop 515) = sep := by
      have : ((bytes e).drop 514).drop 1 = sep := by rw [ht]; rfl
      simpa [List.drop_drop] using this
    simp only [hl, if_false]
    step*
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp [i2_post, UScalar.cast_val_eq, i1_post, h514]
      exact Nat.mod_eq_of_lt (lt_numBits (by omega))
    · simp only [s_post, bytes] at *
      rw [← hdrop, List.map_drop]

/-! ## Accessor contracts (C-BITWIDTH, C-ALIGN, C-INTERPRET) -/

theorem enc_spec (b : Std.Usize) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 6) :
    enc b ⦃ r => r.val = encLen b.val ⦄ := by
  unfold enc
  have : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 := by omega
  rcases this with h | h | h | h | h | h <;> simp [h, WP.spec_ok, encLen] <;> decide

theorem bit_width_generic {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.bit_width e ⦃ b => b.val = P.bit ⦄ := by
  unfold Encoding.bit_width; exact F.bit_spec

theorem encode_align_generic {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.encode_align e ⦃ a => a.val = P.align ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hw := F.wrap
  unfold Encoding.encode_align
  apply WP.spec_bind F.bit_spec; intro b hb
  apply WP.spec_bind F.wrap_spec; intro o ho
  cases hP : P.wrap with
  | none =>
    simp only [hP] at ho; subst ho
    simp only
    apply WP.spec_mono (enc_spec b (by omega) (by omega))
    intro r hr; simp [Params.align, hP, hr, hb]
  | some ws =>
    obtain ⟨w, sep⟩ := ws
    simp only [hP] at ho hw
    obtain ⟨c, s, rfl, hc, _⟩ := ho
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨⟨⟨⟨⟨hw0, hw1⟩, _⟩, _⟩, hwd⟩, _⟩ := hw
    simp only
    step*
    simp only [Params.align, hP]
    rw [a_post, i2_post, hc, hb]
    have hb6 : P.bit = 1 ∨ P.bit = 2 ∨ P.bit = 3 ∨ P.bit = 4 ∨ P.bit = 5 ∨ P.bit = 6 := by omega
    rcases hb6 with h | h | h | h | h | h <;> simp only [h, encLen_1, encLen_2, encLen_3, encLen_4,
      encLen_5, encLen_6, decLen_1, decLen_2, decLen_3, decLen_4, decLen_5, decLen_6] at hwd ⊢ <;> omega

/-- Relation between a release `Character` and a model character class. -/
def charRel : Character → CharClass → Prop
  | Character.Symbol v, .symbol w => v.val = w
  | Character.Padding, .padding => True
  | Character.Ignored, .ignored => True
  | Character.Invalid, .invalid => True
  | _, _ => False

theorem Facts.val_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.val e ⦃ a => ∀ c < 256, a.val[c]!.val = classByte (P.classify c) ⦄ := by
  have hlen := F.len
  unfold Encoding.val
  have h0 : ({ start := 256#usize, «end» := 512#usize } : core.ops.range.Range Std.Usize).start ≤
      ({ start := 256#usize, «end» := 512#usize } : core.ops.range.Range Std.Usize).end := by
    simp
  have h1 : ({ start := 256#usize, «end» := 512#usize } : core.ops.range.Range Std.Usize).end.val ≤
      e.length := by simp [Slice.length]; omega
  step*
  have hsl : s.len = 256#usize := by
    have : s.len.val = 256 := by simpa [Slice.len, Slice.length] using s_post1
    scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from]
  rw [dif_pos hsl]
  simp only [bind_ok, core.result.Result.unwrap, WP.spec_ok]
  intro c hc
  have hc' : 256 + c < e.val.length := by omega
  have := F.val c hc
  rw [bytes_getD hc'] at this
  rw [← this]
  rw [Array.from_val, s_post, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc']

theorem interpret_byte_generic {e : Slice Std.U8} {P : Params} (F : Facts e P) (c : Std.U8) :
    Encoding.interpret_byte e c ⦃ ch => charRel ch (P.classify c.val) ⦄ := by
  unfold Encoding.interpret_byte
  apply WP.spec_bind F.val_spec; intro a ha
  have hcv : c.val < 256 := c.hBounds
  have hv := ha c.val hcv
  have hsl := F.symlt c.val hcv
  have h6 := F.bit_hi
  have h64 : 2 ^ P.bit ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h6; simpa using this
  have hcast : (UScalar.cast UScalarTy.Usize c).val = c.val := by
    simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by omega : c.val < 2 ^ 32))]
  have hidx : (UScalar.cast UScalarTy.Usize c).val < a.length := by
    rw [hcast]; simp [Std.Array.length]; omega
  obtain ⟨x, hx, hxv⟩ := spec_result_ok (Array.index_usize_spec a _ hidx)
  simp only [lift, bind_ok, hx]
  have hi1 : x.val = classByte (P.classify c.val) := by
    have hcl : c.val < a.val.length := by simp [Std.Array.length] at hidx ⊢; omega
    rw [← hv]; subst hxv; simp [hcast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hcl]
  split
  · simp only [WP.spec_ok]
    have hl : (UScalar.mk (128#8) : Std.U8).val = 128 := rfl
    simp only [hl] at hi1
    revert hi1 hsl
    cases P.classify c.val <;> simp [classByte, charRel] <;> omega
  · simp only [WP.spec_ok]
    have hl : (UScalar.mk (129#8) : Std.U8).val = 129 := rfl
    simp only [hl] at hi1
    revert hi1 hsl
    cases P.classify c.val <;> simp [classByte, charRel] <;> omega
  · simp only [WP.spec_ok]
    have hl : (UScalar.mk (130#8) : Std.U8).val = 130 := rfl
    simp only [hl] at hi1
    revert hi1 hsl
    cases P.classify c.val <;> simp [classByte, charRel] <;> omega
  · rename_i h1 h2 h3
    have n1 : x.val ≠ 128 := fun h => h1 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n2 : x.val ≠ 129 := fun h => h2 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have n3 : x.val ≠ 130 := fun h => h3 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    simp only [WP.spec_ok]
    have hxc : (UScalar.cast UScalarTy.Usize x).val = x.val := by
      simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by have := x.hBounds; simp at this; omega : x.val < 2 ^ 32))]
    rw [hi1] at n1 n2 n3 hxc
    revert n1 n2 n3 hsl hxc
    cases P.classify c.val <;> simp [classByte, charRel]

/-! ## Derived `Clone` and `PartialEq` (structural) -/

theorem decodeKind_clone (k : DecodeKind) : DecodeKind.Insts.CoreCloneClone.clone k = ok k := rfl

theorem decodeKind_eq (a b : DecodeKind) :
    ∃ r, DecodeKind.Insts.CoreCmpPartialEqDecodeKind.eq a b = ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [DecodeKind.Insts.CoreCmpPartialEqDecodeKind.eq, read_discriminant, DecodeKind.read_discriminant] <;> decide

theorem decodeError_clone (x : DecodeError) : DecodeError.Insts.CoreCloneClone.clone x = ok x := rfl

theorem decodeError_eq (a b : DecodeError) :
    ∃ r, DecodeError.Insts.CoreCmpPartialEqDecodeError.eq a b = ok r ∧ (r = true ↔ a = b) := by
  obtain ⟨pa, ka⟩ := a; obtain ⟨pb, kb⟩ := b
  unfold DecodeError.Insts.CoreCmpPartialEqDecodeError.eq
  by_cases h : pa = pb
  · subst h; obtain ⟨r, hr, hiff⟩ := decodeKind_eq ka kb
    simp only [if_true]; exact ⟨r, hr, by rw [hiff]; simp⟩
  · simp [h]

theorem decodePartial_clone (x : DecodePartial) :
    DecodePartial.Insts.CoreCloneClone.clone x = ok x := rfl

theorem decodePartial_eq (a b : DecodePartial) :
    ∃ r, DecodePartial.Insts.CoreCmpPartialEqDecodePartial.eq a b = ok r ∧ (r = true ↔ a = b) := by
  obtain ⟨ra, wa, ea⟩ := a; obtain ⟨rb, wb, eb⟩ := b
  unfold DecodePartial.Insts.CoreCmpPartialEqDecodePartial.eq
  by_cases h1 : ra = rb
  · by_cases h2 : wa = wb
    · subst h1; subst h2; obtain ⟨r, hr, hiff⟩ := decodeError_eq ea eb
      simp only [if_true]; exact ⟨r, hr, by rw [hiff]; simp⟩
    · simp [h2]
  · simp [h1]

theorem character_clone (x : Character) : Character.Insts.CoreCloneClone.clone x = ok x := rfl

theorem character_eq (a b : Character) :
    ∃ r, Character.Insts.CoreCmpPartialEqCharacter.eq a b = ok r ∧ (r = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [Character.Insts.CoreCmpPartialEqCharacter.eq, read_discriminant, Character.read_discriminant,
      lift] <;> first | decide | (intros; simp_all) | skip

theorem encoding_clone (x : Encoding) : Encoding.Insts.CoreCloneClone.clone x = ok x := by
  simp [Encoding.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone]

theorem encoding_eq (a b : Encoding) :
    ∃ r, Encoding.Insts.CoreCmpPartialEqEncoding.eq a b = ok r ∧ (r = true ↔ a = b) := by
  unfold Encoding.Insts.CoreCmpPartialEqEncoding.eq
  exact spec_result_ok (core.slice.cmp.PartialEqSlice.eq_homo_spec _ a b
    (by intro x y; simp [liftFun2, WP.spec_ok]))

/-! ## Contracts for the 18 constants (C-BITWIDTH, C-ALIGN, C-INTERPRET) -/

/-- C-BITWIDTH: `bit_width` of every standard constant is its documented bit width. -/
theorem bit_width_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧
    ∃ w, Encoding.bit_width e = ok w ∧ w.val = p.2.bit := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  exact ⟨e, he, spec_result_ok (bit_width_generic (facts_of_valid hv))⟩

/-- C-ALIGN: `encode_align` of every standard constant is `encLen` (or the input bytes
per full line when wrapping). -/
theorem encode_align_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧
    ∃ a, Encoding.encode_align e = ok a ∧ a.val = p.2.align := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  exact ⟨e, he, spec_result_ok (encode_align_generic (facts_of_valid hv))⟩

/-- C-INTERPRET: for every byte, `interpret_byte` of every standard constant is the
documented classification (after translation). -/
theorem interpret_byte_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧ ∀ c : Std.U8,
    ∃ ch, Encoding.interpret_byte e c = ok ch ∧ charRel ch (p.2.classify c.val) := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  exact ⟨e, he, fun c => spec_result_ok (interpret_byte_generic (facts_of_valid hv) c)⟩

end DataEncodingProofs
