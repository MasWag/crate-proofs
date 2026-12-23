/-
  Adapted profile: accessor lemmas for an `Encoding` whose table is `Valid` for `P`.
  The accessors (`bit`, `msb`, `ctb`, `pad`, `wrap`, `sym`, `val`, `has_ignore`) are
  unchanged release bodies.
-/
import Proofs.Consts
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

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

end DataEncodingProofs
