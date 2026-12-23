/-
  Adapted profile: `Encoding`-level encode contracts (C-ENC-LEN, C-ENC-MUT) for tables
  that are `Valid` for documented parameters, and their instances for the constants.
-/
import Proofs.EncodeImpl
import Mathlib.Tactic.IntervalCases
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

theorem Facts.msb_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.msb e ⦃ m => m = P.msb ⦄ := by
  have h513 := F.hdr
  rw [bytes_getD (F.idx (by decide))] at h513
  have hh := header_bits P.bit F.bit_lo F.bit_hi P.msb P.ctbEff
  have hl : 513 < e.length := F.idx (by decide)
  unfold Encoding.msb
  step*
  have h8 : (8#u8 : Std.U8).val = 8 := rfl
  have : i1.val = (P.bit + (if P.msb then 8 else 0) + (if P.ctbEff then 16 else 0)) &&& 8 := by
    rw [i1_post, UScalar.val_and, i_post, h513, h8]; rfl
  have hz : (i1 != 0#u8) = (i1.val != 0) := by
    by_cases h : i1.val = 0
    · have : i1 = 0#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      rw [this]; decide
    · have : i1 ≠ 0#u8 := fun h' => h (by rw [h']; rfl)
      have h1 : (i1 != 0#u8) = true := bne_iff_ne.mpr this
      have h2 : (i1.val != 0) = true := bne_iff_ne.mpr h
      rw [h1, h2]
  rw [hz, this]; exact hh.2.2.1

theorem Facts.ctb_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.ctb e ⦃ m => m = P.ctbEff ⦄ := by
  have h513 := F.hdr
  rw [bytes_getD (F.idx (by decide))] at h513
  have hh := header_bits P.bit F.bit_lo F.bit_hi P.msb P.ctbEff
  have hl : 513 < e.length := F.idx (by decide)
  unfold Encoding.ctb
  step*
  have h16 : (16#u8 : Std.U8).val = 16 := rfl
  have : i1.val = (P.bit + (if P.msb then 8 else 0) + (if P.ctbEff then 16 else 0)) &&& 16 := by
    rw [i1_post, UScalar.val_and, i_post, h513, h16]; rfl
  have hz : (i1 != 0#u8) = (i1.val != 0) := by
    by_cases h : i1.val = 0
    · have : i1 = 0#u8 := UScalar.eq_of_val_eq (by rw [h]; rfl)
      rw [this]; decide
    · have : i1 ≠ 0#u8 := fun h' => h (by rw [h']; rfl)
      have h1 : (i1 != 0#u8) = true := bne_iff_ne.mpr this
      have h2 : (i1.val != 0) = true := bne_iff_ne.mpr h
      rw [h1, h2]
  rw [hz, this]; exact hh.2.2.2.1

theorem Facts.pad_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.pad e ⦃ o => o.map (·.val) = P.pad ⦄ := by
  have h512 := F.pad
  rw [bytes_getD (F.idx (by decide))] at h512
  have hpl := F.padlt
  have hl : 512 < e.length := F.idx (by decide)
  unfold Encoding.pad
  step as ⟨i, i_post⟩
  have h128 : (128#u8 : Std.U8).val = 128 := rfl
  split
  · rename_i h
    have : i.val < 128 := by have := (UScalar.lt_equiv i 128#u8).mp h; simpa using this
    simp only [WP.spec_ok, Option.map_some]
    rw [i_post] at this ⊢; rw [h512] at this ⊢
    revert this hpl; cases P.pad <;> simp
  · rename_i h
    have : ¬ i.val < 128 := by intro h'; apply h; exact (UScalar.lt_equiv i 128#u8).mpr (by simpa using h')
    simp only [WP.spec_ok, Option.map_none]
    rw [i_post, h512] at this
    revert this hpl; cases P.pad <;> simp

theorem dispatch_bit_spec (b : Std.Usize) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 6) :
    adapted.dispatch_bit_a b ⦃ r => r = b ⦄ := by
  unfold adapted.dispatch_bit_a
  have : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 := by omega
  rcases this with h | h | h | h | h | h <;> simp [h, WP.spec_ok]

theorem Facts.has_ignore_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    Encoding.has_ignore e ⦃ b => b = (tableTail P != []) ⦄ := by
  have hlen := F.len
  unfold Encoding.has_ignore
  simp only [WP.spec_ok]
  have : (Slice.len e).val = 514 + (tableTail P).length := by simp [Slice.len, Slice.length]; omega
  cases h : tableTail P with
  | nil =>
    have h3 : (Slice.len e).val = 514 := by rw [this, h]; rfl
    have h4 : (([] : List Nat) != []) = false := rfl
    rw [h4]; have : ¬ (e.len ≥ 515#usize) := by scalar_tac
    simp [this]
  | cons x xs =>
    have h3 : 515 ≤ (Slice.len e).val := by rw [this, h]; simp; omega
    have h4 : (x :: xs != []) = true := rfl
    rw [h4]; have : e.len ≥ 515#usize := by scalar_tac
    simp [this]

theorem Facts.sym_a_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    adapted.Encoding.sym_a e ⦃ a => ∀ q < 256, a.val[q]!.val = P.symbols.getD (q % 2 ^ P.bit) 0 ⦄ := by
  have hlen := F.len
  unfold adapted.Encoding.sym_a
  have h1 : ({ start := 0#usize, «end» := 256#usize } : core.ops.range.Range Std.Usize).end.val ≤
      e.length := by simp [Slice.length]; omega
  step*
  intro q hq
  have hq' : q < e.val.length := by omega
  have hs1l : s1.val.length = (256#usize : Std.Usize).val := by
    simp [Slice.length] at s1_post1; simpa using s1_post1
  rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ hs1l, s1_post,
    List.getElem!_slice _ _ _ _ ⟨by simp [Slice.length] at h1; omega, by omega⟩]
  have := F.sym q hq
  rw [bytes_getD hq'] at this
  rw [← this]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hq']

theorem Facts.val_a_spec {e : Slice Std.U8} {P : Params} (F : Facts e P) :
    adapted.Encoding.val_a e ⦃ a => ∀ c < 256, a.val[c]!.val = classByte (P.classify c) ⦄ := by
  have hlen := F.len
  unfold adapted.Encoding.val_a
  have h1 : ({ start := 256#usize, «end» := 512#usize } : core.ops.range.Range Std.Usize).end.val ≤
      e.length := by simp [Slice.length]; omega
  step*
  intro c hc
  have hc' : 256 + c < e.val.length := by omega
  have hs1l : s1.val.length = (256#usize : Std.Usize).val := by
    simp [Slice.length] at s1_post1; simpa using s1_post1
  rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ hs1l, s1_post,
    List.getElem!_slice _ _ _ _ ⟨by simp [Slice.length] at h1; omega, by omega⟩]
  have := F.val c hc
  rw [bytes_getD hc'] at this
  rw [← this]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hc']

theorem lenUnwrapped_le (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (pad : Bool) (n : Nat) :
    encodedLenUnwrapped b pad n ≤ 8 * n + 8 := by
  have hsz := block_sizes b hb1 hb2
  have hdl : decLen b ≤ 8 := by interval_cases b <;> decide
  unfold encodedLenUnwrapped encodedLenPad encodedLenBase ceilDiv
  split
  · have : (n + encLen b - 1) / encLen b ≤ n + 1 := by
      apply Nat.div_le_of_le_mul
      have : n ≤ encLen b * n := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega
    have := Nat.mul_le_mul this hdl; omega
  · have := Nat.div_le_self (8 * n + b - 1) b; omega

theorem encode_wrap_len_a_spec (bit : Std.Usize) (pad : Option Std.U8)
    (wrap : Option (Std.Usize × Slice Std.U8)) (len : Std.Usize) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hl : 16 * len.val + 600 ≤ Usize.max)
    (hw : ∀ c s, wrap = some (c, s) → 0 < c.val ∧ c.val < 256 ∧ s.length ≤ c.val) :
    adapted.encode_wrap_len_a bit pad wrap len ⦃ r =>
      r.val = (match wrap with
        | none => encodedLenUnwrapped bit.val pad.isSome len.val
        | some (c, s) => encodedLenWrap c.val s.length (encodedLenUnwrapped bit.val pad.isSome len.val)) ⦄ := by
  have hu := lenUnwrapped_le bit.val hb1 hb2 pad.isSome len.val
  unfold adapted.encode_wrap_len_a
  apply WP.spec_bind (encode_pad_len_a_spec bit pad len hb1 hb2 (by omega)); intro i hi
  cases wrap with
  | none => simp [WP.spec_ok, hi]
  | some cs =>
    obtain ⟨c, s⟩ := cs
    obtain ⟨hc0, hc1, hsl⟩ := hw c s rfl
    simp only
    have hmx : i.val + c.val ≤ Usize.max := by omega
    apply WP.spec_bind (div_ceil_spec i c (by omega) hmx); intro i3 hi3
    have hcd : i3.val ≤ i.val / c.val + 1 := by
      rw [hi3]; unfold ceilDiv
      have h := Nat.div_add_mod i.val c.val
      have hr := Nat.mod_lt i.val (show c.val > 0 by omega)
      have : (i.val + c.val - 1) / c.val < i.val / c.val + 2 := by
        rw [Nat.div_lt_iff_lt_mul (by omega), Nat.add_mul, Nat.mul_comm (i.val / c.val)]; omega
      omega
    have hprod : (Slice.len s).val * i3.val ≤ i.val + c.val := by
      have h1 : (Slice.len s).val * i3.val ≤ c.val * (i.val / c.val + 1) :=
        Nat.mul_le_mul (by simp [Slice.len, Slice.length] at hsl ⊢; omega) hcd
      have h2 : c.val * (i.val / c.val) ≤ i.val := Nat.mul_div_le _ _
      rw [Nat.mul_add, Nat.mul_one] at h1; omega
    step*
    simp [encodedLenWrap, *, Slice.len, Slice.length]

theorem Facts.wrap_hyp {e : Slice Std.U8} {P : Params} (F : Facts e P)
    {o : Option (Std.Usize × Slice Std.U8)}
    (ho : match P.wrap with
      | none => o = none
      | some (w, sep) => ∃ c s, o = some (c, s) ∧ c.val = w ∧ s.val.map (·.val) = sep) :
    ∀ c s, o = some (c, s) → 0 < c.val ∧ c.val < 256 ∧ s.length ≤ c.val := by
  intro c s hcs
  have hw := F.wrap
  cases hP : P.wrap with
  | none => simp only [hP] at ho; rw [ho] at hcs; cases hcs
  | some ws =>
    obtain ⟨w, sep⟩ := ws
    simp only [hP] at ho hw
    obtain ⟨c', s', rfl, hc, hs⟩ := ho
    cases hcs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, ne_eq] at hw
    obtain ⟨⟨⟨⟨⟨hw0, hw1⟩, _⟩, _⟩, _⟩, hle⟩ := hw
    have : s.length = sep.length := by rw [← hs]; simp [Slice.length]
    omega

/-- C-ENC-LEN (adapted body), generic over valid tables. -/
theorem encode_len_generic {e : Slice Std.U8} {P : Params} (F : Facts e P) (len : Std.Usize)
    (hl : len.val ≤ Usize.max / 512) :
    adapted.Encoding.encode_len_adapted e len ⦃ r => r.val = P.encodedLen len.val ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hmx : 16 * len.val + 600 ≤ Usize.max := by
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    have := Nat.div_mul_le_self Usize.max 512; omega
  unfold adapted.Encoding.encode_len_adapted
  step as ⟨m, hm⟩
  have : len ≤ m := by scalar_tac
  simp only [massert, this, ite_true, bind_ok]
  apply WP.spec_bind F.bit_spec; intro b hb
  apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
  apply WP.spec_bind F.pad_spec; intro o ho
  apply WP.spec_bind F.wrap_spec; intro w hw
  apply WP.spec_mono (encode_wrap_len_a_spec b o w len (by omega) (by omega) hmx (F.wrap_hyp hw))
  intro r hr
  rw [hr, hb]
  have hos : o.isSome = P.pad.isSome := by rw [← ho]; cases o <;> rfl
  unfold Params.encodedLen
  cases hP : P.wrap with
  | none => simp only [hP] at hw; subst hw; simp [hos]
  | some ws =>
    obtain ⟨wd, sep⟩ := ws
    simp only [hP] at hw
    obtain ⟨c, s, rfl, hc, hs⟩ := hw
    have : s.length = sep.length := by rw [← hs]; simp [Slice.length]
    simp [hos, hc, this]

/-- C-ENC-MUT (adapted body), generic over valid unwrapped tables. -/
theorem encode_mut_generic {e : Slice Std.U8} {P : Params} (F : Facts e P) (hnw : P.wrap = none)
    (input output : Slice Std.U8) (hl : input.length ≤ Usize.max / 512)
    (ho : output.length = P.encodedLen input.length) :
    adapted.Encoding.encode_mut_adapted e input output ⦃ res =>
      vals res = P.encode (vals input) ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hmx : 16 * input.length + 600 ≤ Usize.max := by
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    have := Nat.div_mul_le_self Usize.max 512; omega
  have hlv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  unfold adapted.Encoding.encode_mut_adapted
  apply WP.spec_bind (encode_len_generic F input.len (by rw [hlv]; exact hl)); intro i2 hi2
  have : Slice.len output = i2 := by
    apply UScalar.eq_of_val_eq; rw [hi2, hlv, ← ho]; simp [Slice.len, Slice.length]
  simp only [massert, this, ite_true, bind_ok]
  apply WP.spec_bind F.bit_spec; intro b hb
  apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
  apply WP.spec_bind F.msb_spec; intro m hm
  apply WP.spec_bind F.pad_spec; intro o ho'
  apply WP.spec_bind F.wrap_spec; intro w hw
  apply WP.spec_bind F.sym_a_spec; intro a ha
  simp only [hnw] at hw; subst hw
  unfold adapted.encode_wrap_mut_a
  simp only
  have hos : o.isSome = P.pad.isSome := by rw [← ho']; cases o <;> rfl
  apply WP.spec_mono (encode_pad_a_spec b m a P.symbols (by omega) (by omega)
    (by intro q hq; rw [ha q hq, hb]) o input output (by omega)
    (by rw [ho]; simp [Params.encodedLen, hnw, hos, hb]))
  intro res hres
  rw [hres, ho', hb, hm]
  simp [Params.encode, hnw]

end DataEncodingProofs
