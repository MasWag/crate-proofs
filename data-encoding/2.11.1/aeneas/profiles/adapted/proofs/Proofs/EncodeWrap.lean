/-
  Adapted profile: wrapped encoding. `encode_wrap_mut_a` with `wrap = some (col, end)`
  computes the specification's `wrap col end (encode …)`, and the `Encoding`-level
  C-ENC-MUT contract holds for every valid table, wrapped or not (in particular for
  `BASE64_MIME` and `BASE64_MIME_PERMISSIVE`).
-/
import Proofs.EncodeApi
import Proofs.EncodeWrapMath
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- The full-line loop of `encode_wrap_mut_a`. -/
theorem encode_wrap_loop (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hsym : ∀ q < 256, sym.val[q]!.val = alpha.getD (q % 2 ^ bit.val) 0)
    (s input output : Slice Std.U8) (E D W : Std.Usize) (k : Nat) (hk : 1 ≤ k)
    (hW : W.val = decLen bit.val * k) (hE : E.val = k * encLen bit.val)
    (hD : D.val = W.val + s.length) (hlen : 8 * input.length + 8 ≤ Usize.max)
    (n : Nat) (hn : E.val * n ≤ input.length) (ho : D.val * n ≤ output.length) :
    ∀ (r : core.ops.range.Range Std.Usize) (out : Slice Std.U8),
    r.end.val = n → r.start.val ≤ r.end.val → out.length = output.length →
    (vals out).take (D.val * r.start.val) =
      wrapL W.val (vals s) (encode bit.val msb alpha none ((vals input).take (E.val * r.start.val))) →
    adapted.encode_wrap_mut_a_loop r bit msb sym s input out E D W ⦃ res =>
      res.length = output.length ∧
      (vals res).take (D.val * n) =
        wrapL W.val (vals s) (encode bit.val msb alpha none ((vals input).take (E.val * n))) ⦄ := by
  intro r out hre hrs hol hpre
  have hsz := block_sizes bit.val hb1 hb2
  unfold adapted.encode_wrap_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Slice Std.U8) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end.val = n ∧ p.1.start.val ≤ p.1.end.val ∧ p.2.length = output.length ∧
      (vals p.2).take (D.val * p.1.start.val) =
        wrapL W.val (vals s) (encode bit.val msb alpha none ((vals input).take (E.val * p.1.start.val))))
  · rintro ⟨r', out'⟩ ⟨he', hs', hl', hp'⟩
    simp only at he' hs' hl' hp'
    unfold adapted.encode_wrap_mut_a_loop.body
    by_cases hlt : r'.start.val < r'.end.val
    · have hmax : r'.start.val < Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_true] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      have hre1 : r1.end = r'.end := by assumption
      have hre1' : r1.end.val = r'.end.val := by rw [hre1]
      simp only
      have hi1 : E.val * r'.start.val + E.val ≤ input.length := by
        have := Nat.mul_le_mul_left E.val (show r'.start.val + 1 ≤ n by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have hi2 : D.val * r'.start.val + D.val ≤ out'.length := by
        have := Nat.mul_le_mul_left D.val (show r'.start.val + 1 ≤ n by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      apply WP.spec_bind (chunk_a_spec input E r'.start hi1); intro sIn hsIn
      apply WP.spec_bind (chunk_mut_a_spec out' D r'.start hi2); intro ⟨s2, back⟩ ⟨hs2l, hback⟩
      have hsInl : sIn.length = k * encLen bit.val := by
        simp only [Slice.length] at hi1 ⊢; rw [hsIn]; simp; omega
      have hWs2 : W.val ≤ s2.length := by omega
      step as ⟨s3, back3, hs3v, hs3l, hback3⟩
      have hline : ceilDiv (8 * sIn.length) bit.val = W.val := by
        rw [hsInl, hW]
        rw [show 8 * (k * encLen bit.val) = bit.val * (decLen bit.val * k) by
          calc 8 * (k * encLen bit.val) = (8 * encLen bit.val) * k := by ring
          _ = (bit.val * decLen bit.val) * k := by rw [hsz.1]
          _ = bit.val * (decLen bit.val * k) := by ring]
        exact ceilDiv_mul _ _ hb1
      apply WP.spec_bind (encode_base_a_spec bit msb sym alpha hb1 hb2 hsym sIn s3 (by omega)
        (by rw [hs3l, hline]))
      intro s4 hs4
      have hs4l : s4.length = W.val := by
        rw [← vals_length, hs4, encode_none_length bit.val hb1 hb2 msb alpha _ (vals_lt _),
          vals_length]; exact hline
      have hs5l : (back3 s4).length = D.val := by
        have := hback3 s4; simp only [Slice.length] at this ⊢; rw [this]; simp
        simp [Slice.length] at hs2l; exact hs2l
      have hW5 : W.val ≤ (back3 s4).length := by omega
      step as ⟨s6, back6, hs6v, hs6l, hback6⟩
      have hs6s : s6.length = s.length := by rw [hs6l, hs5l]; omega
      step as ⟨s7, hs7⟩
      subst s7
      -- the chunk written: the encoded line followed by the separator
      have hv8 : vals (back6 s) = vals s4 ++ vals s := by
        have e6 : vals (back6 s) = (vals (back3 s4)).setSlice! W.val (vals s) := by
          unfold vals; rw [hback6]; simp [List.map_setSlice!]
        have e3 : vals (back3 s4) = (vals s2).setSlice! 0 (vals s4) := by
          unfold vals; rw [hback3]; simp [List.map_setSlice!]
        rw [e6, setSlice_full _ _ _ (by rw [vals_length, vals_length]; omega), e3]
        have := take_setSlice (vals s2) (vals s4) 0 (by rw [vals_length, vals_length]; omega)
        rw [vals_length, hs4l] at this; simp at this; rw [this]
      have hv8l : (vals (back6 s)).length = D.val := by
        rw [hv8, List.length_append, vals_length, vals_length]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · rw [hback]; simp [Slice.setSlice!, Slice.length]; simpa [Slice.length] using hl'
      · rw [hback, vals_setSlice, hr1]
        have key := take_setSlice (vals out') (vals (back6 s)) (D.val * r'.start.val)
          (by rw [hv8l, vals_length]; omega)
        rw [hv8l] at key
        have hvin : vals sIn = ((vals input).drop (k * encLen bit.val * r'.start.val)).take
            (k * encLen bit.val) := by
          unfold vals; rw [hsIn, hE]; simp [List.map_take, List.map_drop]
        rw [show D.val * (r'.start.val + 1) = D.val * r'.start.val + D.val by ring, key, hp', hv8,
          hs4, hvin, hE, hW]
        rw [hE] at hi1
        rw [wrapL_encode_step bit.val hb1 hb2 msb alpha k hk (vals s) (vals input) (vals_lt _)
          r'.start.val (by rw [vals_length, Nat.mul_add, Nat.mul_one]; omega)]
      · omega
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_false] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      simp only [WP.spec_ok]
      have : r'.start.val = n := by omega
      rw [this] at hp'
      exact ⟨hl', hp'⟩
  · exact ⟨hre, hrs, hol, hpre⟩

/-- `encode_wrap_mut_a` with wrapping enabled computes the specification's wrapped
encoding. -/
theorem encode_wrap_mut_a_some_spec (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hsym : ∀ q < 256, sym.val[q]!.val = alpha.getD (q % 2 ^ bit.val) 0)
    (pad : Option Std.U8) (c : Std.Usize) (s : Slice Std.U8)
    (hc0 : 0 < c.val) (hc1 : c.val < 256) (hs0 : s.length ≠ 0) (hs1 : s.length ≤ c.val)
    (hcd : c.val % decLen bit.val = 0)
    (input output : Slice Std.U8) (hl : 16 * input.length + 600 ≤ Usize.max)
    (ho : output.length =
      encodedLenWrap c.val s.length (encodedLenUnwrapped bit.val pad.isSome input.length)) :
    adapted.encode_wrap_mut_a bit msb sym pad (some (c, s)) input output ⦃ res =>
      vals res = wrap c.val (vals s) (encode bit.val msb alpha (pad.map (·.val)) (vals input)) ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdl := ew_decLen_pos bit.val hb1 hb2
  have hdl8 : decLen bit.val ≤ 8 := by
    have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by
      omega
    rcases this with h | h | h | h | h | h <;> simp [h]
  have hlv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hslv : s.len.val = s.length := by simp [Slice.len, Slice.length]
  obtain ⟨k, hck⟩ : ∃ k, c.val = decLen bit.val * k :=
    ⟨c.val / decLen bit.val, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hcd)).symm⟩
  have hkc : c.val / decLen bit.val = k := by rw [hck]; exact Nat.mul_div_cancel_left _ (by omega)
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hck; omega
    · exact h
  have hkle : k ≤ c.val := by rw [hck]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hmx : 16 * input.length + 600 ≤ Usize.max := hl
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold adapted.encode_wrap_mut_a
  simp only
  apply WP.spec_bind (encode_wrap_len_a_spec bit pad (some (c, s)) input.len hb1 hb2
    (by rw [hlv]; exact hl) (by intro c' s' h; cases h; exact ⟨hc0, hc1, hs1⟩)); intro i3 hi3
  simp only at hi3
  have hcmp : Slice.len output = i3 := by
    apply UScalar.eq_of_val_eq; rw [hi3, holv, ho, hlv]
  simp only [hcmp, massert, ite_true, bind_ok]
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hi5z : i5 = 0#usize := by
    apply UScalar.eq_of_val_eq; rw [hi5, hi4]; simpa using hcd
  simp only [hi5z, massert, ite_true, bind_ok]
  step as ⟨i6, hi6⟩
  have hi6v : i6.val = k := by rw [hi6, hi4, hkc]
  step as ⟨i7, hi7⟩
  have hel5 : encLen bit.val ≤ 5 := hsz.2.2
  have hkel : k * encLen bit.val ≤ 255 * 5 := Nat.mul_le_mul (by omega) hel5
  step as ⟨i8, hi8⟩
  have hi8v : i8.val = k * encLen bit.val := by rw [hi8, hi6v, hi7]
  have hkdl : k * decLen bit.val ≤ c.val := by rw [hck, Nat.mul_comm]
  step as ⟨i9, hi9⟩
  have hi9v : i9.val = c.val := by rw [hi9, hi6v, hi4, hck, Nat.mul_comm]
  step as ⟨i11, hi11⟩
  have hi11v : i11.val = c.val + s.length := by rw [hi11, hi9v, hslv]
  step as ⟨i13, hi13⟩
  have hi13v : i13.val = c.val := by rw [hi13, hi11v, hslv]; omega
  have hE0 : 0 < i8.val := by rw [hi8v]; exact Nat.mul_pos (by omega) hsz.2.1
  step as ⟨i15, hi15⟩
  have hi15v : i15.val = input.length / (k * encLen bit.val) := by rw [hi15, hlv, hi8v]
  generalize hn : i15.val = n at *
  have hEn : k * encLen bit.val * n ≤ input.length := by
    rw [hi15v, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have hr : input.length - k * encLen bit.val * n < k * encLen bit.val := by
    have := Nat.mod_lt input.length (show k * encLen bit.val > 0 by rw [← hi8v]; exact hE0)
    rw [Nat.mod_eq_sub_mul_div] at this; rw [hi15v]; exact this
  -- the unwrapped length splits into the `n` full lines and the last line
  have hsplitL := lenUnwrapped_split bit.val hb1 hb2 pad.isSome k n input.length hEn
  set q := encodedLenUnwrapped bit.val pad.isSome (input.length - k * encLen bit.val * n) with hq
  have hqc : q ≤ c.val ∧ (q = 0 ↔ input.length - k * encLen bit.val * n = 0) := by
    by_cases h0 : input.length - k * encLen bit.val * n = 0
    · have : q = 0 := by rw [hq, h0, lenUnwrapped_zero bit.val hb1 hb2]
      exact ⟨by omega, by omega⟩
    · have := lenUnwrapped_line bit.val hb1 hb2 pad.isSome k
        (input.length - k * encLen bit.val * n) (by omega) (by omega)
      rw [← hck, ← hq] at this; exact ⟨this.2, by omega⟩
  have hceil : ceilDiv (encodedLenUnwrapped bit.val pad.isSome input.length) c.val =
      n + (if q = 0 then 0 else 1) := by
    rw [hsplitL, ← hck]; exact ceilDiv_lines c.val n q (by omega) hqc.1
  have hotot : output.length = (c.val + s.length) * n + q + s.length * (if q = 0 then 0 else 1) := by
    rw [ho]; unfold encodedLenWrap; rw [hceil, hsplitL, ← hck]; ring
  have hDn : (c.val + s.length) * n ≤ output.length := by rw [hotot]; omega
  apply WP.spec_bind (encode_wrap_loop bit msb sym alpha hb1 hb2 hsym s input output i8 i11 i13 k hk
    (by rw [hi13v, hck]) hi8v (by rw [hi11v, hi13v]) (by omega) n (by rw [hi8v]; exact hEn)
    (by rw [hi11v]; exact hDn)
    { start := 0#usize, «end» := i15 } output (by simp [hn]) (by simp) rfl
    (by simp [encode_nil, wrapL_nil]))
  intro output1 ⟨hl1, hp1⟩
  rw [hi8v, hi11v, hi13v] at hp1
  have hspec := wrap_encode_eq bit.val hb1 hb2 msb alpha (pad.map (·.val)) k hk (vals s)
    (by intro h; apply hs0; rw [← vals_length, h]; rfl) (vals input) (vals_lt _) n
    (by rw [vals_length]; exact hEn) (by rw [vals_length]; exact hr)
  rw [← hck] at hspec
  have hpadS : (pad.map (·.val)).isSome = pad.isSome := by cases pad <;> rfl
  have hil : input.length ≤ Usize.max := by scalar_tac
  have hmul : i8.val * i15.val ≤ Usize.max := by rw [hi8v, hn]; omega
  step as ⟨i17, hi17⟩
  have hi17v : i17.val = k * encLen bit.val * n := by rw [hi17, hi8v, hn]
  split
  · rename_i hgt
    have hgt' : k * encLen bit.val * n < input.length := by
      have := (UScalar.lt_equiv i17 input.len).mp hgt; rw [hlv, hi17v] at this; simpa using this
    have hq0 : q ≠ 0 := by intro h; have := hqc.2.mp h; omega
    simp only [hq0, ite_false] at hotot
    have hol : output.length ≤ Usize.max := by scalar_tac
    have hmul2 : i11.val * i15.val ≤ Usize.max := by rw [hi11v, hn]; omega
    step as ⟨i18, hi18⟩
    have hi18v : i18.val = (c.val + s.length) * n := by rw [hi18, hi11v, hn]
    step as ⟨i20, hi20⟩
    have hi20v : i20.val = input.length - k * encLen bit.val * n := by rw [hi20, hlv, hi17v]
    apply WP.spec_bind (encode_pad_len_a_spec bit pad i20 hb1 hb2 (by rw [hi20v]; omega))
    intro i21 hi21
    have hi21v : i21.val = q := by rw [hi21, hi20v]
    have hadd : i18.val + i21.val ≤ Usize.max := by rw [hi18v, hi21v]; omega
    step as ⟨i22, hi22⟩
    have hi22v : i22.val = (c.val + s.length) * n + q := by rw [hi22, hi18v, hi21v]
    step as ⟨s1, hs1v, hs1l⟩
    step as ⟨s2, back2, hs2v, hs2l, hback2⟩
    have hs1l' : s1.length = input.length - k * encLen bit.val * n := by rw [hs1l, hi17v]
    apply WP.spec_bind (encode_pad_a_spec bit msb sym alpha hb1 hb2 hsym pad s1 s2
      (by rw [hs1l']; omega) (by rw [hs2l, hi22v, hi18v, hs1l']; omega))
    intro s3 hs3
    have hs3l : s3.length = q := by
      rw [← vals_length, hs3, encode_length bit.val hb1 hb2 msb alpha _ _ (vals_lt _), vals_length,
        hs1l', hpadS]
    have hb2l : (back2 s3).length = output.length := by
      rw [hback2]; simp [Slice.length] at hl1 ⊢; exact hl1
    step as ⟨s4, back4, hs4v, hs4l, hback4⟩
    have hs4s : s4.length = s.length := by rw [hs4l, hb2l, hi22v, hotot]; omega
    step as ⟨s5, hs5⟩
    subst s5
    rw [hspec, if_pos (by rw [vals_length]; exact hgt')]
    have e4 : vals (back4 s) = (vals (back2 s3)).setSlice! i22.val (vals s) := by
      unfold vals; rw [hback4]; simp [List.map_setSlice!]
    have e2 : vals (back2 s3) = (vals output1).setSlice! i18.val (vals s3) := by
      unfold vals; rw [hback2]; simp [List.map_setSlice!]
    rw [e4, setSlice_full _ _ _ (by rw [vals_length, vals_length, hb2l, hi22v, hotot]; omega)]
    have := take_setSlice (vals output1) (vals s3) i18.val
      (by rw [vals_length, vals_length, hl1, hs3l, hi18v, hotot]; omega)
    rw [vals_length, hs3l, show i18.val + q = i22.val by rw [hi22v, hi18v]] at this
    rw [e2, this, hi18v, hp1, hs3]
    have hvs1 : vals s1 = (vals input).drop (k * encLen bit.val * n) := by
      unfold vals; rw [hs1v, hi17v]; simp [List.map_drop]
    rw [hvs1, List.append_assoc]
  · rename_i hle
    have hle' : ¬ k * encLen bit.val * n < input.length := by
      intro h; apply hle; apply (UScalar.lt_equiv i17 input.len).mpr; rw [hlv, hi17v]; simpa using h
    have hq0 : q = 0 := hqc.2.mpr (by omega)
    simp only [hq0, if_true] at hotot
    rw [WP.spec_ok, hspec, if_neg (by rw [vals_length]; exact hle'), List.append_nil, ← hp1]
    rw [List.take_of_length_le (by rw [vals_length, hl1, hotot]; omega)]

end DataEncodingProofs
