/-
  Adapted profile: the ignored-character decode path (`decode_wrap_mut_a` with
  `has_ignore = true`, `decode_wrap_block_a`, `skip_ignore`) on wrapped padded encoder
  output, reduced to two properties of the padded decoder `decode_pad_mut_a`:
  `PadDecodeOk` (success on padded encoder output) and `PadDecodeStop` (on full blocks
  followed by an ignored character it stops before that character, after decoding the full
  blocks). Both are hypotheses here; they are properties of `decode_pad_mut_a` alone.
-/
import Proofs.DecodeImpl
import Proofs.DecodeLen
import Proofs.DecodeIgnoreMath
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- `c` is an ignored character for the values table `vt` (value `IGNORE = 129`). -/
def wiIgn (vt : Std.Array Std.U8 256#usize) (c : Nat) : Prop := (vt.val[c]!).val = 129

/-- Success of the padded decoder on padded encoder output, with the buffer length checked
by `decode_pad_mut_a`'s own assertion. -/
def PadDecodeOk (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (p : Nat) : Prop :=
  ∀ (y : List Nat), (∀ z ∈ y, z < 256) → ∀ (input output : Slice Std.U8),
    vals input = encode bit.val msb alpha (some p) y →
    output.length = input.length / decLen bit.val * encLen bit.val →
    input.length ≤ Usize.max / 8 →
    adapted.decode_pad_mut_a bit msb ctb vt true input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = y.length) ∧
      (vals res.2).take y.length = y ⦄

/-- The padded decoder on full (unpadded) blocks followed by an ignored character: it fails
with `read`/`written` at the end of the full blocks, which it has decoded. -/
def PadDecodeStop (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) : Prop :=
  ∀ (y : List Nat), (∀ z ∈ y, z < 256) → y.length % encLen bit.val = 0 →
  ∀ (c : Nat) (rest : List Nat) (input output : Slice Std.U8),
    wiIgn vt c →
    vals input = encode bit.val msb alpha none y ++ c :: rest →
    decLen bit.val ≤ rest.length + 1 →
    input.length % decLen bit.val = 0 →
    output.length = input.length / decLen bit.val * encLen bit.val →
    input.length ≤ Usize.max / 8 →
    adapted.decode_pad_mut_a bit msb ctb vt true input output ⦃ res =>
      ∃ part : DecodePartial, res.1 = core.result.Result.Err part ∧
        part.read.val = (encode bit.val msb alpha none y).length ∧
        part.written.val = y.length ∧ (vals res.2).take y.length = y ⦄

theorem wi_IGNORE_val : (IGNORE : Std.U8).val = 129 := by unfold IGNORE; rfl

theorem wi_vals_getElem (s : Slice Std.U8) (j : Nat) (hj : j < s.val.length) :
    (s.val[j]).val = (vals s)[j]! := by
  simp [vals, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- `skip_ignore` from `q` stops at `q'` when the characters in `[q, q')` are ignored and
the character at `q'` (if any) is not. -/
theorem skip_ignore_spec (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8)
    (q : Std.Usize) (q' : Nat) (hq : q.val ≤ q') (hq' : q' ≤ input.length)
    (hign : ∀ j, q.val ≤ j → j < q' → wiIgn vt ((vals input)[j]!))
    (hstop : q' < input.length → ¬ wiIgn vt ((vals input)[q']!)) :
    skip_ignore vt input q ⦃ r => r.val = q' ⦄ := by
  unfold skip_ignore skip_ignore_loop
  apply loop.spec_decr_nat (measure := fun (i : Std.Usize) => q' - i.val)
    (inv := fun i => q.val ≤ i.val ∧ i.val ≤ q')
  · intro i ⟨h1, h2⟩
    unfold skip_ignore_loop.body
    by_cases hlt : i < Slice.len input
    · rw [if_pos hlt]
      have hil : i.val < input.val.length := by
        have := (UScalar.lt_equiv i (Slice.len input)).mp hlt
        simpa [Slice.len, Slice.length] using this
      step as ⟨y, hy⟩
      have hyb : y.val < 256 := by have := y.hBounds; simpa using this
      simp only [lift, bind_ok]
      have hcast : (UScalar.cast UScalarTy.Usize y).val = y.val := by
        simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by omega : y.val < 2 ^ 32))]
      have hidx : (UScalar.cast UScalarTy.Usize y).val < vt.length := by
        rw [hcast]; simp [Std.Array.length]; omega
      step as ⟨v, hv⟩
      have hvv : v.val = (vt.val[(vals input)[i.val]!]!).val := by
        have hvl : y.val < vt.val.length := by
          have := hidx; rw [hcast] at this; simpa [Std.Array.length] using this
        rw [hv]; simp only [hcast]
        rw [← wi_vals_getElem input i.val hil, ← hy]
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl]
      by_cases hig : v = IGNORE
      · rw [if_pos hig]
        have hv129 : v.val = 129 := by rw [hig, wi_IGNORE_val]
        have hiq : i.val < q' := by
          by_contra hc
          have heq : i.val = q' := by omega
          apply hstop (by simp [Slice.length]; omega)
          unfold wiIgn; rw [← heq, ← hvv, hv129]
        have hmax : i.val + 1 ≤ Usize.max := by scalar_tac
        step as ⟨i1, hi1⟩
        omega
      · rw [if_neg hig]
        simp only [WP.spec_ok]
        by_contra hc
        have hiq : i.val < q' := by omega
        apply hig
        apply UScalar.eq_of_val_eq
        rw [wi_IGNORE_val, hvv]; exact hign i.val h1 hiq
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have : ¬ i.val < input.length := by
        intro h; apply hlt; apply (UScalar.lt_equiv i (Slice.len input)).mpr
        simpa [Slice.len, Slice.length] using h
      omega
  · exact ⟨le_rfl, hq⟩

/-- `decode_pad_len_a` with padding on a multiple of the block length. -/
theorem decode_pad_len_true_spec (bit len : Std.Usize) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hl : len.val ≤ Usize.max / 8) (hm : len.val % decLen bit.val = 0) :
    adapted.decode_pad_len_a bit true len ⦃ r => ∃ o : Std.Usize,
      r = core.result.Result.Ok o ∧ o.val = len.val / decLen bit.val * encLen bit.val ⦄ := by
  unfold adapted.decode_pad_len_a
  apply WP.spec_bind (decode_wrap_len_a_spec bit true len hb1 hb2 hl)
  rintro ⟨i, i1⟩ hpr
  simp only [ite_true] at hpr
  obtain ⟨h1, h2⟩ := hpr
  have : i = len := by
    apply UScalar.eq_of_val_eq; rw [h1]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hm)
  show WP.spec (if i = len then ok (core.result.Result.Ok i1) else _) _
  rw [if_pos this, WP.spec_ok]
  exact ⟨i1, rfl, h2⟩

theorem wi_getElem!_of_take {l t : List Nat} {n : Nat} (h : l.take n = t) {j : Nat}
    (hj : j < t.length) : l[j]! = t[j]! := by
  have hjn : j < n := by rw [← h] at hj; simp at hj; omega
  have : t[j]? = l[j]? := by rw [← h, List.getElem?_take]; simp [hjn]
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, this]

/-- The symbol-collecting loop of `decode_wrap_block_a`: it skips the separator and copies
the next `dec` characters. -/
theorem decode_wrap_block_loop_spec (vt : Std.Array Std.U8 256#usize) (T : Slice Std.U8)
    (d : Std.Usize) (dl : Nat) (hd : d.val = dl) (hdl1 : 1 ≤ dl) (hdl8 : dl ≤ 8)
    (sep blk : List Nat) (hsepI : ∀ c ∈ sep, wiIgn vt c) (hblkI : ∀ c ∈ blk, ¬ wiIgn vt c)
    (hbl : blk.length = dl)
    (hT1 : (vals T).take sep.length = sep) (hT2 : ((vals T).drop sep.length).take dl = blk) :
    ∀ (a : Std.Array Std.U8 8#usize) (a1 : Std.Array Std.Usize 8#usize) (i1 i2 : Std.Usize),
    i1.val ≤ dl → i2.val = (if i1.val = 0 then 0 else sep.length + i1.val) →
    (∀ j < i1.val, (a.val[j]!).val = blk[j]!) →
    adapted.decode_wrap_block_a_loop vt T d a a1 i1 i2 ⦃ res =>
      res.2.2.1.val = dl ∧ res.2.2.2.val = sep.length + dl ∧
      ∀ j < dl, (res.1.val[j]!).val = blk[j]! ⦄ := by
  intro a a1 i1 i2 hi1 hi2 ha
  have hTl : sep.length + dl ≤ T.length := by
    have h2 := congrArg List.length hT2
    rw [hbl, List.length_take, List.length_drop, vals_length] at h2; omega
  have hsepc : ∀ j < sep.length, wiIgn vt ((vals T)[j]!) := by
    intro j hj
    rw [wi_getElem!_of_take hT1 hj]
    exact hsepI _ (by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj]; simp)
  have hblkc : ∀ j < dl, (vals T)[sep.length + j]! = blk[j]! := by
    intro j hj
    rw [← wi_getElem!_of_take hT2 (by omega)]
    have hjl : sep.length + j < (vals T).length := by rw [vals_length]; omega
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  have hblkn : ∀ j < dl, ¬ wiIgn vt ((vals T)[sep.length + j]!) := by
    intro j hj
    rw [hblkc j hj]
    exact hblkI _ (by rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; simp)
  unfold adapted.decode_wrap_block_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Std.Array Std.U8 8#usize × Std.Array Std.Usize 8#usize × Std.Usize × Std.Usize) =>
      dl - q.2.2.1.val)
    (inv := fun q => q.2.2.1.val ≤ dl ∧
      q.2.2.2.val = (if q.2.2.1.val = 0 then 0 else sep.length + q.2.2.1.val) ∧
      ∀ j < q.2.2.1.val, (q.1.val[j]!).val = blk[j]!)
  · rintro ⟨a', a1', i1', i2'⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    unfold adapted.decode_wrap_block_a_loop.body
    dsimp only
    by_cases hlt : i1' < d
    · rw [if_pos hlt]
      have hlt' : i1'.val < dl := by
        have := (UScalar.lt_equiv i1' d).mp hlt; rw [← hd]; simpa using this
      apply WP.spec_bind (skip_ignore_spec vt T i2' (sep.length + i1'.val)
        (by split at h2 <;> omega) (by omega)
        (by
          intro j hj1 hj2
          split at h2
          · exact hsepc j (by omega)
          · omega)
        (fun _ => hblkn i1'.val hlt'))
      intro i3 hi3
      have hne : ¬ i3 = Slice.len T := by
        have hTlen : (Slice.len T).val = T.length := by simp [Slice.len, Slice.length]
        intro h; rw [h] at hi3; omega
      rw [if_neg hne]
      have hi18 : i1'.val < 8 := by omega
      step as ⟨a2, ha2⟩
      have hi3l : i3.val < T.val.length := by simp [Slice.length] at hTl; omega
      step as ⟨i5, hi5⟩
      step as ⟨a3, ha3⟩
      have hm1 : i1'.val + 1 ≤ Usize.max := by scalar_tac
      step as ⟨i6, hi6⟩
      have hm2 : i3.val + 1 ≤ Usize.max := by scalar_tac
      step as ⟨i7, hi7⟩
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [if_neg (by omega), hi7, hi3, hi6]; ring
      · intro j hj
        rw [ha3]
        have hjl : j < a'.val.length := by simp; omega
        by_cases hji : j = i1'.val
        · subst hji
          simp only [Std.Array.set_val_eq]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self hjl]
          simp only [Option.getD_some]
          rw [hi5, wi_vals_getElem T i3.val hi3l, hi3, hblkc _ hlt']
        · simp only [Std.Array.set_val_eq]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
            ← List.getElem!_eq_getElem?_getD]
          exact h3 j (by omega)
    · rw [if_neg hlt]
      simp only [WP.spec_ok]
      have heq : i1'.val = dl := by
        have : ¬ i1'.val < d.val := fun h => hlt ((UScalar.lt_equiv i1' d).mpr (by simpa using h))
        omega
      refine ⟨heq, ?_, fun j hj => h3 j (by omega)⟩
      rw [h2, if_neg (by omega), heq]
  · exact ⟨hi1, hi2, ha⟩

/-- `decode_wrap_block_a` on a separator followed by one block of the padded encoding. -/
theorem decode_wrap_block_spec (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (p : Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hOk : PadDecodeOk bit msb ctb vt alpha p)
    (sep : List Nat) (hsepI : ∀ c ∈ sep, wiIgn vt c)
    (y : List Nat) (hy : ∀ z ∈ y, z < 256)
    (hblkI : ∀ c ∈ encode bit.val msb alpha (some p) y, ¬ wiIgn vt c)
    (hbl : (encode bit.val msb alpha (some p) y).length = decLen bit.val)
    (T O : Slice Std.U8) (hT1 : (vals T).take sep.length = sep)
    (hT2 : ((vals T).drop sep.length).take (decLen bit.val) = encode bit.val msb alpha (some p) y)
    (hO : encLen bit.val ≤ O.length) :
    adapted.decode_wrap_block_a bit msb ctb vt true T O ⦃ res =>
      ∃ i n : Std.Usize, res.1 = core.result.Result.Ok (i, n) ∧
        i.val = sep.length + decLen bit.val ∧ n.val = y.length ∧ res.2.length = O.length ∧
        (vals res.2).take y.length = y ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdl1 := ew_decLen_pos bit.val hb1 hb2
  have hdl8 : decLen bit.val ≤ 8 := by
    have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by
      omega
    rcases this with h | h | h | h | h | h <;> simp [h]
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold adapted.decode_wrap_block_a
  step as ⟨d, hd⟩
  apply WP.spec_bind (decode_wrap_block_loop_spec vt T d (decLen bit.val) hd hdl1 hdl8 sep _
    hsepI hblkI hbl hT1 hT2 (Std.Array.repeat 8#usize 0#u8) (Std.Array.repeat 8#usize 0#usize)
    0#usize 0#usize (by simp) (by simp) (by simp))
  rintro ⟨a2, a3, i1, i2⟩ ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  apply WP.spec_bind (decode_pad_len_true_spec bit i1 hb1 hb2 (by rw [h1]; omega)
    (by rw [h1]; exact Nat.mod_self _))
  rintro r ⟨o, rfl, hov⟩
  have hov' : o.val = encLen bit.val := by
    rw [hov, h1, Nat.div_self (by omega), Nat.one_mul]
  erw [map_err_ok_eq]
  rw [bind_ok, branch_ok_eq, bind_ok]
  simp only
  have hi1l : i1.val ≤ (Std.Array.to_slice a2).length := by simp; omega
  step as ⟨s, hsv, hsl⟩
  have hoO : o.val ≤ O.length := by omega
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hvs : vals s = encode bit.val msb alpha (some p) y := by
    apply List.ext_getElem
    · rw [vals_length, hsl, h1, hbl]
    · intro j hj1 hj2
      have hj : j < decLen bit.val := by rw [vals_length, hsl, h1] at hj1; exact hj1
      have hj8 : j < a2.val.length := by simp; omega
      have := h3 j hj
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj8] at this
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj2] at this
      simp only [Option.getD_some] at this
      simp only [vals, List.getElem_map, hsv, Std.Array.val_to_slice, List.slice]
      simp only [List.drop_zero, Nat.sub_zero, List.getElem_take]
      exact this
  step with (hOk y hy s s1 hvs
    (by rw [hs1l, hsl, h1, hov', Nat.div_self (by omega), Nat.one_mul])
    (by rw [hsl, h1]; omega)) as ⟨r2, s2, n, hr2, hn, hpre⟩
  rw [hr2]
  erw [map_err_ok_eq]
  rw [bind_ok, branch_ok_eq, bind_ok]
  split
  case h_2 => rename_i hb; cases hb
  rename_i hc; cases hc
  rw [WP.spec_ok]
  have hyl2 : y.length ≤ (vals s2).length := by
    have := congrArg List.length hpre; simp at this; omega
  have hylO : y.length ≤ O.length := by
    have := encode_some_length bit.val hb1 hb2 msb alpha p y hy
    have h0 : y.length ≤ encLen bit.val := by
      by_contra hc
      have := this.2; rw [hbl] at this; unfold encodedLenPad ceilDiv at this
      have h2' : 2 ≤ (y.length + encLen bit.val - 1) / encLen bit.val :=
        (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
      have : 2 * decLen bit.val ≤ (y.length + encLen bit.val - 1) / encLen bit.val * decLen bit.val :=
        Nat.mul_le_mul_right _ h2'
      omega
    omega
  refine ⟨i2, _, rfl, by rw [h2], hn, ?_, ?_⟩
  · have := hback s2; simp [Slice.length] at this ⊢; rw [this]; simp
  · have e : vals (back s2) = (vals O).setSlice! 0 (vals s2) := by
      unfold vals; rw [hback]; simp [List.map_setSlice!]
    rw [e]
    have := take_setSlice_le (vals O) (vals s2) 0 y.length (by rw [vals_length]; omega) hyl2
    rw [Nat.zero_add] at this
    rw [this, hpre]; simp

end DataEncodingProofs
