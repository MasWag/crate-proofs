/-
  Adapted profile: the padded decoder stops at an ignored character that follows whole blocks
  (`PadDecodeStop`). The first attempt on the whole input fails at the ignored character; the
  padding check of the block that starts there either fails or returns a length whose decoding
  fails at the same character. Both paths return `Err` with `read`/`written` at the end of the
  whole blocks.
-/
import Proofs.DecodePadImpl
import Proofs.DecodeIgnore
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

theorem dm_getElem!_take (l : List Nat) (m j : Nat) (hj : j < m) : (l.take m)[j]! = l[j]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, hj]

/-- The block loop of `decode_mut_a` on `encode none y ++ L`, where `L` holds at least one
block and its first block has an invalid digit at `k`. -/
theorem dm_decode_mut_loop_err (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (y L : List Nat) (hy : ∀ z ∈ y, z < 256) (n : Nat) (hyl : y.length = encLen bit.val * n)
    (N : Nat) (hnN : n + 1 ≤ N) (hLl : decLen bit.val ≤ L.length) (k : Nat) (hk : k < decLen bit.val)
    (hLvalid : ∀ j < k, (vt.val[L[j]!]!).val < 2 ^ bit.val)
    (hLbad : 2 ^ bit.val ≤ (vt.val[L[k]!]!).val)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none y ++ L)
    (hinl : input.length = decLen bit.val * N)
    (e d n2 : Std.Usize) (he : e.val = encLen bit.val) (hd : d.val = decLen bit.val)
    (hn2 : n2.val = N) (ho : output.length = encLen bit.val * N) :
    ∀ (r : core.ops.range.Range Std.Usize) (out : Slice Std.U8),
    r.end = n2 → r.start.val ≤ n → out.length = output.length →
    (vals out).take (encLen bit.val * r.start.val) = y.take (encLen bit.val * r.start.val) →
    adapted.decode_mut_a_loop r bit msb vt input out e d n2 ⦃ res =>
      (∃ ev : Std.Usize, res.1 = core.result.Result.Err ev ∧ ev.val = decLen bit.val * n + k) ∧
      res.2.length = output.length ∧ (vals res.2).take (encLen bit.val * n) = y ⦄ := by
  intro r out hre hrs hol hpre
  have hsz := block_sizes bit.val hb1 hb2
  have hey : (encode bit.val msb alpha none y).length = decLen bit.val * n := by
    rw [encode_none_length bit.val hb1 hb2 msb alpha y hy, hyl, encodedLenBase, ← Nat.mul_assoc, hsz.1,
      Nat.mul_assoc, ceilDiv_mul _ _ hb1]
  unfold adapted.decode_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Slice Std.U8) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end = n2 ∧ p.1.start.val ≤ n ∧ p.2.length = output.length ∧
      (vals p.2).take (encLen bit.val * p.1.start.val) = y.take (encLen bit.val * p.1.start.val))
  · rintro ⟨r', out'⟩ ⟨he', hs', hl', hp'⟩
    simp only at he' hs' hl' hp'
    unfold adapted.decode_mut_a_loop.body
    have hlt : r'.start.val < r'.end.val := by rw [he', hn2]; omega
    have hmax : r'.start.val < Usize.max := by scalar_tac
    step as ⟨o, r1, ho1⟩
    simp only [hlt, ite_true] at ho1
    obtain ⟨rfl, hr1⟩ := ho1
    have hre1 : r1.end = r'.end := by assumption
    simp only
    have hxi : encLen bit.val * (r'.start.val + 1) ≤ output.length := by
      rw [ho]; exact Nat.mul_le_mul_left _ (by omega)
    have hdi : decLen bit.val * (r'.start.val + 1) ≤ input.length := by
      rw [hinl]; exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hxi hdi
    apply WP.spec_bind (chunk_a_spec input d r'.start (by rw [hd]; exact hdi)); intro sIn hsIn
    step with (chunk_mut_a_spec out' e r'.start (by rw [he, hl']; exact hxi)) as ⟨sOut, back, hsl, hback⟩
    have hvIn0 : vals sIn = ((encode bit.val msb alpha none y ++ L).drop (decLen bit.val * r'.start.val)).take
        (decLen bit.val) := by
      rw [vals_chunk input sIn _ _ hsIn, hin, hd]
    by_cases hsn : r'.start.val < n
    · -- a full block of `y`
      set blk := (y.drop (encLen bit.val * r'.start.val)).take (encLen bit.val) with hblk
      have hyi : encLen bit.val * (r'.start.val + 1) ≤ y.length := by
        rw [hyl]; exact Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hyi
      have hblkl : blk.length = encLen bit.val := by rw [hblk]; simp; omega
      have hvIn : vals sIn = encodeBlock bit.val msb alpha blk := by
        rw [hvIn0, List.drop_append_of_le_length (by rw [hey]; exact Nat.mul_le_mul_left _ (by omega)),
          List.take_append_of_le_length (by
            rw [List.length_drop, hey]
            have := Nat.mul_le_mul_left (decLen bit.val) (show r'.start.val + 1 ≤ n by omega)
            rw [Nat.mul_add, Nat.mul_one] at this; omega),
          encode_none_drop bit.val hb1 hb2 msb alpha y hy _ (by omega),
          encode_none_take_block bit.val hb1 hb2 msb alpha _
            (fun z hz => hy z (List.mem_of_mem_drop hz)) (by simp; omega)]
      have hdb := decode_block_spec bit msb vt alpha hb1 hb2 hval blk
        (fun z hz => hy z (List.mem_of_mem_drop (List.mem_of_mem_take hz))) (by omega) sIn sOut hvIn
        (by rw [hsl, he, hblkl])
      step with hdb as ⟨r2, s2, h2ok, hs2⟩
      rw [h2ok]
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      simp only [WP.spec_ok]
      have hs2l : (vals s2).length = encLen bit.val := by rw [hs2, hblkl]
      refine ⟨by rw [hre1]; exact he', by omega, ?_, ?_, by rw [hre1]; omega⟩
      · rw [hback]; simp [Slice.setSlice!, Slice.length]; simpa [Slice.length] using hl'
      · rw [hback, vals_setSlice, hr1, he]
        have key := take_setSlice (vals out') (vals s2) (encLen bit.val * r'.start.val)
          (by rw [hs2l, vals_length, hl', ho]
              have := Nat.mul_le_mul_left (encLen bit.val) (show r'.start.val + 1 ≤ N by omega)
              rw [Nat.mul_add, Nat.mul_one] at this; omega)
        rw [hs2l] at key
        rw [Nat.mul_add, Nat.mul_one, key, hp', hs2, ← List.take_add]
    · -- the first block of `L`, which fails at `k`
      have hsn' : r'.start.val = n := by omega
      have hvIn : vals sIn = L.take (decLen bit.val) := by
        rw [hvIn0, hsn', ← hey, List.drop_left]
      have hsInl : sIn.length = decLen bit.val := by
        rw [← vals_length, hvIn, List.length_take]; omega
      have hdb := decode_block_err_spec bit msb vt hb1 hb2 sIn sOut hsInl (by rw [hsl, he]) k
        (by omega)
        (by intro j hj; unfold digitAt; rw [vals_getElem!, hvIn, dm_getElem!_take _ _ _ (by omega)]
            exact hLvalid j hj)
        (by unfold digitAt; rw [vals_getElem!, hvIn, dm_getElem!_take _ _ _ hk]; exact hLbad)
      step with hdb as ⟨r2, s2, ev, hev, hevv, hs2⟩
      rw [hev]
      erw [map_err_err_eq]
      have hdmx : d.val * r'.start.val + ev.val ≤ Usize.max := by
        have : input.length ≤ Usize.max := by have := input.property; simpa [Slice.length] using this
        rw [hd, hsn', hevv]
        have := Nat.mul_le_mul_left (decLen bit.val) hnN
        rw [Nat.mul_add, Nat.mul_one] at this
        omega
      step with (mut_closure_spec d r'.start ev hdmx) as ⟨q2, hq2⟩
      rw [branch_err_eq, bind_ok]
      split
      · rename_i h; cases h
      rename_i r4 h
      cases h
      rw [from_residual_err_eq, bind_ok, WP.spec_ok]
      refine ⟨⟨q2, rfl, ?_⟩, ?_, ?_⟩
      · rw [hq2, hd, hsn', hevv]
      · rw [hback]; simp [Slice.setSlice!, Slice.length]; simpa [Slice.length] using hl'
      · rw [hsn'] at hp'
        rw [hback, vals_setSlice, he, hsn', take_setSlice_prefix _ _ _ (by
            rw [vals_length, hl', ho]; exact Nat.mul_le_mul_left _ (by omega)), hp',
            List.take_of_length_le (by rw [hyl])]
  · exact ⟨hre, hrs, hol, hpre⟩

/-- `decode_mut_a` on `encode none y ++ L` (whole blocks) fails at the invalid digit of the
first block of `L`. -/
theorem dm_decode_mut_a_err (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (y L : List Nat) (hy : ∀ z ∈ y, z < 256) (n : Nat) (hyl : y.length = encLen bit.val * n)
    (N : Nat) (hnN : n + 1 ≤ N) (hLl : decLen bit.val ≤ L.length) (k : Nat) (hk : k < decLen bit.val)
    (hLvalid : ∀ j < k, (vt.val[L[j]!]!).val < 2 ^ bit.val)
    (hLbad : 2 ^ bit.val ≤ (vt.val[L[k]!]!).val)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none y ++ L)
    (hinl : input.length = decLen bit.val * N)
    (ho : output.length = encLen bit.val * N) (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_mut_a bit msb vt input output ⦃ res =>
      (∃ ev : Std.Usize, res.1 = core.result.Result.Err ev ∧ ev.val = decLen bit.val * n + k) ∧
      res.2.length = output.length ∧ (vals res.2).take (encLen bit.val * n) = y ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hmx : input.length ≤ Usize.max := by scalar_tac
  have hmo : 8 * output.len.val + 8 ≤ Usize.max := by
    rw [holv, ho]
    have h1 : 8 * (encLen bit.val * N) = bit.val * (decLen bit.val * N) := by
      rw [← Nat.mul_assoc, hsz.1, Nat.mul_assoc]
    have := Nat.div_mul_le_self Usize.max 8
    have h6 : bit.val * input.length ≤ 6 * input.length := Nat.mul_le_mul_right _ hb2
    have hU : 64 ≤ Usize.max := by scalar_tac
    rw [h1, ← hinl]; omega
  unfold adapted.decode_mut_a
  step as ⟨i2, hi2⟩
  have hieq : input.len = i2 := by
    apply UScalar.eq_of_val_eq; rw [hi2, hilv, holv, hinl, ho, ← Nat.mul_assoc, hsz.1, Nat.mul_assoc,
      ceilDiv_mul _ _ hb1]
  simp only [hieq, massert, decide_true, ite_true, bind_ok]
  step as ⟨i3, i3_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨i6, i6_post⟩
  have hn2 : i6.val = N := by
    rw [i6_post, show i2.val = input.length by rw [← hieq, hilv], i4_post, hinl,
      Nat.mul_div_cancel_left _ (by have := hsz.1; omega)]
  exact dm_decode_mut_loop_err bit msb vt alpha hb1 hb2 hval y L hy n hyl N hnN hLl k hk hLvalid hLbad
    input output hin hinl i3 i4 i6 i3_post i4_post hn2 ho { start := 0#usize, «end» := i6 } output rfl
    (by simp) rfl (by simp)

/-- `decode_base_mut_a` on `encode none y ++ L` (whole blocks) fails with the partial result
recording the `n` decoded blocks. -/
theorem dm_decode_base_mut_a_err (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (y L : List Nat) (hy : ∀ z ∈ y, z < 256) (n : Nat) (hyl : y.length = encLen bit.val * n)
    (N : Nat) (hnN : n + 1 ≤ N) (hLl : decLen bit.val ≤ L.length) (k : Nat) (hk : k < decLen bit.val)
    (hLvalid : ∀ j < k, (vt.val[L[j]!]!).val < 2 ^ bit.val)
    (hLbad : 2 ^ bit.val ≤ (vt.val[L[k]!]!).val)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none y ++ L)
    (hinl : input.length = decLen bit.val * N)
    (ho : output.length = encLen bit.val * N) (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_base_mut_a bit msb ctb vt input output ⦃ res =>
      (∃ dp : DecodePartial, res.1 = core.result.Result.Err dp ∧
        dp.read.val = decLen bit.val * n ∧ dp.written.val = encLen bit.val * n) ∧
      res.2.length = output.length ∧ (vals res.2).take (encLen bit.val * n) = y ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hdpos : 0 < decLen bit.val := (decLen_pos bit.val hb1 hb2).1
  unfold adapted.decode_base_mut_a
  step with (decode_base_len_ok bit input.len hb1 hb2 (encLen bit.val * N)
    (by rw [hilv, hinl, encodedLenBase, ← Nat.mul_assoc, hsz.1, Nat.mul_assoc, ceilDiv_mul _ _ hb1])
    (by rw [hilv]; exact hl)) as ⟨r, o, hr, ho'⟩
  subst hr
  simp only [adapted.ok_eq_a, bind_ok]
  have hoe : o = output.len := by apply UScalar.eq_of_val_eq; rw [ho', holv, ho]
  simp only [hoe, decide_true, massert, ite_true, bind_ok]
  step with (dm_decode_mut_a_err bit msb vt alpha hb1 hb2 hval y L hy n hyl N hnN hLl k hk hLvalid hLbad
    input output hin hinl ho hl) as ⟨r1, out1, ev, hev, hevv, h2, h3⟩
  rw [hev]
  erw [map_err_err_eq]
  have hpos : ev.val ≤ Usize.max := by scalar_tac
  step with (base_closure_1_spec bit ev hb1 hb2 hpos) as ⟨dp, hdp1, hdp2⟩
  rw [branch_err_eq, bind_ok]
  simp only [from_residual_err_eq, bind_ok, WP.spec_ok]
  have hq : ev.val / decLen bit.val = n := by
    rw [hevv, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hk, Nat.add_zero]
  refine ⟨⟨_, rfl, ?_, ?_⟩, h2, h3⟩
  · rw [hdp1, hq, Nat.mul_comm]
  · rw [hdp2, hq, Nat.mul_comm]

/-- The padding-count loop returns a count at most the block length. -/
theorem dm_check_pad_loop (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8) :
    ∀ i : Std.Usize, i.val ≤ input.length →
    adapted.check_pad_a_loop vt input i ⦃ c => c.val ≤ input.length ⦄ := by
  intro i hi
  unfold adapted.check_pad_a_loop
  apply loop.spec_decr_nat (measure := fun (c : Std.Usize) => input.length - c.val)
    (inv := fun c => c.val ≤ input.length)
  · intro c hc
    unfold adapted.check_pad_a_loop.body
    have hlv : (Slice.len input).val = input.length := by simp [Slice.len, Slice.length]
    by_cases hcl : c < Slice.len input
    · simp only [hcl, ite_true]
      have hcv : c.val < input.length := by have : c.val < (Slice.len input).val := hcl; omega
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = input.length - 1 - c.val := by rw [hi4, hi3, hlv]
      have hidx : i4.val < input.val.length := by
        rw [hi4v]; simp only [Slice.length] at hcv ⊢; omega
      step as ⟨i5, hi5⟩
      simp only [lift, bind_ok]
      have hcast : (UScalar.cast UScalarTy.Usize i5).val = i5.val := by
        have := i5.hBounds
        simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by simp at this; omega : i5.val < 2 ^ 32))]
      have hvl : (UScalar.cast UScalarTy.Usize i5).val < vt.length := by
        rw [hcast]; have := i5.hBounds; simp [Std.Array.length] at this ⊢; omega
      step as ⟨i7, hi7⟩
      split
      · have hmx : c.val < Usize.max := by scalar_tac
        step as ⟨c1, hc1⟩
        exact ⟨by omega, by omega⟩
      · simp only [WP.spec_ok]; exact hc
    · simp only [hcl, ite_false, ↓reduceIte, WP.spec_ok]
      exact hc
  · exact hi

/-- `check_pad_a` either fails or returns a nonzero valid unpadded length. -/
theorem dm_check_pad_a (bit : Std.Usize) (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (hil : input.length = decLen bit.val) :
    adapted.check_pad_a bit vt input ⦃ r =>
      (∃ e : Std.Usize, r = core.result.Result.Err e ∧ e.val ≤ input.length) ∨
      (∃ q : Std.Usize, r = core.result.Result.Ok q ∧ 0 < q.val ∧ q.val ≤ input.length ∧
        bit.val * q.val % 8 < bit.val) ⦄ := by
  have hlv : (Slice.len input).val = input.length := by simp [Slice.len, Slice.length]
  have hd8 : decLen bit.val ≤ 8 := (decLen_pos bit.val hb1 hb2).2
  unfold adapted.check_pad_a
  step as ⟨i1, hi1⟩
  have hieq : Slice.len input = i1 := by apply UScalar.eq_of_val_eq; rw [hlv, hi1, hil]
  simp only [hieq, massert, decide_true, ite_true, bind_ok]
  apply WP.spec_bind (dm_check_pad_loop vt input 0#usize (by simp)); intro c hc
  rw [← hieq]
  step as ⟨i4, hi4⟩
  have hi4v : i4.val = input.length - c.val := by rw [hi4, hlv]
  by_cases hpos : i4 > 0#usize
  · simp only [hpos, ite_true]
    have hp' : 0 < i4.val := by scalar_tac
    have hmx : bit.val * i4.val ≤ Usize.max := by
      have hU : 64 ≤ Usize.max := by scalar_tac
      have : i4.val ≤ 8 := by omega
      have := Nat.mul_le_mul hb2 this
      omega
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    by_cases hlt : i6 < bit
    · simp only [hlt, ite_true, WP.spec_ok]
      have : i6.val < bit.val := by scalar_tac
      exact Or.inr ⟨i4, rfl, hp', by omega, by rw [hi6, hi5] at this; exact this⟩
    · simp only [hlt, ite_false, ↓reduceIte, WP.spec_ok]
      exact Or.inl ⟨i4, rfl, by omega⟩
  · simp only [hpos, ite_false, ↓reduceIte, WP.spec_ok]
    exact Or.inl ⟨i4, rfl, by omega⟩

/-- A valid unpadded length of at most one block is the encoded length of its byte count. -/
theorem dm_valid_len (b q : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (hq : q ≤ decLen b)
    (hv : b * q % 8 < b) : encodedLenBase b (b * q / 8) = q ∧ b * q / 8 ≤ encLen b := by
  have hd8 : decLen b ≤ 8 := (decLen_pos b hb1 hb2).2
  have hq8 : q ≤ 8 := by omega
  clear hd8
  interval_cases b <;> interval_cases q <;> revert hq hv <;> decide

theorem dm_mut_closure_1_spec (d i e : Std.Usize) (h : d.val * i.val + e.val ≤ Usize.max) :
    adapted.decode_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once (d, i) e
      ⦃ r => r.val = d.val * i.val + e.val ⦄ := by
  unfold adapted.decode_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
  have : d.val * i.val ≤ Usize.max := by omega
  step*

theorem dm_base_closure_1_spec (bit pos : Std.Usize) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (h : pos.val ≤ Usize.max) :
    adapted.decode_base_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
      bit pos ⦃ dp => dp.read.val = pos.val / decLen bit.val * decLen bit.val ∧
        dp.written.val = pos.val / decLen bit.val * encLen bit.val ∧ dp.error.position = pos ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdpos : 0 < decLen bit.val := (decLen_pos bit.val hb1 hb2).1
  unfold adapted.decode_base_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
  unfold adapted.decode_base_mut_a.closure.Insts.CoreOpsFunctionFnPairUsizeDecodeKindDecodePartial.call
  step as ⟨d1, hd1⟩
  step as ⟨q1, hq1⟩
  have h1 : q1.val * d1.val ≤ Usize.max := by
    rw [hq1]; exact le_trans (Nat.div_mul_le_self _ _) h
  step as ⟨q2, hq2⟩
  step as ⟨q3, hq3⟩
  step as ⟨e4, he4⟩
  have h2 : q3.val * e4.val ≤ Usize.max := by
    rw [hq3, he4]
    have : pos.val / d1.val * encLen bit.val ≤ pos.val / d1.val * decLen bit.val :=
      Nat.mul_le_mul_left _ (by
        have := hsz.1
        have : bit.val * decLen bit.val ≤ 6 * decLen bit.val := Nat.mul_le_mul_right _ hb2
        omega)
    rw [hd1] at this ⊢; exact le_trans this (le_trans (Nat.div_mul_le_self _ _) h)
  step as ⟨q5, hq5⟩
  refine ⟨by rw [hq2, hq1, hd1], ?_⟩
  first
    | exact ⟨by rw [hq5, hq3, hd1, he4], rfl⟩
    | exact (by rw [hq5, hq3, hd1, he4])

theorem dm_pad_closure_spec (a b t : Std.Usize) (h : a.val + t.val ≤ Usize.max) :
    adapted.decode_pad_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
      (a, b) t ⦃ dp => dp.read = a ∧ dp.written = b ⦄ := by
  unfold adapted.decode_pad_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
  step as ⟨i2, hi2⟩
  all_goals exact ⟨rfl, rfl⟩

theorem dm_pad_closure_1_spec (a b : Std.Usize) (dp : DecodePartial) (hr : dp.read.val = 0)
    (hw : dp.written.val = 0) (h : a.val + dp.error.position.val ≤ Usize.max) :
    adapted.decode_pad_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleDecodePartialDecodePartial.call_once
      (a, b) dp ⦃ r => r.read = a ∧ r.written = b ⦄ := by
  have h1 : dp.read = 0#usize := by apply UScalar.eq_of_val_eq; rw [hr]; rfl
  have h2 : dp.written = 0#usize := by apply UScalar.eq_of_val_eq; rw [hw]; rfl
  unfold adapted.decode_pad_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleDecodePartialDecodePartial.call_once
  simp only [h1, h2, massert, ite_true, bind_ok]
  step as ⟨i2, hi2⟩
  all_goals exact ⟨rfl, rfl⟩

/-- The block decoder on a short block (fewer symbols than a full block) whose first digit is
invalid. -/
theorem dm_decode_block_err_short (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (input output : Slice Std.U8) (r : Nat)
    (hr : r < encLen bit.val) (hil : input.length = encodedLenBase bit.val r)
    (hol : output.length = r) (hpos : 0 < input.length)
    (hbad : 2 ^ bit.val ≤ digitAt vt input 0) :
    adapted.decode_block_a bit msb vt input output ⦃ res =>
      (∃ e : Std.Usize, res.1 = core.result.Result.Err e ∧ e.val = 0) ∧ res.2 = output ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hmx : 64 ≤ Usize.max := by scalar_tac
  have htl := tail_ceil_lt bit.val r hb1 hb2 hr
  have holv : output.len.val = r := by simp [Slice.len, Slice.length] at hol ⊢; exact hol
  have hilv : input.len.val = encodedLenBase bit.val r := by
    simp [Slice.len, Slice.length] at hil ⊢; exact hil
  unfold adapted.decode_block_a
  step as ⟨i1, hi1⟩
  have h1 : Slice.len output ≤ i1 := by
    have : (Slice.len output).val ≤ i1.val := by rw [holv, hi1]; omega
    scalar_tac
  simp only [h1, massert, decide_true, ite_true, bind_ok]
  step as ⟨i4, hi4⟩
  have h2 : Slice.len input = i4 := by
    apply UScalar.eq_of_val_eq; rw [hilv, hi4, holv]; rfl
  simp only [h2, massert, decide_true, ite_true, bind_ok]
  rw [← h2]
  have hdd : input.length ≤ decLen bit.val := by rw [hil]; unfold encodedLenBase; omega
  exact decode_block_acc_loop_err bit msb vt input output hb1 hb2 hdd 0 hpos
    (fun j hj => absurd hj (Nat.not_lt_zero _)) hbad
    { start := 0#usize, «end» := Slice.len input } 0#u64 (by simp [Slice.len, Slice.length]) (by simp)

/-- `decode_mut_a` on a short block whose first digit is invalid fails at position 0. -/
theorem dm_decode_mut_a_short_err (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (input output : Slice Std.U8) (r : Nat)
    (hr : r < encLen bit.val) (hil : input.length = encodedLenBase bit.val r)
    (hol : output.length = r) (hpos : 0 < input.length)
    (hbad : 2 ^ bit.val ≤ digitAt vt input 0) :
    adapted.decode_mut_a bit msb vt input output ⦃ res =>
      ∃ ev : Std.Usize, res.1 = core.result.Result.Err ev ∧ ev.val = 0 ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have htl := tail_ceil_lt bit.val r hb1 hb2 hr
  have hU : 64 ≤ Usize.max := by scalar_tac
  have holv : output.len.val = r := by simp [Slice.len, Slice.length] at hol ⊢; exact hol
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hl8 : 8 * output.len.val + 8 ≤ Usize.max := by rw [holv]; omega
  have hdpos : 0 < decLen bit.val := (decLen_pos bit.val hb1 hb2).1
  unfold adapted.decode_mut_a
  step as ⟨i2, hi2⟩
  have hieq : input.len = i2 := by
    apply UScalar.eq_of_val_eq; rw [hi2, hilv, holv, hil]; rfl
  simp only [hieq, massert, decide_true, ite_true, bind_ok]
  step as ⟨i3, i3_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨i6, i6_post⟩
  have hn2 : i6.val = 0 := by
    rw [i6_post, show i2.val = input.length by rw [← hieq, hilv], i4_post, hil]
    exact Nat.div_eq_of_lt htl
  unfold adapted.decode_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Slice Std.U8) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.start.val = 0 ∧ p.1.end = i6 ∧ p.2 = output)
  · rintro ⟨r', out'⟩ ⟨hs', he', ho'⟩
    simp only at hs' he' ho'
    subst ho'
    unfold adapted.decode_mut_a_loop.body
    have hlt : ¬ r'.start.val < r'.end.val := by rw [he', hn2]; omega
    have hmax : r'.start.val ≤ Usize.max := by scalar_tac
    step as ⟨o, r1, ho1⟩
    simp only [hlt, ite_false] at ho1
    obtain ⟨rfl, hr1⟩ := ho1
    simp only
    step as ⟨j3, hj3⟩
    have hj3v : j3.val = 0 := by rw [hj3, hn2]; simp
    step as ⟨sIn, hsIn, hsInl⟩
    step as ⟨j4, hj4⟩
    have hj4v : j4.val = 0 := by rw [hj4, hn2]; simp
    step as ⟨sOut, back, hsOut, hsOutl, hback⟩
    have hsIn' : sIn.val = input.val := by rw [hsIn, hj3v]; simp
    have hsInl' : sIn.length = input.length := by simp [Slice.length, hsIn']
    have hsOutl' : sOut.length = r := by rw [hsOutl, hj4v, Nat.sub_zero, hol]
    have hdb := dm_decode_block_err_short bit msb vt hb1 hb2 sIn sOut r hr (by rw [hsInl', hil])
      hsOutl' (by rw [hsInl']; exact hpos) (by unfold digitAt at hbad ⊢; rw [hsIn']; exact hbad)
    step with hdb as ⟨r2, s2, ev, hev, hevv, hs2⟩
    rw [hev]
    erw [map_err_err_eq]
    have hcm : i4.val * i6.val + ev.val ≤ Usize.max := by rw [hn2, hevv]; simp
    step with (dm_mut_closure_1_spec i4 i6 ev hcm) as ⟨q2, hq2⟩
    exact ⟨q2, rfl, by rw [hq2, hn2, hevv]; simp⟩
  · exact ⟨by simp, rfl, rfl⟩

/-- `decode_base_mut_a` on at most one block (of a valid length) whose first digit is invalid
fails at position 0 with nothing read or written. -/
theorem dm_decode_base_mut_a_first_bad (bit : Std.Usize) (msb ctb : Bool)
    (vt : Std.Array Std.U8 256#usize) (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (input output : Slice Std.U8) (r : Nat) (hr : r ≤ encLen bit.val)
    (hil : input.length = encodedLenBase bit.val r) (hol : output.length = r)
    (hpos : 0 < input.length) (hbad : 2 ^ bit.val ≤ digitAt vt input 0) :
    adapted.decode_base_mut_a bit msb ctb vt input output ⦃ res =>
      ∃ dp : DecodePartial, res.1 = core.result.Result.Err dp ∧ dp.read.val = 0 ∧
        dp.written.val = 0 ∧ dp.error.position.val = 0 ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdl8 := decLen_pos bit.val hb1 hb2
  have hU : 64 ≤ Usize.max := by scalar_tac
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hdd : input.length ≤ decLen bit.val := by
    rcases Nat.lt_or_ge r (encLen bit.val) with h | h
    · have := tail_ceil_lt bit.val r hb1 hb2 h; rw [hil]; unfold encodedLenBase; omega
    · have hre : r = encLen bit.val := by omega
      rw [hil, hre, encodedLenBase, hsz.1, ceilDiv_mul _ _ hb1]
  have hl : input.length ≤ Usize.max / 8 := by omega
  unfold adapted.decode_base_mut_a
  step with (decode_base_len_ok bit input.len hb1 hb2 r (by rw [hilv, hil]) (by rw [hilv]; exact hl))
    as ⟨rr, o, hrr, ho'⟩
  subst hrr
  simp only [adapted.ok_eq_a, bind_ok]
  have hoe : o = output.len := by apply UScalar.eq_of_val_eq; rw [ho', holv, hol]
  simp only [hoe, decide_true, massert, ite_true, bind_ok]
  have hdm : adapted.decode_mut_a bit msb vt input output ⦃ res =>
      ∃ ev : Std.Usize, res.1 = core.result.Result.Err ev ∧ ev.val = 0 ⦄ := by
    rcases Nat.lt_or_ge r (encLen bit.val) with h | h
    · exact dm_decode_mut_a_short_err bit msb vt hb1 hb2 input output r h hil hol hpos hbad
    · have hre : r = encLen bit.val := by omega
      have hild : input.length = decLen bit.val := by
        rw [hil, hre, encodedLenBase, hsz.1, ceilDiv_mul _ _ hb1]
      have hen : encode bit.val msb alpha none [] = [] := by
        have := encode_none_length bit.val hb1 hb2 msb alpha [] (by simp)
        simp only [List.length_nil, encodedLenBase, Nat.mul_zero, ceilDiv] at this
        apply List.eq_nil_of_length_eq_zero; rw [this]; exact Nat.div_eq_of_lt (by omega)
      apply WP.spec_mono (decode_mut_a_err_spec bit msb vt alpha hb1 hb2 hval [] (vals input) (by simp) 0
        (by simp) (by rw [vals_length, hild]) 0 hdl8.1 (fun j hj => absurd hj (Nat.not_lt_zero _))
        (by unfold digitAt at hbad; rw [← vals_getElem!]; exact hbad) input output (by rw [hen]; simp)
        (by rw [hol, hre]; simp) (by exact hl))
      intro res hres
      obtain ⟨⟨ev, h1, h2⟩, _, _⟩ := hres
      exact ⟨ev, h1, by rw [h2]; simp⟩
  step with hdm as ⟨r1, out1, ev, hev, hevv⟩
  rw [hev]
  erw [map_err_err_eq]
  have hpv : ev.val ≤ Usize.max := by scalar_tac
  step with (dm_base_closure_1_spec bit ev hb1 hb2 hpv) as ⟨dp, hdp1, hdp2, hdp3⟩
  rw [branch_err_eq, bind_ok]
  simp only [from_residual_err_eq, bind_ok, WP.spec_ok]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · rw [hdp1, hevv]; simp
  · rw [hdp2, hevv]; simp
  · rw [hdp3, hevv]

/-- The loop of `decode_pad_mut_a` on whole blocks `y` followed by an ignored character `c`:
its first iteration returns `Err` with `read`/`written` at the end of `y`, which it has decoded. -/
theorem dm_pad_stop_loop (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (y : List Nat) (hy : ∀ z ∈ y, z < 256) (n : Nat) (hyl : y.length = encLen bit.val * n)
    (c : Nat) (rest : List Nat) (hc : (vt.val[c]!).val = 129)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none y ++ c :: rest)
    (N : Nat) (hinl : input.length = decLen bit.val * N) (hnN : n + 1 ≤ N)
    (ho : output.length = encLen bit.val * N) (hl : input.length ≤ Usize.max / 8)
    (e d : Std.Usize) (he : e.val = encLen bit.val) (hd : d.val = decLen bit.val) :
    ∀ (out : Slice Std.U8) (ip op oe : Std.Usize),
    ip.val = 0 → op.val = 0 → oe.val = output.length → out.length = output.length →
    adapted.decode_pad_mut_a_loop bit msb ctb vt input out e d ip op oe ⦃ res =>
      ∃ part : DecodePartial, res.1 = core.result.Result.Err part ∧
        part.read.val = decLen bit.val * n ∧ part.written.val = encLen bit.val * n ∧
        (vals res.2).take (encLen bit.val * n) = y ⦄ := by
  intro out ip op oe hip hop hoe0 hout
  have hsz := block_sizes bit.val hb1 hb2
  have hdl8 := decLen_pos bit.val hb1 hb2
  have h64 : 2 ^ bit.val ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2; simpa using this
  have hey : (encode bit.val msb alpha none y).length = decLen bit.val * n := by
    rw [encode_none_length bit.val hb1 hb2 msb alpha y hy, hyl, encodedLenBase, ← Nat.mul_assoc, hsz.1,
      Nat.mul_assoc, ceilDiv_mul _ _ hb1]
  have hdN := Nat.mul_le_mul_left (decLen bit.val) hnN
  rw [Nat.mul_add, Nat.mul_one] at hdN
  have heN := Nat.mul_le_mul_left (encLen bit.val) hnN
  rw [Nat.mul_add, Nat.mul_one] at heN
  have hLl : decLen bit.val ≤ (c :: rest).length := by
    have := vals_length input
    rw [hin, List.length_append, hey, hinl] at this
    omega
  unfold adapted.decode_pad_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice Std.U8 × Std.Usize × Std.Usize × Std.Usize) => input.length - q.2.1.val)
    (inv := fun q => q.2.1.val = 0 ∧ q.2.2.1.val = 0 ∧ q.2.2.2.val = output.length ∧
        q.1.length = output.length)
  · rintro ⟨out', ip', op', oe'⟩ ⟨h0, h1, h2, h3⟩
    simp only at h0 h1 h2 h3
    unfold adapted.decode_pad_mut_a_loop.body
    simp only []
    have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
    have hlmax : input.length ≤ Usize.max := by have := input.property; simpa [Slice.length] using this
    have hlt : ip' < input.len := by
      have : ip'.val < input.len.val := by rw [h0, hilv]; omega
      exact this
    have hma : (decide (ip' < input.len) || decide (ip' = input.len)) = true := by simp [hlt]
    rw [hma]; simp only [massert, ite_true, bind_ok]
    rw [if_pos hlt]
    step as ⟨sIn, hsIn, hsInl⟩
    have hvsIn : vals sIn = vals input := by unfold vals; rw [hsIn, h0]; simp
    have hoe : oe'.val ≤ out'.length := by omega
    step as ⟨sOut, back, hsOut, hsOutl, hback⟩
    have hsOutl' : sOut.length = output.length := by rw [hsOutl, h1, h2]; simp
    have hdb := dm_decode_base_mut_a_err bit msb ctb vt alpha hb1 hb2 hval y (c :: rest) hy n hyl N hnN
      hLl 0 hdl8.1 (fun j hj => absurd hj (Nat.not_lt_zero _))
      (by simp only [List.getElem!_cons_zero]; omega) sIn sOut (by rw [hvsIn, hin])
      (by rw [hsInl, h0]; simpa using hinl) (by rw [hsOutl', ho]) (by rw [hsInl, h0]; simpa using hl)
    step with hdb as ⟨rr, s2, dp, hdp, hread, hwritten, hs2l, hs2take⟩
    rw [hdp]
    split
    · contradiction
    rename_i dp' hdp'
    cases hdp'
    have hs2l' : (vals s2).length = (vals out').length := by
      rw [vals_length, vals_length, hs2l, hsOutl', h3]
    have hv2 : vals (back s2) = vals s2 := by
      have e1 : vals (back s2) = (vals out').setSlice! 0 (vals s2) := by
        unfold vals; rw [hback, h1]; simp [List.map_setSlice!]
      rw [e1, setSlice_full _ _ _ (by rw [hs2l']; simp)]; simp
    have hbl : (back s2).length = output.length := by
      rw [← vals_length, hv2, vals_length, hs2l, hsOutl']
    have hmx1 : ip'.val + dp.read.val ≤ Usize.max := by rw [h0, hread]; omega
    step as ⟨i7, hi7⟩
    have hi7v : i7.val = decLen bit.val * n := by rw [hi7, h0, hread]; omega
    have hmx2 : op'.val + dp.written.val ≤ Usize.max := by
      have : output.length ≤ Usize.max := by have := output.property; simpa [Slice.length] using this
      rw [h1, hwritten]; omega
    step as ⟨i8, hi8⟩
    have hi8v : i8.val = encLen bit.val * n := by rw [hi8, h1, hwritten]; omega
    have hmx3 : i7.val + d.val ≤ Usize.max := by rw [hi7v, hd]; omega
    step as ⟨i9, hi9⟩
    have hi9v : i9.val = decLen bit.val * n + decLen bit.val := by rw [hi9, hi7v, hd]
    step as ⟨s3, hs3, hs3l⟩
    have hv3 : vals s3 = (c :: rest).take (decLen bit.val) := by
      rw [vals_slice input s3 _ _ hs3, hin, hi7v, hi9v,
        show decLen bit.val * n + decLen bit.val - decLen bit.val * n = decLen bit.val by omega,
        ← hey, List.drop_left]
    have hs3len : s3.length = decLen bit.val := by
      rw [← vals_length, hv3, List.length_take]; omega
    apply WP.spec_bind (dm_check_pad_a bit vt s3 hb1 hb2 hs3len); intro r1 hr1
    rcases hr1 with ⟨ce, rfl, hce⟩ | ⟨q, rfl, hq0, hqd, hqv⟩
    · -- the padding check fails
      erw [map_err_err_eq]
      have hcm : i7.val + ce.val ≤ Usize.max := by rw [hi7v]; omega
      step with (dm_pad_closure_spec i7 i8 ce hcm) as ⟨dp2, hdp2r, hdp2w⟩
      rw [branch_err_eq, bind_ok]
      split
      · rename_i h; cases h
      rename_i r4 h
      cases h
      rw [from_residual_err_eq, bind_ok, WP.spec_ok]
      exact ⟨dp2, rfl, by rw [hdp2r, hi7v], by rw [hdp2w, hi8v], by rw [hv2]; exact hs2take⟩
    · -- the padding check passes: decoding the block fails at `c`
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      split
      · rename_i q' hq'
        cases hq'
        obtain ⟨hrq, hrle⟩ := dm_valid_len bit.val q.val hb1 hb2 (by omega) hqv
        have hql : q.val ≤ Usize.max / 8 := by
          have : 64 ≤ Usize.max := usize_max_ge_64
          have := hdl8.2
          omega
        step with (decode_base_len_ok bit q hb1 hb2 (bit.val * q.val / 8) hrq.symm hql)
          as ⟨r3, o, hr3, hov⟩
        rw [hr3]
        split
        · rename_i o' ho'
          cases ho'
          have hmx4 : i7.val + q.val ≤ Usize.max := by rw [hi7v]; omega
          step as ⟨i12, hi12⟩
          have hi12v : i12.val = decLen bit.val * n + q.val := by rw [hi12, hi7v]
          step as ⟨s4, hs4, hs4l⟩
          have hv4 : vals s4 = (c :: rest).take q.val := by
            rw [vals_slice input s4 _ _ hs4, hin, hi7v, hi12v,
              show decLen bit.val * n + q.val - decLen bit.val * n = q.val by omega, ← hey, List.drop_left]
          have hs4len : s4.length = q.val := by
            rw [← vals_length, hv4, List.length_take]; omega
          have hmx5 : i8.val + o.val ≤ Usize.max := by
            have : output.length ≤ Usize.max := by have := output.property; simpa [Slice.length] using this
            rw [hi8v, hov]; omega
          step as ⟨i13, hi13⟩
          have hi13v : i13.val = encLen bit.val * n + bit.val * q.val / 8 := by rw [hi13, hi8v, hov]
          step as ⟨s5, back1, hs5, hs5l, hback1⟩
          have hdb2 := dm_decode_base_mut_a_first_bad bit msb ctb vt alpha hb1 hb2 hval s4 s5
            (bit.val * q.val / 8) hrle (by rw [hs4len, hrq]) (by rw [hs5l, hi13v, hi8v]; omega)
            (by rw [hs4len]; exact hq0)
            (by unfold digitAt; rw [vals_getElem!, hv4, dm_getElem!_take _ _ _ hq0,
                  List.getElem!_cons_zero, hc]; omega)
          step with hdb2 as ⟨r4, s6, dp3, hdp3, hr0, hw0, hpos0⟩
          rw [hdp3]
          erw [map_err_err_eq]
          have hcm : i7.val + dp3.error.position.val ≤ Usize.max := by rw [hpos0, hi7v]; omega
          step with (dm_pad_closure_1_spec i7 i8 dp3 hr0 hw0 hcm) as ⟨dp4, hdp4r, hdp4w⟩
          rw [branch_err_eq, bind_ok]
          split
          · rename_i h; cases h
          rename_i r6 h
          cases h
          rw [from_residual_err_eq, bind_ok, WP.spec_ok]
          refine ⟨dp4, rfl, by rw [hdp4r, hi7v], by rw [hdp4w, hi8v], ?_⟩
          have e2 : vals (back1 s6) = (vals (back s2)).setSlice! (encLen bit.val * n) (vals s6) := by
            unfold vals; rw [hback1, hi8v]; simp [List.map_setSlice!]
          rw [e2, take_setSlice_prefix _ _ _ (by rw [vals_length, hbl, ho]; omega), hv2]
          exact hs2take
        · contradiction
      · contradiction
  · exact ⟨hip, hop, hoe0, hout⟩

/-- `PadDecodeStop`-shaped statement for `decode_pad_mut_a`: on whole blocks `y` followed by an
ignored character `c` and enough further characters to fill a block, the padded decoder returns
`Err` with `read`/`written` at the end of `y` and has decoded `y`. -/
theorem dm_decode_pad_mut_a_stop (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (y : List Nat) (hy : ∀ z ∈ y, z < 256) (hym : y.length % encLen bit.val = 0)
    (c : Nat) (rest : List Nat) (hc : (vt.val[c]!).val = 129)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none y ++ c :: rest)
    (hrest : decLen bit.val ≤ rest.length + 1) (hdiv : input.length % decLen bit.val = 0)
    (ho : output.length = input.length / decLen bit.val * encLen bit.val)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_pad_mut_a bit msb ctb vt true input output ⦃ res =>
      ∃ part : DecodePartial, res.1 = core.result.Result.Err part ∧
        part.read.val = (encode bit.val msb alpha none y).length ∧
        part.written.val = y.length ∧ (vals res.2).take y.length = y ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdl8 := decLen_pos bit.val hb1 hb2
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hyl : y.length = encLen bit.val * (y.length / encLen bit.val) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hym)).symm
  generalize hn : y.length / encLen bit.val = n at hyl
  have hinl : input.length = decLen bit.val * (input.length / decLen bit.val) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)).symm
  have hey : (encode bit.val msb alpha none y).length = decLen bit.val * n := by
    rw [encode_none_length bit.val hb1 hb2 msb alpha y hy, hyl, encodedLenBase, ← Nat.mul_assoc, hsz.1,
      Nat.mul_assoc, ceilDiv_mul _ _ hb1]
  have hnN : n + 1 ≤ input.length / decLen bit.val := by
    have := vals_length input
    rw [hin, List.length_append, hey, List.length_cons] at this
    have h2 : decLen bit.val * (n + 1) ≤ decLen bit.val * (input.length / decLen bit.val) := by
      rw [← hinl, Nat.mul_add, Nat.mul_one]; omega
    exact Nat.le_of_mul_le_mul_left h2 hdl8.1
  unfold adapted.decode_pad_mut_a
  rw [if_pos rfl]
  unfold adapted.decode_pad_len_a
  unfold adapted.decode_wrap_len_a floor
  dsimp only
  rw [if_pos rfl]
  have hmx : 8 * input.len.val ≤ Usize.max := by
    have := Nat.div_mul_le_self Usize.max 8; rw [hilv]; omega
  step with (dec_val_spec bit hb1 hb2) as ⟨d0, hd0⟩
  step as ⟨q0, hq0⟩
  have hq0d : q0.val * d0.val ≤ Usize.max := by
    rw [hq0]; exact le_trans (Nat.div_mul_le_self _ _) (by rw [hilv]; omega)
  step as ⟨a1, hp1⟩
  step as ⟨q2, hq2⟩
  step with (enc_val_spec bit hb1 hb2) as ⟨e0, he0⟩
  have hq2e : q2.val * e0.val ≤ Usize.max := by
    rw [hq2, he0, hd0]
    have : input.len.val / decLen bit.val * encLen bit.val ≤ input.len.val / decLen bit.val * 5 :=
      Nat.mul_le_mul_left _ hsz.2.2
    have : input.len.val / decLen bit.val ≤ input.len.val := Nat.div_le_self _ _
    omega
  step as ⟨a2, hp2⟩
  have hpe : a1 = input.len := by
    apply UScalar.eq_of_val_eq; rw [hp1, hq0, hd0, hilv]
    have := Nat.div_add_mod input.length (decLen bit.val); rw [hdiv] at this; rw [Nat.mul_comm]; omega
  rw [if_pos hpe]
  simp only [bind_ok, adapted.ok_eq_a]
  have hoe : a2 = output.len := by
    apply UScalar.eq_of_val_eq; rw [hp2, hq2, he0, hd0, holv, ho, hilv]
  simp only [hoe, decide_true, massert, ite_true, bind_ok]
  step with (enc_val_spec bit hb1 hb2) as ⟨e, he⟩
  step with (dec_val_spec bit hb1 hb2) as ⟨d, hd⟩
  apply WP.spec_mono (dm_pad_stop_loop bit msb ctb vt alpha hb1 hb2 hval y hy n hyl c rest hc input output
    hin _ hinl hnN (by rw [ho, Nat.mul_comm]) hl e d he hd output 0#usize 0#usize output.len rfl rfl holv rfl)
  intro res hres
  obtain ⟨part, h1, h2, h3, h4⟩ := hres
  exact ⟨part, h1, by rw [h2, hey], by rw [h3, hyl], by rw [hyl]; exact h4⟩

end DataEncodingProofs
