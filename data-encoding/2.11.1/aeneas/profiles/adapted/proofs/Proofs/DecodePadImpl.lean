/-
  Adapted profile: padded decode round trip (`decode_pad_mut_a` with padding).
  The first attempt on the whole padded input fails at the first padding character; the
  loop then checks the padding length of that block and decodes its symbols.
-/
import Proofs.DecodeImpl
import Proofs.DecodePadMath
import Proofs.DecodeLen
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

theorem map_err_err_eq {T E F O : Type} (inst : core.ops.function.FnOnce O E F) (v : E) (c : O) :
    core.result.Result.map_err inst (core.result.Result.Err v : core.result.Result T E) c =
      (do let m ← inst.call_once c v; ok (core.result.Result.Err m)) := rfl

theorem branch_err_eq {T E : Type} (v : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err v : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err v)) := rfl

theorem from_residual_err_eq {T E : Type} (v : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (core.result.Result.Err v) = ok (core.result.Result.Err v) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame,
    core.convert.FromSame.from]

theorem usize_max_ge_64 : 64 ≤ Usize.max := by scalar_tac

theorem decLen_pos (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) : 0 < decLen b ∧ decLen b ≤ 8 := by
  have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
  rcases this with h | h | h | h | h | h <;> subst h <;>
    simp [decLen_1, decLen_2, decLen_3, decLen_4, decLen_5, decLen_6]

theorem mut_closure_spec (d i e : Std.Usize) (h : d.val * i.val + e.val ≤ Usize.max) :
    adapted.decode_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once (d, i) e
      ⦃ r => r.val = d.val * i.val + e.val ⦄ := by
  unfold adapted.decode_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
  have : d.val * i.val ≤ Usize.max := by omega
  step*

theorem base_closure_1_spec (bit pos : Std.Usize) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (h : pos.val ≤ Usize.max) :
    adapted.decode_base_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
      bit pos ⦃ dp => dp.read.val = pos.val / decLen bit.val * decLen bit.val ∧
        dp.written.val = pos.val / decLen bit.val * encLen bit.val ⦄ := by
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
  exact ⟨by rw [hq2, hq1, hd1], by rw [hq5, hq3, hd1, he4]⟩

/-- Value of the digit read by the block loop at index `j`. -/
def digitAt (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8) (j : Nat) : Nat :=
  (vt.val[(input.val[j]!).val]!).val

/-- The accumulation loop of `decode_block_a` stops with `Err k` at the first invalid digit. -/
theorem decode_block_acc_loop_err (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (input output : Slice Std.U8) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hdd : input.length ≤ decLen bit.val) (k : Nat) (hk : k < input.length)
    (hvalid : ∀ j < k, digitAt vt input j < 2 ^ bit.val)
    (hbad : 2 ^ bit.val ≤ digitAt vt input k) :
    ∀ (r : core.ops.range.Range Std.Usize) (acc : Std.U64),
    r.end.val = input.length → r.start.val ≤ k →
    adapted.decode_block_a_loop0 r bit msb vt input output acc ⦃ res =>
      (∃ e : Std.Usize, res.1 = core.result.Result.Err e ∧ e.val = k) ∧ res.2 = output ⦄ := by
  intro r acc he hs
  have hsz := block_sizes bit.val hb1 hb2
  have hdec8 : decLen bit.val ≤ 8 := by
    have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h, decLen_1, decLen_2, decLen_3, decLen_4,
      decLen_5, decLen_6]
  unfold adapted.decode_block_a_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Std.U64) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end.val = input.length ∧ p.1.start.val ≤ k)
  · rintro ⟨r', acc'⟩ ⟨he', hs'⟩
    simp only at he' hs'
    unfold adapted.decode_block_a_loop0.body
    have hlt' : r'.start.val < r'.end.val := by omega
    have hmax : r'.start.val < Usize.max := by scalar_tac
    step as ⟨o, r1, ho⟩
    simp only [hlt', ite_true] at ho
    obtain ⟨rfl, hr1⟩ := ho
    have hre : r1.end = r'.end := by assumption
    have hre' : r1.end.val = r'.end.val := by rw [hre]
    simp only
    have hil : r'.start.val < input.val.length := by simp only [Slice.length] at he'; omega
    step as ⟨y, hy⟩
    have hyb : y.val < 256 := by have := y.hBounds; simpa using this
    simp only [lift, bind_ok]
    have hcast : (UScalar.cast UScalarTy.Usize y).val = y.val := by
      simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by omega : y.val < 2 ^ 32))]
    have hidx : (UScalar.cast UScalarTy.Usize y).val < vt.length := by
      rw [hcast]; simp [Std.Array.length]; omega
    step as ⟨v, hv⟩
    have hvv : v.val = digitAt vt input r'.start.val := by
      have hvl : y.val < vt.val.length := by
        have := hidx; rw [hcast] at this; simpa [Std.Array.length] using this
      have e2 : v = vt.val[y.val]! := by
        rw [hv]; simp [hcast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl]
      have e3 : y = input.val[r'.start.val]! := by
        rw [hy]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hil]
      rw [e2, e3]; rfl
    step as ⟨t1, ht1, _⟩
    have ht1v : t1.val = 2 ^ bit.val := by
      have h64 : 2 ^ bit.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hb2
      have hu8 : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; simp
      rw [ht1, Nat.shiftLeft_eq, hu8]
      rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by simp at h64; omega)
    by_cases hlk : r'.start.val < k
    · have hcmp : v < t1 := by
        have : v.val < t1.val := by rw [ht1v, hvv]; exact hvalid _ hlk
        scalar_tac
      rw [ite_cond_eq_true _ _ (eq_true hcmp)]
      step as ⟨e, hen⟩
      step as ⟨o8, ho8⟩
      have ho8' : o8.val < 8 := by
        rw [ho8, hen]; have := ordN_le msb (decLen bit.val) r'.start.val (by omega); omega
      have hmx : 48 ≤ Usize.max := by scalar_tac
      have hm : bit.val * o8.val ≤ 48 := by
        have := Nat.mul_le_mul hb2 (show o8.val ≤ 8 by omega); omega
      step as ⟨s9, hs9⟩
      have hs9' : s9.val < 64 := by omega
      step as ⟨t, ht, _⟩
      exact ⟨by rw [hre']; exact he', by omega, by omega⟩
    · have hk' : r'.start.val = k := by omega
      have hcmp : ¬ v < t1 := by
        have : ¬ v.val < t1.val := by rw [ht1v, hvv, hk']; omega
        intro h; apply this; scalar_tac
      rw [ite_cond_eq_false _ _ (eq_false hcmp)]
      simp only [WP.spec_ok]
      exact ⟨⟨r'.start, rfl, hk'⟩, trivial⟩
  · exact ⟨he, hs⟩

/-- Block decoder stops at the first invalid symbol and leaves the output untouched. -/
theorem decode_block_err_spec (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (input output : Slice Std.U8)
    (hil : input.length = decLen bit.val) (hol : output.length = encLen bit.val)
    (k : Nat) (hk : k < input.length)
    (hvalid : ∀ j < k, digitAt vt input j < 2 ^ bit.val)
    (hbad : 2 ^ bit.val ≤ digitAt vt input k) :
    adapted.decode_block_a bit msb vt input output ⦃ res =>
      (∃ e : Std.Usize, res.1 = core.result.Result.Err e ∧ e.val = k) ∧ res.2 = output ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hmx : 64 ≤ Usize.max := by scalar_tac
  have holv : output.len.val = encLen bit.val := by simp [Slice.len, Slice.length] at hol ⊢; exact hol
  have hilv : input.len.val = decLen bit.val := by simp [Slice.len, Slice.length] at hil ⊢; exact hil
  unfold adapted.decode_block_a
  step as ⟨i1, hi1⟩
  have h1 : Slice.len output ≤ i1 := by
    have : (Slice.len output).val ≤ i1.val := by rw [holv, hi1]
    scalar_tac
  simp only [h1, massert, decide_true, ite_true, bind_ok]
  step as ⟨i4, hi4⟩
  have h2 : Slice.len input = i4 := by
    apply UScalar.eq_of_val_eq; rw [hilv, hi4, holv, hsz.1, ceilDiv_mul _ _ hb1]
  simp only [h2, massert, decide_true, ite_true, bind_ok]
  rw [← h2]
  exact decode_block_acc_loop_err bit msb vt input output hb1 hb2 (by omega) k hk hvalid hbad
    { start := 0#usize, «end» := Slice.len input } 0#u64 (by simp [Slice.len, Slice.length]) (by simp)

theorem take_setSlice_prefix {α : Type} (s s' : List α) (i : Nat) (h : i ≤ s.length) :
    (s.setSlice! i s').take i = s.take i := by
  unfold List.setSlice!
  simp only [List.append_assoc]
  exact List.take_left' (by simp; omega)

theorem vals_getElem! (s : Slice Std.U8) (j : Nat) : (s.val[j]!).val = (vals s)[j]! := by
  by_cases h : j < s.val.length
  · simp [vals, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · have h1 : s.val.length ≤ j := by omega
    have h2 : (vals s).length ≤ j := by simp [vals]; omega
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_eq_none h1,
      List.getElem?_eq_none h2]; rfl

/-- The block loop of `decode_mut_a` on `encode none y ++ L`, where `L` is one block of
`decLen b` symbols whose digit at `k` is invalid: it returns `Err (dec * n + k)` after
writing `y`. -/
theorem decode_mut_loop_err (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (y L : List Nat) (hy : ∀ z ∈ y, z < 256) (n : Nat) (hyl : y.length = encLen bit.val * n)
    (hLl : L.length = decLen bit.val) (k : Nat) (hk : k < decLen bit.val)
    (hLvalid : ∀ j < k, (vt.val[L[j]!]!).val < 2 ^ bit.val)
    (hLbad : 2 ^ bit.val ≤ (vt.val[L[k]!]!).val)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none y ++ L)
    (e d n2 : Std.Usize) (he : e.val = encLen bit.val) (hd : d.val = decLen bit.val)
    (hn2 : n2.val = n + 1) (ho : output.length = encLen bit.val * (n + 1)) :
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
  have hinl : input.length = decLen bit.val * (n + 1) := by
    rw [← vals_length, hin, List.length_append, hey, hLl, Nat.mul_add, Nat.mul_one]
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
              have := Nat.mul_le_mul_left (encLen bit.val) (show r'.start.val + 1 ≤ n + 1 by omega)
              rw [Nat.mul_add, Nat.mul_one] at this; omega)
        rw [hs2l] at key
        rw [Nat.mul_add, Nat.mul_one, key, hp', hs2, ← List.take_add]
    · -- the block `L`, which fails at `k`
      have hsn' : r'.start.val = n := by omega
      have hvIn : vals sIn = L := by
        rw [hvIn0, hsn', ← hey, List.drop_left, List.take_of_length_le (by rw [hLl])]
      have hsInl : sIn.length = decLen bit.val := by rw [← vals_length, hvIn, hLl]
      have hdb := decode_block_err_spec bit msb vt hb1 hb2 sIn sOut hsInl (by rw [hsl, he]) k
        (by omega)
        (by intro j hj; unfold digitAt; rw [vals_getElem!, hvIn]; exact hLvalid j hj)
        (by unfold digitAt; rw [vals_getElem!, hvIn]; exact hLbad)
      step with hdb as ⟨r2, s2, ev, hev, hevv, hs2⟩
      rw [hev]
      erw [map_err_err_eq]
      have hdmx : d.val * r'.start.val + ev.val ≤ Usize.max := by
        have : input.length ≤ Usize.max := by have := input.property; simpa [Slice.length] using this
        rw [hd, hsn', hevv]
        have : decLen bit.val * n + decLen bit.val ≤ input.length := by rw [hinl, Nat.mul_add, Nat.mul_one]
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

/-- `decode_mut_a` on `encode none y ++ L` fails at the invalid digit of `L`. -/
theorem decode_mut_a_err_spec (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (y L : List Nat) (hy : ∀ z ∈ y, z < 256) (n : Nat) (hyl : y.length = encLen bit.val * n)
    (hLl : L.length = decLen bit.val) (k : Nat) (hk : k < decLen bit.val)
    (hLvalid : ∀ j < k, (vt.val[L[j]!]!).val < 2 ^ bit.val)
    (hLbad : 2 ^ bit.val ≤ (vt.val[L[k]!]!).val)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none y ++ L)
    (ho : output.length = encLen bit.val * (n + 1)) (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_mut_a bit msb vt input output ⦃ res =>
      (∃ ev : Std.Usize, res.1 = core.result.Result.Err ev ∧ ev.val = decLen bit.val * n + k) ∧
      res.2.length = output.length ∧ (vals res.2).take (encLen bit.val * n) = y ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hey : (encode bit.val msb alpha none y).length = decLen bit.val * n := by
    rw [encode_none_length bit.val hb1 hb2 msb alpha y hy, hyl, encodedLenBase, ← Nat.mul_assoc, hsz.1,
      Nat.mul_assoc, ceilDiv_mul _ _ hb1]
  have hinl : input.length = decLen bit.val * (n + 1) := by
    rw [← vals_length, hin, List.length_append, hey, hLl, Nat.mul_add, Nat.mul_one]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hmx : input.length ≤ Usize.max := by scalar_tac
  have hmo : 8 * output.len.val + 8 ≤ Usize.max := by
    rw [holv, ho]
    have h1 : 8 * (encLen bit.val * (n + 1)) = bit.val * (decLen bit.val * (n + 1)) := by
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
  have hn2 : i6.val = n + 1 := by
    rw [i6_post, show i2.val = input.length by rw [← hieq, hilv], i4_post, hinl,
      Nat.mul_div_cancel_left _ (by have := hsz.1; omega)]
  exact decode_mut_loop_err bit msb vt alpha hb1 hb2 hval y L hy n hyl hLl k hk hLvalid hLbad input output
    hin i3 i4 i6 i3_post i4_post hn2 ho { start := 0#usize, «end» := i6 } output rfl (by simp) rfl (by simp)

/-- `decode_base_mut_a` on `encode none y ++ L` fails with the partial result recording the
`n` decoded blocks. -/
theorem decode_base_mut_a_err_spec (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (y L : List Nat) (hy : ∀ z ∈ y, z < 256) (n : Nat) (hyl : y.length = encLen bit.val * n)
    (hLl : L.length = decLen bit.val) (k : Nat) (hk : k < decLen bit.val)
    (hLvalid : ∀ j < k, (vt.val[L[j]!]!).val < 2 ^ bit.val)
    (hLbad : 2 ^ bit.val ≤ (vt.val[L[k]!]!).val)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none y ++ L)
    (ho : output.length = encLen bit.val * (n + 1)) (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_base_mut_a bit msb ctb vt input output ⦃ res =>
      (∃ dp : DecodePartial, res.1 = core.result.Result.Err dp ∧
        dp.read.val = decLen bit.val * n ∧ dp.written.val = encLen bit.val * n) ∧
      res.2.length = output.length ∧ (vals res.2).take (encLen bit.val * n) = y ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hey : (encode bit.val msb alpha none y).length = decLen bit.val * n := by
    rw [encode_none_length bit.val hb1 hb2 msb alpha y hy, hyl, encodedLenBase, ← Nat.mul_assoc, hsz.1,
      Nat.mul_assoc, ceilDiv_mul _ _ hb1]
  have hinl : input.length = decLen bit.val * (n + 1) := by
    rw [← vals_length, hin, List.length_append, hey, hLl, Nat.mul_add, Nat.mul_one]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hdpos : 0 < decLen bit.val := (decLen_pos bit.val hb1 hb2).1
  unfold adapted.decode_base_mut_a
  step with (decode_base_len_ok bit input.len hb1 hb2 (encLen bit.val * (n + 1))
    (by rw [hilv, hinl, encodedLenBase, ← Nat.mul_assoc, hsz.1, Nat.mul_assoc, ceilDiv_mul _ _ hb1])
    (by rw [hilv]; exact hl)) as ⟨r, o, hr, ho'⟩
  subst hr
  simp only [adapted.ok_eq_a, bind_ok]
  have hoe : o = output.len := by apply UScalar.eq_of_val_eq; rw [ho', holv, ho]
  simp only [hoe, decide_true, massert, ite_true, bind_ok]
  step with (decode_mut_a_err_spec bit msb vt alpha hb1 hb2 hval y L hy n hyl hLl k hk hLvalid hLbad
    input output hin ho hl) as ⟨r1, out1, ev, hev, hevv, h2, h3⟩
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

/-- The padding-count loop counts the trailing padding characters. -/
theorem check_pad_loop (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8) (m : Nat)
    (hm : m ≤ input.length) (hm0 : 0 < m)
    (hsym : ∀ j < m, vt.val[(input.val[j]!).val]! ≠ PADDING)
    (hpad : ∀ j, m ≤ j → j < input.length → vt.val[(input.val[j]!).val]! = PADDING) :
    ∀ i : Std.Usize, i.val ≤ input.length - m →
    adapted.check_pad_a_loop vt input i ⦃ c => c.val = input.length - m ⦄ := by
  intro i hi
  unfold adapted.check_pad_a_loop
  apply loop.spec_decr_nat (measure := fun (c : Std.Usize) => input.length - c.val)
    (inv := fun c => c.val ≤ input.length - m)
  · intro c hc
    unfold adapted.check_pad_a_loop.body
    have hcl : c < Slice.len input := by
      have h1 : c.val < input.length := by omega
      have h2 : (Slice.len input).val = input.length := by simp [Slice.len, Slice.length]
      have : c.val < (Slice.len input).val := by omega
      scalar_tac
    simp only [hcl, ite_true]
    have hlv : (Slice.len input).val = input.length := by simp [Slice.len, Slice.length]
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = input.length - 1 - c.val := by rw [hi4, hi3, hlv]
    have hidx : i4.val < input.val.length := by
      have h0 : 0 < input.length := by omega
      rw [hi4v]; simp only [Slice.length] at h0 ⊢; omega
    step as ⟨i5, hi5⟩
    simp only [lift, bind_ok]
    have hcast : (UScalar.cast UScalarTy.Usize i5).val = i5.val := by
      have := i5.hBounds
      simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by simp at this; omega : i5.val < 2 ^ 32))]
    have hvl : (UScalar.cast UScalarTy.Usize i5).val < vt.length := by
      rw [hcast]; have := i5.hBounds; simp [Std.Array.length] at this ⊢; omega
    step as ⟨i7, hi7⟩
    have hi7e : i7 = vt.val[(input.val[input.length - 1 - c.val]!).val]! := by
      have hvl' : i5.val < vt.val.length := by
        have := hvl; rw [hcast] at this; simpa [Std.Array.length] using this
      rw [hi7]
      have hidx' : input.length - 1 - c.val < input.val.length := by rw [← hi4v]; exact hidx
      have e5 : i5 = input.val[input.length - 1 - c.val]! := by
        rw [hi5]; simp [hi4v, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
      simp [hcast, ← e5, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl']
    by_cases hcm : c.val < input.length - m
    · have hp : i7 = PADDING := by rw [hi7e]; exact hpad _ (by omega) (by omega)
      rw [ite_cond_eq_true _ _ (eq_true hp)]
      have hmx : c.val < Usize.max := by scalar_tac
      step as ⟨c1, hc1⟩
      exact ⟨by omega, by omega⟩
    · have hp : ¬ i7 = PADDING := by rw [hi7e]; exact hsym _ (by omega)
      rw [ite_cond_eq_false _ _ (eq_false hp)]
      simp only [WP.spec_ok]
      omega
  · exact hi

/-- `check_pad_a` on a block of `m` symbols followed by padding returns `Ok m`. -/
theorem check_pad_a_spec (bit : Std.Usize) (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (hil : input.length = decLen bit.val) (m : Nat)
    (hm : m ≤ input.length) (hm0 : 0 < m) (hvalid : bit.val * m % 8 < bit.val)
    (hsym : ∀ j < m, vt.val[(input.val[j]!).val]! ≠ PADDING)
    (hpad : ∀ j, m ≤ j → j < input.length → vt.val[(input.val[j]!).val]! = PADDING) :
    adapted.check_pad_a bit vt input ⦃ r => ∃ q : Std.Usize, r = core.result.Result.Ok q ∧ q.val = m ⦄ := by
  have hlv : (Slice.len input).val = input.length := by simp [Slice.len, Slice.length]
  unfold adapted.check_pad_a
  step as ⟨i1, hi1⟩
  have hieq : Slice.len input = i1 := by apply UScalar.eq_of_val_eq; rw [hlv, hi1, hil]
  simp only [hieq, massert, decide_true, ite_true, bind_ok]
  apply WP.spec_bind (check_pad_loop vt input m hm hm0 hsym hpad 0#usize (by simp)); intro c hc
  rw [← hieq]
  step as ⟨i4, hi4⟩
  have hi4v : i4.val = m := by rw [hi4, hc, hlv]; omega
  have hpos : i4 > 0#usize := by
    have : i4.val > 0 := by omega
    scalar_tac
  simp only [hpos, ite_true]
  have hmx : bit.val * i4.val ≤ Usize.max := by
    have : input.length ≤ Usize.max := by scalar_tac
    rw [hi4v]
    have := Nat.mul_le_mul_right m hb2
    have : 8 * m ≤ Usize.max := by
      have hd8 : decLen bit.val ≤ 8 := by
        have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by omega
        rcases this with h | h | h | h | h | h <;> simp [h, decLen_1, decLen_2, decLen_3, decLen_4,
          decLen_5, decLen_6]
      have hU : 64 ≤ Usize.max := by scalar_tac
      omega
    omega
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hlt : i6 < bit := by
    have : i6.val < bit.val := by rw [hi6, hi5, hi4v]; exact hvalid
    scalar_tac
  simp only [hlt, ite_true, WP.spec_ok]
  exact ⟨i4, rfl, hi4v⟩

/-- Shape facts of a padded encoder output with a nonempty final partial block. -/
theorem pad_block_facts (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (p : Nat) (hpv : vt.val[p]! = PADDING) (tail : List Nat) (ht : ∀ z ∈ tail, z < 256)
    (ht0 : 0 < tail.length) (htl : tail.length < encLen bit.val)
    (m : Nat) (hm : m = ceilDiv (8 * tail.length) bit.val)
    (L : List Nat) (hL : L = encodeBlock bit.val msb alpha tail ++ List.replicate (decLen bit.val - m) p) :
    L.length = decLen bit.val ∧ 0 < m ∧ m < decLen bit.val ∧ bit.val * m % 8 < bit.val ∧
    (∀ j < m, (vt.val[L[j]!]!).val < 2 ^ bit.val) ∧
    (∀ j < m, vt.val[L[j]!]! ≠ PADDING) ∧
    (∀ j, m ≤ j → j < decLen bit.val → vt.val[L[j]!]! = PADDING) ∧
    2 ^ bit.val ≤ (vt.val[L[m]!]!).val := by
  have hsz := block_sizes bit.val hb1 hb2
  obtain ⟨hzb, hm1, _⟩ := trail_digit bit.val hb1 hb2 msb tail ht ht0 (by omega)
  obtain ⟨hn1, _, hn3⟩ := nsym_facts bit.val tail.length hb1 hb2 (by omega)
  have hml : ceilDiv (8 * tail.length) bit.val < decLen bit.val := tail_ceil_lt bit.val _ hb1 hb2 htl
  have heb : (encodeBlock bit.val msb alpha tail).length = ceilDiv (8 * tail.length) bit.val :=
    encodeBlock_length bit.val hb1 hb2 msb alpha tail ht (by omega)
  subst hm
  have hP : (PADDING : Std.U8).val = 130 := by unfold PADDING; rfl
  have h64 : 2 ^ bit.val ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2; simpa using this
  have hLm : ∀ j < ceilDiv (8 * tail.length) bit.val, L[j]! = alpha.getD (accVal msb (encLen bit.val) tail /
      2 ^ (bit.val * ordN msb (decLen bit.val) j) % 2 ^ bit.val) 0 := by
    intro j hj
    have : L[j]! = (encodeBlock bit.val msb alpha tail)[j]! := by
      rw [hL, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    rw [this, encodeBlock_arith bit.val hb1 hb2 msb alpha tail ht (by omega),
      List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl
  have hLp : ∀ j, ceilDiv (8 * tail.length) bit.val ≤ j → j < decLen bit.val → L[j]! = p := by
    intro j h1 h2
    rw [hL, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [heb]; omega), heb,
      List.getElem?_replicate, if_pos (by omega)]
    rfl
  have hdig : ∀ j < ceilDiv (8 * tail.length) bit.val, (vt.val[L[j]!]!).val < 2 ^ bit.val := by
    intro j hj; rw [hLm j hj, hval _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  refine ⟨by rw [hL]; simp [heb]; omega, by omega, hml, ?_, hdig, ?_, ?_, ?_⟩
  · have e : bit.val * ceilDiv (8 * tail.length) bit.val =
        8 * tail.length + (ceilDiv (8 * tail.length) bit.val * bit.val - 8 * tail.length) := by
      rw [Nat.mul_comm]; omega
    rw [e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  · intro j hj h
    have := hdig j hj
    rw [h, hP] at this; omega
  · intro j h1 h2; rw [hLp j h1 h2, hpv]
  · rw [hLp _ le_rfl hml, hpv, hP]; omega

theorem vals_slice (x s : Slice Std.U8) (a b : Nat) (h : s.val = x.val.slice a b) :
    vals s = ((vals x).drop a).take (b - a) := by
  unfold vals; rw [h]; simp [List.slice, List.map_take, List.map_drop]

/-- The loop of `decode_pad_mut_a` on padded encoder output. -/
theorem decode_pad_loop (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (p : Std.U8) (hpv : vt.val[p.val]! = PADDING)
    (x : List Nat) (hx : ∀ z ∈ x, z < 256)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha (some p.val) x)
    (ho : output.length = input.length / decLen bit.val * encLen bit.val)
    (hl : input.length ≤ Usize.max / 8)
    (e d : Std.Usize) (he : e.val = encLen bit.val) (hd : d.val = decLen bit.val) :
    ∀ (out : Slice Std.U8) (ip op oe : Std.Usize),
    ((ip.val = 0 ∧ op.val = 0 ∧ oe.val = output.length ∧ out.length = output.length) ∨
     (ip.val = input.length ∧ 0 < input.length ∧ op.val = x.length ∧ oe.val = x.length ∧
       (vals out).take x.length = x)) →
    adapted.decode_pad_mut_a_loop bit msb ctb vt input out e d ip op oe ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = x ⦄ := by
  intro out ip op oe hinv0
  have hsz := block_sizes bit.val hb1 hb2
  have hdl8 := decLen_pos bit.val hb1 hb2
  -- shape of the input
  set N := x.length / encLen bit.val with hN
  set r := x.length - encLen bit.val * N with hr
  have hrlt : r < encLen bit.val := by
    have := Nat.mod_lt x.length (show encLen bit.val > 0 by omega)
    rw [Nat.mod_eq_sub_mul_div] at this; exact this
  have henN : encLen bit.val * N ≤ x.length := Nat.mul_div_le _ _
  have hilen : input.length = decLen bit.val * N + (if r = 0 then 0 else decLen bit.val) := by
    rw [← vals_length, hin, (encode_some_length bit.val hb1 hb2 msb alpha p.val x hx).2]
    unfold encodedLenPad
    split
    · rename_i h0
      have hx' : x.length = encLen bit.val * N := by omega
      rw [hx', ceilDiv_mul _ _ (by omega), Nat.mul_comm]; simp
    · rename_i h0
      have : ceilDiv x.length (encLen bit.val) = N + 1 := by
        unfold ceilDiv
        apply Nat.div_eq_of_lt_le
        · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm N]; omega
        · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm N]; omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm N]
  have hxl0 : x.length = encLen bit.val * N + r := by omega
  have hol : output.length = encLen bit.val * N + (if r = 0 then 0 else encLen bit.val) := by
    rw [ho, hilen]
    split
    · simp only [Nat.add_zero]; rw [Nat.mul_div_cancel_left _ hdl8.1, Nat.mul_comm]
    · rw [show decLen bit.val * N + decLen bit.val = decLen bit.val * (N + 1) by ring,
        Nat.mul_div_cancel_left _ hdl8.1]; ring
  clear_value r N
  unfold adapted.decode_pad_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice Std.U8 × Std.Usize × Std.Usize × Std.Usize) => input.length - q.2.1.val)
    (inv := fun q => (q.2.1.val = 0 ∧ q.2.2.1.val = 0 ∧ q.2.2.2.val = output.length ∧
        q.1.length = output.length) ∨
      (q.2.1.val = input.length ∧ 0 < input.length ∧ q.2.2.1.val = x.length ∧ q.2.2.2.val = x.length ∧
        (vals q.1).take x.length = x))
  · rintro ⟨out', ip', op', oe'⟩ hinv
    simp only at hinv
    unfold adapted.decode_pad_mut_a_loop.body
    have hlv : (Slice.len input).val = input.length := by simp [Slice.len, Slice.length]
    simp only []
    have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
    have hlmax : input.length ≤ Usize.max := by have := input.property; simpa [Slice.length] using this
    rcases hinv with ⟨h0, h1, h2, h3⟩ | ⟨h0, hpos, h1, h2, h3⟩
    · -- first attempt
      have hip : ip' = 0#usize := by apply UScalar.eq_of_val_eq; rw [h0]; rfl
      by_cases hlen0 : input.length = 0
      · -- empty input
        have hxe : x.length = 0 := by
          by_contra hne
          have hp2 := (encode_some_length bit.val hb1 hb2 msb alpha p.val x hx).2
          rw [← hin, vals_length, hlen0] at hp2
          unfold encodedLenPad at hp2
          have h1' : 1 ≤ ceilDiv x.length (encLen bit.val) := by
            unfold ceilDiv; exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
          have : decLen bit.val ≤ ceilDiv x.length (encLen bit.val) * decLen bit.val :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega
        have hnl : ¬ ip' < input.len := by
          intro h
          have : ip'.val < input.len.val := h
          rw [hilv, hlen0] at this; omega
        have hma : (decide (ip' < input.len) || decide (ip' = input.len)) = true := by
          have : ip' = input.len := by apply UScalar.eq_of_val_eq; rw [h0, hilv, hlen0]
          rw [this]; simp
        rw [hma]; simp only [massert, ite_true, bind_ok]
        rw [if_neg hnl]
        have heq : op' = oe' := by
          apply UScalar.eq_of_val_eq; rw [h1, h2, ho, hlen0]; simp
        simp only [heq, decide_true, ite_true, bind_ok, WP.spec_ok]
        refine ⟨⟨oe', rfl, ?_⟩, ?_⟩
        · rw [← heq, h1, hxe]
        · rw [hxe]; have : x = [] := List.eq_nil_of_length_eq_zero hxe
          rw [this]; simp
      · have hlt : ip' < input.len := by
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
        by_cases hr0 : r = 0
        · -- no padding: one successful attempt
          have hin0 : vals sIn = encode bit.val msb alpha none x := by
            rw [hvsIn, hin, pad_split_zero bit.val hb1 hb2 msb alpha p.val x hx (by rw [← hN]; omega)]
          have hxlen : output.length = x.length := by rw [hol, hr0]; simp; omega
          have hdb := decode_base_mut_a_spec bit msb ctb vt alpha hb1 hb2 hval x hx sIn sOut hin0
            (by rw [hsOutl', hxlen]) (by rw [hsInl, h0]; simpa using hl)
          step with hdb as ⟨rr, s2, n, hn, hnv, hs2⟩
          rw [hn]
          split
          · rename_i i7 hi7
            cases hi7
            have hmx2 : op'.val + n.val ≤ Usize.max := by
              have : output.length ≤ Usize.max := by have := output.property; simpa [Slice.length] using this
              rw [h1, hnv]; omega
            step as ⟨i9, hi9⟩
            have he9 : i9 = oe' := by apply UScalar.eq_of_val_eq; rw [hi9, h1, hnv, h2, hxlen]; simp
            simp only [massert, decide_true, ite_true, bind_ok, he9, WP.spec_ok]
            refine ⟨⟨oe', rfl, by rw [h2, hxlen]⟩, ?_⟩
            have hs2l : (vals s2).length = (vals out').length := by
              rw [hs2, vals_length, h3, hxlen]
            rw [show vals (back s2) = (vals out').setSlice! 0 (vals s2) by
                unfold vals; rw [hback, h1]; simp [List.map_setSlice!],
              setSlice_full _ _ _ (by rw [hs2l]; simp), hs2]
            simp
          · rename_i dp hdp; cases hdp
        · -- padded: the first attempt stops at the padding
          have hr0' : 0 < r := by omega
          have hy : ∀ z ∈ x.take (encLen bit.val * N), z < 256 := fun z hz => hx z (List.mem_of_mem_take hz)
          have ht : ∀ z ∈ x.drop (encLen bit.val * N), z < 256 := fun z hz => hx z (List.mem_of_mem_drop hz)
          have htl : (x.drop (encLen bit.val * N)).length = r := by rw [List.length_drop]; omega
          have hyl : (x.take (encLen bit.val * N)).length = encLen bit.val * N := by
            rw [List.length_take]; omega
          obtain ⟨hLl, hm0, hmd, hmv, hLvalid, hLsym, hLpad, hLbad⟩ := pad_block_facts bit msb vt alpha
            hb1 hb2 hval p.val hpv (x.drop (encLen bit.val * N)) ht (by omega) (by omega)
            (ceilDiv (8 * r) bit.val) (by rw [htl])
            (encodeBlock bit.val msb alpha (x.drop (encLen bit.val * N)) ++
              List.replicate (decLen bit.val - ceilDiv (8 * r) bit.val) p.val) rfl
          have hinL0 := pad_split bit.val hb1 hb2 msb alpha p.val x hx (by rw [← hN]; omega)
          rw [← hN, ← hr] at hinL0
          generalize hm : ceilDiv (8 * r) bit.val = m at *
          generalize hL : (encodeBlock bit.val msb alpha (x.drop (encLen bit.val * N)) ++
              List.replicate (decLen bit.val - m) p.val) = L at *
          have hinL : vals input = encode bit.val msb alpha none (x.take (encLen bit.val * N)) ++ L := by
            rw [hin, hinL0]
          have hey : (encode bit.val msb alpha none (x.take (encLen bit.val * N))).length =
              decLen bit.val * N := by
            rw [encode_none_length bit.val hb1 hb2 msb alpha _ hy, hyl, encodedLenBase, ← Nat.mul_assoc,
              hsz.1, Nat.mul_assoc, ceilDiv_mul _ _ hb1]
          have hilen' : input.length = decLen bit.val * N + decLen bit.val := by
            rw [hilen, if_neg hr0]
          have hol' : output.length = encLen bit.val * N + encLen bit.val := by
            rw [hol, if_neg hr0]
          have hdb := decode_base_mut_a_err_spec bit msb ctb vt alpha hb1 hb2 hval
            (x.take (encLen bit.val * N)) L hy N hyl hLl m hmd hLvalid hLbad sIn sOut
            (by rw [hvsIn, hinL]) (by rw [hsOutl', hol']; ring) (by rw [hsInl, h0]; simpa using hl)
          step with hdb as ⟨rr, s2, dp, hdp, hread, hwritten, hs2l, hs2take⟩
          rw [hdp]
          split
          · contradiction
          rename_i dp' hdp'
          cases hdp'
          have hmx1 : ip'.val + dp.read.val ≤ Usize.max := by
            have e1 := hilen'; have e2 := hlmax
            rw [h0, hread]; omega
          step as ⟨i7, hi7⟩
          have hi7v : i7.val = decLen bit.val * N := by rw [hi7, h0, hread]; omega
          have hmx2 : op'.val + dp.written.val ≤ Usize.max := by
            have : output.length ≤ Usize.max := by have := output.property; simpa [Slice.length] using this
            have e1 := hol'
            rw [h1, hwritten]; omega
          step as ⟨i8, hi8⟩
          have hi8v : i8.val = encLen bit.val * N := by rw [hi8, h1, hwritten]; omega
          have hmx3 : i7.val + d.val ≤ Usize.max := by
            have e1 := hilen'; have e2 := hlmax
            rw [hi7v, hd]; omega
          step as ⟨i9, hi9⟩
          have hi9v : i9.val = input.length := by rw [hi9, hi7v, hd]; omega
          step as ⟨s3, hs3, hs3l⟩
          have hv3 : vals s3 = L := by
            rw [vals_slice input s3 _ _ hs3, hinL, hi7v, hi9v, ← hey, List.drop_left]
            rw [List.take_of_length_le (by rw [hLl]; omega)]
          have hs3len : s3.length = decLen bit.val := by rw [← vals_length, hv3, hLl]
          step with (check_pad_a_spec bit vt s3 hb1 hb2 hs3len m (by omega) hm0 hmv
            (fun j hj => by rw [vals_getElem!, hv3]; exact hLsym j hj)
            (fun j hj1 hj2 => by rw [vals_getElem!, hv3]; exact hLpad j hj1 (by omega)))
            as ⟨r1, q, hq, hqv⟩
          rw [hq]
          erw [map_err_ok_eq]
          rw [bind_ok, branch_ok_eq, bind_ok]
          split
          · rename_i q' hq'
            cases hq'
            have hql : q.val ≤ Usize.max / 8 := by
              rw [hqv]; have : decLen bit.val ≤ 8 := hdl8.2
              have : 64 ≤ Usize.max := usize_max_ge_64
              omega
            step with (decode_base_len_ok bit q hb1 hb2 r (by rw [hqv, ← hm]; rfl) hql) as ⟨r3, o, hr3, hov⟩
            rw [hr3]
            split
            · rename_i o' ho'
              cases ho'
              have hmx4 : i7.val + q.val ≤ Usize.max := by rw [hi7v, hqv]; omega
              step as ⟨i12, hi12⟩
              have hi12v : i12.val = decLen bit.val * N + m := by rw [hi12, hi7v, hqv]
              step as ⟨s4, hs4, hs4l⟩
              have hv4 : vals s4 = encode bit.val msb alpha none (x.drop (encLen bit.val * N)) := by
                rw [vals_slice input s4 _ _ hs4, hinL, hi7v, hi12v,
                  show decLen bit.val * N + m - decLen bit.val * N = m by omega, ← hey, List.drop_left, ← hL,
                  List.take_left' (by rw [encodeBlock_length bit.val hb1 hb2 msb alpha _ ht (by rw [htl]; omega),
                    htl, hm]),
                  encode_none_short bit.val hb1 hb2 msb alpha (x.drop (encLen bit.val * N)) (by rw [htl]; omega)]
              have hbl : (back s2).length = output.length := by
                have := hback s2; simp [Slice.length] at this ⊢; rw [this]; simp; simpa [Slice.length] using h3
              have hmx5 : i8.val + o.val ≤ Usize.max := by
                have : output.length ≤ Usize.max := by have := output.property; simpa [Slice.length] using this
                rw [hi8v, hov]; omega
              step as ⟨i13, hi13⟩
              have hi13v : i13.val = x.length := by rw [hi13, hi8v, hov]; omega
              step as ⟨s5, back1, hs5, hs5l, hback1⟩
              have hdb2 := decode_base_mut_a_spec bit msb ctb vt alpha hb1 hb2 hval
                (x.drop (encLen bit.val * N)) ht s4 s5 hv4 (by rw [hs5l, hi13v, hi8v, htl]; omega)
                (by have : s4.length ≤ decLen bit.val := by rw [← vals_length, hv4,
                      encode_none_length bit.val hb1 hb2 msb alpha _ ht, htl]; simp [encodedLenBase]; omega
                    have : 64 ≤ Usize.max := usize_max_ge_64
                    have := hdl8.2; omega)
              step with hdb2 as ⟨r4, s6, n', hn', hn'v, hs6⟩
              rw [hn']
              erw [map_err_ok_eq]
              rw [bind_ok, branch_ok_eq, bind_ok]
              split
              · rename_i n2 hn2
                cases hn2
                have hno : n' = o := by apply UScalar.eq_of_val_eq; rw [hn'v, hov, htl]
                simp only [hno, decide_true, massert, ite_true, bind_ok]
                have hmx6 : o.val ≤ e.val := by rw [hov, he]; omega
                step as ⟨i15, hi15⟩
                have hmx7 : i15.val ≤ oe'.val := by rw [hi15, he, h2, hol']; omega
                step as ⟨i16, hi16⟩
                refine ⟨Or.inr ⟨hi9v, by omega, hi13v, ?_, ?_⟩, ?_⟩
                · rw [hi16, hi15, h2, hol', he, hov]; omega
                · have hs2l' : (vals s2).length = (vals out').length := by
                    rw [vals_length, vals_length, hs2l, hsOutl', h3]
                  have hv2 : vals (back s2) = vals s2 := by
                    have e1 : vals (back s2) = (vals out').setSlice! 0 (vals s2) := by
                      unfold vals; rw [hback, h1]; simp [List.map_setSlice!]
                    rw [e1, setSlice_full _ _ _ (by rw [hs2l']; simp)]; simp
                  have hs6l : (vals s6).length = r := by rw [hs6, htl]
                  have e2 : vals (back1 s6) = (vals (back s2)).setSlice! (encLen bit.val * N) (vals s6) := by
                    unfold vals; rw [hback1, hi8v]; simp [List.map_setSlice!]
                  have key := take_setSlice (vals (back s2)) (vals s6) (encLen bit.val * N)
                    (by rw [hs6l, vals_length, hbl]; omega)
                  rw [hs6l] at key
                  rw [e2, show x.length = encLen bit.val * N + r by omega, key, hv2, hs2take, hs6]
                  exact List.take_append_drop _ _
                · rw [hi9v, h0]; omega
              · contradiction
            · contradiction
          · contradiction
    · -- second iteration: input consumed
      have hnl : ¬ ip' < input.len := by
        intro h; have : ip'.val < input.len.val := h; omega
      have hma : (decide (ip' < input.len) || decide (ip' = input.len)) = true := by
        have : ip' = input.len := by apply UScalar.eq_of_val_eq; rw [h0, hilv]
        simp [this]
      rw [hma]; simp only [massert, ite_true, bind_ok]
      rw [if_neg hnl]
      have heq : op' = oe' := by apply UScalar.eq_of_val_eq; rw [h1, h2]
      simp only [heq, decide_true, ite_true, bind_ok, WP.spec_ok]
      exact ⟨⟨oe', rfl, h2⟩, h3⟩
  · exact hinv0

/-- Padded round trip: `decode_pad_mut_a` with padding on encoder output returns `Ok |x|`
and the first `|x|` output bytes are `x`. -/
theorem decode_pad_mut_a_roundtrip (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (p : Std.U8) (hpv : vt.val[p.val]! = PADDING)
    (x : List Nat) (hx : ∀ z ∈ x, z < 256)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha (some p.val) x)
    (ho : output.length = input.length / decLen bit.val * encLen bit.val)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_pad_mut_a bit msb ctb vt true input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = x ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdl8 := decLen_pos bit.val hb1 hb2
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hdiv : input.length % decLen bit.val = 0 := by
    rw [← vals_length, hin, (encode_some_length bit.val hb1 hb2 msb alpha p.val x hx).2]
    unfold encodedLenPad; exact Nat.mul_mod_left _ _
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
  exact decode_pad_loop bit msb ctb vt alpha hb1 hb2 hval p hpv x hx input output hin ho hl e d he hd
    output 0#usize 0#usize output.len (Or.inl ⟨rfl, rfl, holv, rfl⟩)

/-- Padded round trip through `decode_wrap_mut_a` without ignored characters. -/
theorem decode_wrap_mut_a_roundtrip_pad (bit : Std.Usize) (msb ctb : Bool)
    (vt : Std.Array Std.U8 256#usize) (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (p : Std.U8) (hpv : vt.val[p.val]! = PADDING)
    (x : List Nat) (hx : ∀ z ∈ x, z < 256)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha (some p.val) x)
    (ho : output.length = input.length / decLen bit.val * encLen bit.val)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_wrap_mut_a bit msb ctb vt true false input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = x ⦄ := by
  unfold adapted.decode_wrap_mut_a
  rw [if_neg (by decide)]
  exact decode_pad_mut_a_roundtrip bit msb ctb vt alpha hb1 hb2 hval p hpv x hx input output hin ho hl

end DataEncodingProofs
