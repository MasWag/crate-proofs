/-
  Adapted profile: `decode_pad_mut_a` (padding enabled) on arbitrary input whose length is a
  multiple of the block size. The result is the ACTUAL block-wise behaviour `dpe_blockD`
  (padding length checked before symbols), relative to a specification `dpe_BaseSpec` of the
  unpadded decoder `decode_base_mut_a` (proved for `ctb = true` from `decode_base_mut_a_gen`).
-/
import Proofs.DecodePadErrMath
import Proofs.DecodeMimeImpl
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-! ## List and length helpers -/

theorem dpe_take_setSlice (s s' : List Nat) (i w : Nat) (hw : w ≤ s'.length) (hi : i + w ≤ s.length) :
    (s.setSlice! i s').take (i + w) = s.take i ++ s'.take w := by
  unfold List.setSlice!
  dsimp only
  have hA : (s.take i).length = i := by rw [List.length_take]; omega
  have hn : w ≤ (s'.take (min s'.length (s.length - i))).length := by
    rw [List.length_take]; omega
  rw [List.append_assoc, List.take_append, List.take_of_length_le (by rw [hA]; omega), hA,
    Nat.add_sub_cancel_left, List.take_append_of_le_length hn, List.take_take,
    Nat.min_eq_left (by omega : w ≤ min s'.length (s.length - i))]

theorem dpe_chunks_length (m : Nat) : ∀ X : List Bool, X.length = 8 * m → (chunks 8 X).length = m := by
  induction m with
  | zero => intro X hX; rw [List.eq_nil_of_length_eq_zero (by omega : X.length = 0)]; rfl
  | succ m ih =>
    intro X hX
    rw [← List.take_append_drop 8 X, chunks_append 8 (by decide) _ _ (by rw [List.length_take]; omega),
      List.length_cons, ih _ (by rw [List.length_drop]; omega)]

theorem dpe_bytesD_length (b : Nat) (msb : Bool) (vs : List Nat) :
    (bytesD b msb vs).length = vs.length * b / 8 := by
  unfold bytesD
  rw [List.length_map]
  apply dpe_chunks_length
  rw [List.length_take, bitsD_length]
  have := Nat.div_mul_le_self (vs.length * b) 8
  omega

theorem dpe_full_len (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (k : Nat) :
    decLen b * k * b % 8 = 0 ∧ decLen b * k * b / 8 = encLen b * k := by
  have hs := (block_sizes b hb1 hb2).1
  have e : decLen b * k * b = 8 * (encLen b * k) := by
    rw [Nat.mul_comm (decLen b) k, Nat.mul_assoc, Nat.mul_comm (decLen b) b, ← hs]; ring
  rw [e]; simp

/-! ## The unpadded decoder, abstractly -/

/-- Outcome of the unpadded decoder on digits `ds` of an input of length `L`. -/
def dpe_basePost (b : Nat) (msb ctb : Bool) (ds : List Nat) (L : Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8) : Prop :=
  (∀ j, ds.findIdx? (badD b) = some j → ∃ p : DecodePartial, res.1 = core.result.Result.Err p ∧
    p.error.position.val = j ∧ p.error.kind = DecodeKind.Symbol ∧
    p.read.val = j / decLen b * decLen b ∧ p.written.val = j / decLen b * encLen b ∧
    (vals res.2).take p.written.val = bytesD b msb (ds.take p.read.val)) ∧
  (ds.findIdx? (badD b) = none → (ctb && (trailD b msb ds).any id) = true → ∃ p : DecodePartial,
    res.1 = core.result.Result.Err p ∧ p.error.position.val = L - 1 ∧
    p.error.kind = DecodeKind.Trailing ∧
    p.read.val = (L - 1) / decLen b * decLen b ∧ p.written.val = (L - 1) / decLen b * encLen b) ∧
  (ds.findIdx? (badD b) = none → (ctb && (trailD b msb ds).any id) = false → ∃ n : Std.Usize,
    res.1 = core.result.Result.Ok n ∧ n.val = L * b / 8 ∧ vals res.2 = bytesD b msb ds)

/-- Specification of `decode_base_mut_a` on arbitrary input of valid length. -/
def dpe_BaseSpec (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize) : Prop :=
  ∀ input output : Slice Std.U8, input.length * bit.val % 8 < bit.val →
    output.length = input.length * bit.val / 8 → input.length ≤ Usize.max / 8 →
    adapted.decode_base_mut_a bit msb ctb vt input output ⦃ res =>
      dpe_basePost bit.val msb ctb (digits vt input) input.length res ⦄

theorem dpe_baseSpec_true (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) : dpe_BaseSpec bit msb true vt := by
  intro input output hval ho hl
  apply WP.spec_mono (decode_base_mut_a_gen bit msb vt hb1 hb2 input output hval ho hl)
  rintro res ⟨h1, h2, h3⟩
  refine ⟨h1, fun hn ht => ?_, fun hn ht => h3 hn (by simpa using ht)⟩
  obtain ⟨p, a, b, c, d, e, _⟩ := h2 hn (by simpa using ht)
  exact ⟨p, a, b, c, d, e⟩

/-! ## Padding check and closures -/

theorem dpe_check_pad_loop (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8) :
    ∀ i : Std.Usize, i.val ≤ countTrailing 130 (digits vt input) →
    adapted.check_pad_a_loop vt input i ⦃ c => c.val = countTrailing 130 (digits vt input) ⦄ := by
  intro i hi
  obtain ⟨hct1, hct2, hct3⟩ := dpe_ct_facts 130 (digits vt input)
  have hdl := digits_length vt input
  rw [hdl] at hct1 hct2 hct3
  unfold adapted.check_pad_a_loop
  apply loop.spec_decr_nat (measure := fun (c : Std.Usize) => input.length - c.val)
    (inv := fun c => c.val ≤ countTrailing 130 (digits vt input))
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
      have hidx' : input.length - 1 - c.val < input.val.length := by rw [← hi4v]; exact hidx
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
        have e5 : i5 = input.val[input.length - 1 - c.val]! := by
          rw [hi5]; simp [hi4v, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
        simp [hcast, ← e5, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl']
      have hdig : i7.val = (digits vt input)[input.length - 1 - c.val]! := by
        rw [hi7e, digits_getElem! vt input _ hidx']
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
      have hP : (PADDING : Std.U8).val = 130 := by unfold PADDING; rfl
      split
      · rename_i hp
        have h130 : i7.val = 130 := by rw [hp, hP]
        have hlt : c.val < countTrailing 130 (digits vt input) := by
          rcases Nat.lt_or_ge c.val (countTrailing 130 (digits vt input)) with h | h
          · exact h
          · exfalso
            have hce : c.val = countTrailing 130 (digits vt input) := by omega
            have := hct3 (by omega)
            rw [← hce, ← hdig] at this; exact this h130
        have hmx : c.val < Usize.max := by scalar_tac
        step as ⟨c1, hc1⟩
        exact ⟨by omega, by omega⟩
      · rename_i hp
        simp only [WP.spec_ok]
        by_contra hne
        have hlt : c.val < countTrailing 130 (digits vt input) := by omega
        have := hct2 c.val hlt
        rw [← hdig] at this
        exact hp (UScalar.eq_of_val_eq (by rw [this, hP]))
    · simp only [hcl, ite_false, ↓reduceIte, WP.spec_ok]
      have : input.length ≤ c.val := by have : ¬ c.val < (Slice.len input).val := hcl; omega
      omega
  · exact hi

theorem dpe_check_pad_a (bit : Std.Usize) (vt : Std.Array Std.U8 256#usize) (input : Slice Std.U8)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (hil : input.length = decLen bit.val) :
    adapted.check_pad_a bit vt input ⦃ r =>
      ((dpe_dataLen 130 (digits vt input) = 0 ∨ ¬validUnpadLen bit.val (dpe_dataLen 130 (digits vt input))) →
        ∃ e : Std.Usize, r = core.result.Result.Err e ∧ e.val = dpe_dataLen 130 (digits vt input)) ∧
      (¬(dpe_dataLen 130 (digits vt input) = 0 ∨ ¬validUnpadLen bit.val (dpe_dataLen 130 (digits vt input))) →
        ∃ q : Std.Usize, r = core.result.Result.Ok q ∧ q.val = dpe_dataLen 130 (digits vt input)) ⦄ := by
  have hlv : (Slice.len input).val = input.length := by simp [Slice.len, Slice.length]
  have hd8 : decLen bit.val ≤ 8 := (decLen_pos bit.val hb1 hb2).2
  have hdl := digits_length vt input
  have hct := (dpe_ct_facts 130 (digits vt input)).1
  rw [hdl] at hct
  have hL : dpe_dataLen 130 (digits vt input) = input.length - countTrailing 130 (digits vt input) := by
    unfold dpe_dataLen; rw [hdl]
  unfold adapted.check_pad_a
  step as ⟨i1, hi1⟩
  have hieq : Slice.len input = i1 := by apply UScalar.eq_of_val_eq; rw [hlv, hi1, hil]
  simp only [hieq, massert, decide_true, ite_true, bind_ok]
  apply WP.spec_bind (dpe_check_pad_loop vt input 0#usize (by simp)); intro c hc
  rw [← hieq]
  step as ⟨i4, hi4⟩
  have hi4v : i4.val = dpe_dataLen 130 (digits vt input) := by rw [hi4, hlv, hc, hL]
  have hvd : ∀ L, validUnpadLen bit.val L = true ↔ bit.val * L % 8 < bit.val := by
    intro L; simp [validUnpadLen, Nat.mul_comm]
  by_cases hpos : i4 > 0#usize
  · simp only [hpos, ite_true]
    have hp' : 0 < i4.val := by scalar_tac
    have hmx : bit.val * i4.val ≤ Usize.max := by
      have hU : 64 ≤ Usize.max := by scalar_tac
      have : i4.val ≤ 8 := by rw [hi4v, hL]; omega
      have := Nat.mul_le_mul hb2 this
      omega
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    by_cases hlt : i6 < bit
    · simp only [hlt, ite_true, WP.spec_ok]
      have : i6.val < bit.val := by scalar_tac
      rw [hi6, hi5, hi4v] at this
      have hv : validUnpadLen bit.val (dpe_dataLen 130 (digits vt input)) = true := (hvd _).mpr this
      refine ⟨fun h => ?_, fun _ => ⟨i4, rfl, hi4v⟩⟩
      rcases h with h | h
      · omega
      · exact absurd hv h
    · simp only [hlt, ite_false, ↓reduceIte, WP.spec_ok]
      have : ¬ i6.val < bit.val := fun h => hlt (by scalar_tac)
      rw [hi6, hi5, hi4v] at this
      have hv : ¬ validUnpadLen bit.val (dpe_dataLen 130 (digits vt input)) = true :=
        fun h => this ((hvd _).mp h)
      exact ⟨fun _ => ⟨i4, rfl, hi4v⟩, fun h => absurd (Or.inr hv) h⟩
  · simp only [hpos, ite_false, ↓reduceIte, WP.spec_ok]
    have h0 : i4.val = 0 := by
      have : ¬ i4.val > 0 := fun h => hpos (by scalar_tac)
      omega
    exact ⟨fun _ => ⟨i4, rfl, hi4v⟩, fun h => absurd (Or.inl (by omega)) h⟩

theorem dpe_pad_closure_spec (a b t : Std.Usize) (h : a.val + t.val ≤ Usize.max) :
    adapted.decode_pad_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
      (a, b) t ⦃ dp => dp.read = a ∧ dp.written = b ∧ dp.error.position.val = a.val + t.val ∧
        dp.error.kind = DecodeKind.Padding ⦄ := by
  unfold adapted.decode_pad_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
  step as ⟨i2, hi2⟩
  all_goals first
    | exact ⟨rfl, rfl, hi2, rfl⟩
    | (simp only [WP.spec_ok]; exact ⟨rfl, rfl, hi2, rfl⟩)

theorem dpe_pad_closure_1_spec (a b : Std.Usize) (dp : DecodePartial) (hr : dp.read.val = 0)
    (hw : dp.written.val = 0) (h : a.val + dp.error.position.val ≤ Usize.max) :
    adapted.decode_pad_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleDecodePartialDecodePartial.call_once
      (a, b) dp ⦃ r => r.read = a ∧ r.written = b ∧
        r.error.position.val = a.val + dp.error.position.val ∧ r.error.kind = dp.error.kind ⦄ := by
  have h1 : dp.read = 0#usize := by apply UScalar.eq_of_val_eq; rw [hr]; rfl
  have h2 : dp.written = 0#usize := by apply UScalar.eq_of_val_eq; rw [hw]; rfl
  unfold adapted.decode_pad_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleDecodePartialDecodePartial.call_once
  simp only [h1, h2, massert, ite_true, bind_ok]
  step as ⟨i2, hi2⟩
  all_goals first
    | exact ⟨rfl, rfl, hi2, rfl⟩
    | (simp only [WP.spec_ok]; exact ⟨rfl, rfl, hi2, rfl⟩)

/-! ## The padded loop -/

/-- ACTUAL BEHAVIOUR of `decode_pad_mut_a` (not the specification) on digits `ds` of `N`
blocks: either all blocks succeed (`Ok` with their concatenated output), or block `K` is the
first failing block, `read`/`written` are at its start, the output holds the bytes of the
blocks before it, and the error is the one of `dpe_blockD` on block `K`. -/
def dpe_padPost (b : Nat) (msb ctb : Bool) (ds : List Nat) (N : Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8) : Prop :=
  (∃ n : Std.Usize, ∃ x, res.1 = core.result.Result.Ok n ∧
    seqBlocks (dpe_blocksD b msb ctb ds N) = .ok x ∧ n.val = x.length ∧ (vals res.2).take x.length = x) ∨
  (∃ p : DecodePartial, ∃ K o, res.1 = core.result.Result.Err p ∧ K < N ∧
    seqBlocks (dpe_blocksD b msb ctb ds K) = .ok o ∧
    dpe_blockD b msb ctb (dpe_blockAt (decLen b) ds K) (K * decLen b) =
      .err (kindOf p.error.kind) p.error.position.val ∧
    p.read.val = K * decLen b ∧ p.written.val = o.length ∧ (vals res.2).take o.length = o)

set_option maxHeartbeats 1600000 in
theorem dpe_pad_loop (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (HB : dpe_BaseSpec bit msb ctb vt)
    (input output : Slice Std.U8) (N : Nat) (hinl : input.length = decLen bit.val * N)
    (ho : output.length = encLen bit.val * N) (hl : input.length ≤ Usize.max / 8)
    (e d : Std.Usize) (he : e.val = encLen bit.val) (hd : d.val = decLen bit.val) :
    ∀ (out : Slice Std.U8) (ip op oe : Std.Usize) (i : Nat) (o : List Nat),
    i ≤ N → ip.val = decLen bit.val * i →
    seqBlocks (dpe_blocksD bit.val msb ctb (digits vt input) i) = .ok o →
    op.val = o.length → o.length ≤ encLen bit.val * i → oe.val = o.length + encLen bit.val * (N - i) →
    out.length = output.length → (vals out).take o.length = o →
    adapted.decode_pad_mut_a_loop bit msb ctb vt input out e d ip op oe ⦃ res =>
      dpe_padPost bit.val msb ctb (digits vt input) N res ⦄ := by
  intro out ip op oe i0 o0 hiN0 hip0 hseq0 hop0 hol0 hoe0 hout0 hpre0
  have hsz := block_sizes bit.val hb1 hb2
  have hdl8 := decLen_pos bit.val hb1 hb2
  have hU := usize_max_ge_64
  have hdsl := digits_length vt input
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hlmax : input.length ≤ Usize.max := by have := input.property; simpa [Slice.length] using this
  have homax : output.length ≤ Usize.max := by have := output.property; simpa [Slice.length] using this
  have hencd : encLen bit.val ≤ decLen bit.val := by
    have := hsz.1
    have : bit.val * decLen bit.val ≤ 6 * decLen bit.val := Nat.mul_le_mul_right _ hb2
    omega
  unfold adapted.decode_pad_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice Std.U8 × Std.Usize × Std.Usize × Std.Usize) => input.length - q.2.1.val)
    (inv := fun q => ∃ i o, i ≤ N ∧ q.2.1.val = decLen bit.val * i ∧
      seqBlocks (dpe_blocksD bit.val msb ctb (digits vt input) i) = .ok o ∧ q.2.2.1.val = o.length ∧
      o.length ≤ encLen bit.val * i ∧ q.2.2.2.val = o.length + encLen bit.val * (N - i) ∧
      q.1.length = output.length ∧ (vals q.1).take o.length = o)
  · rintro ⟨out', ip', op', oe'⟩ ⟨i, o, hiN, hip, hseq, hop, hol, hoe, hout, hpre⟩
    simp only at hip hop hoe hout hpre
    unfold adapted.decode_pad_mut_a_loop.body
    simp only []
    by_cases hiN' : i = N
    · subst hiN'
      have hnl : ¬ ip' < input.len := by
        intro h; have : ip'.val < input.len.val := h; rw [hilv, hip, hinl] at this; omega
      have hma : (decide (ip' < input.len) || decide (ip' = input.len)) = true := by
        have : ip' = input.len := by apply UScalar.eq_of_val_eq; rw [hip, hilv, hinl]
        simp [this]
      rw [hma]; simp only [massert, ite_true, bind_ok]
      rw [if_neg hnl]
      have heq : op' = oe' := by apply UScalar.eq_of_val_eq; rw [hop, hoe]; simp
      simp only [heq, decide_true, ite_true, bind_ok, WP.spec_ok]
      exact Or.inl ⟨oe', o, rfl, hseq, by rw [hoe]; simp, hpre⟩
    · have hiN2 : i < N := by omega
      have hlt : ip' < input.len := by
        have : ip'.val < input.len.val := by
          rw [hip, hilv, hinl]; exact Nat.mul_lt_mul_of_pos_left hiN2 hdl8.1
        exact this
      have hma : (decide (ip' < input.len) || decide (ip' = input.len)) = true := by simp [hlt]
      rw [hma]; simp only [massert, ite_true, bind_ok]
      rw [if_pos hlt]
      have hNi : N - i = (N - i - 1) + 1 := by omega
      have hencN : encLen bit.val * i + encLen bit.val * (N - i) = encLen bit.val * N := by
        rw [← Nat.mul_add]; congr 1; omega
      have hdecN : decLen bit.val * i + decLen bit.val * (N - i) = decLen bit.val * N := by
        rw [← Nat.mul_add]; congr 1; omega
      step as ⟨sIn, hsIn, hsInl⟩
      have hdsIn : digits vt sIn = (digits vt input).drop (decLen bit.val * i) := by
        unfold digits vals; rw [hsIn, hip]; simp [List.map_drop]
      have hsInl' : sIn.length = decLen bit.val * (N - i) := by rw [hsInl, hip, hinl]; omega
      have hoe1 : oe'.val ≤ out'.length := by rw [hout, ho, hoe]; omega
      step as ⟨sOut, back, hsOut, hsOutl, hback⟩
      have hsOutl' : sOut.length = encLen bit.val * (N - i) := by rw [hsOutl, hoe, hop]; omega
      obtain ⟨hfl1, hfl2⟩ := dpe_full_len bit.val hb1 hb2 (N - i)
      have hdb := HB sIn sOut (by rw [hsInl', hfl1]; omega) (by rw [hsInl', hfl2, hsOutl'])
        (by rw [hsInl]; omega)
      step with hdb as ⟨rr, s2, hbp⟩
      obtain ⟨c1, c2, c3⟩ := hbp
      rw [hdsIn] at c1 c2 c3
      have hvback : vals (back s2) = (vals out').setSlice! op'.val (vals s2) := by
        unfold vals; rw [hback]; simp [List.map_setSlice!]
      have hbl : (back s2).length = output.length := by
        rw [← vals_length, hvback, List.length_setSlice!, vals_length, hout]
      have hdrl : ((digits vt input).drop (decLen bit.val * i)).length = decLen bit.val * (N - i) := by
        rw [List.length_drop, hdsl, hinl]; omega
      cases hfi : ((digits vt input).drop (decLen bit.val * i)).findIdx? (badD bit.val) with
      | none =>
        have hall := (findIdx_none_iff _ _).mp hfi
        have htr0 := (trailD_full bit.val hb1 hb2 msb _ (N - i) hdrl).1
        have htr : (ctb && (trailD bit.val msb ((digits vt input).drop (decLen bit.val * i))).any id) = false := by
          rw [htr0]; simp
        obtain ⟨n, hn, hnv, hs2⟩ := c3 hfi htr
        have hbyl : (bytesD bit.val msb ((digits vt input).drop (decLen bit.val * i))).length =
            encLen bit.val * (N - i) := by
          rw [dpe_bytesD_length, hdrl, hfl2]
        rw [hn]
        split
        · rename_i i7 hi7
          cases hi7
          have hmx2 : op'.val + n.val ≤ Usize.max := by
            rw [hop, hnv, hsInl', hfl2]; omega
          step as ⟨i9, hi9⟩
          have he9 : i9 = oe' := by
            apply UScalar.eq_of_val_eq; rw [hi9, hop, hnv, hsInl', hfl2, hoe]
          simp only [massert, decide_true, ite_true, bind_ok, he9, WP.spec_ok]
          have hgood : ∀ k < decLen bit.val * (N - i), (digits vt input)[decLen bit.val * i + k]! < 2 ^ bit.val := by
            intro k hk
            rw [← getElem!_drop', list_getElem!_eq _ _ (by rw [hdrl]; exact hk)]
            exact hall _ (List.getElem_mem _)
          have hsg := dpe_seq_good bit.val hb1 hb2 msb ctb (digits vt input) i o hseq (N - i)
            (by rw [hdsl, hinl]; exact Nat.mul_le_mul_left _ (by omega)) hgood
          rw [show i + (N - i) = N by omega, List.take_of_length_le (by rw [hdrl])] at hsg
          refine Or.inl ⟨oe', _, rfl, hsg, ?_, ?_⟩
          · rw [hoe, List.length_append, hbyl]
          · rw [hvback, List.length_append, hbyl, ← hop, ← hbyl, ← hs2]
            rw [List.take_append_drop] at *
            have hs2l : (vals s2).length = encLen bit.val * (N - i) := by rw [hs2, hbyl]
            have := dpe_take_setSlice (vals out') (vals s2) op'.val (vals s2).length le_rfl
              (by rw [vals_length, hout, ho, hs2l, hop]; omega)
            rw [this, List.take_of_length_le (le_refl _), hop, hpre]
        · rename_i dp hdp; cases hdp
      | some j =>
        obtain ⟨p, hp, hpos, hkind, hread, hwrit, htake⟩ := c1 j hfi
        obtain ⟨hjL, hjbad, hjgood⟩ := findIdx_some_lt _ _ j hfi
        rw [hdrl] at hjL
        have hK : j / decLen bit.val < N - i := by
          rw [Nat.div_lt_iff_lt_mul hdl8.1]; rw [Nat.mul_comm]; exact hjL
        generalize hKdef : j / decLen bit.val = K at hK hread hwrit htake
        have hKd : decLen bit.val * K ≤ j := by rw [← hKdef, Nat.mul_comm]; exact Nat.div_mul_le_self _ _
        have hjK : j < decLen bit.val * K + decLen bit.val := by
          rw [← hKdef]; have := Nat.lt_mul_div_succ j hdl8.1; rw [Nat.mul_comm, Nat.mul_succ] at this; omega
        have hI : i + K < N := by omega
        -- the good blocks before the failing one
        obtain ⟨_, hpxl, _⟩ := prefix_setup bit.val hb1 hb2 msb ((digits vt input).drop (decLen bit.val * i)) K
          (by rw [hdrl]; exact Nat.mul_le_mul_left _ (by omega)) (fun k hk => hjgood k (by omega))
        have hgoodK : ∀ k < decLen bit.val * K, (digits vt input)[decLen bit.val * i + k]! < 2 ^ bit.val := by
          intro k hk; rw [← getElem!_drop']; exact hjgood k (by omega)
        have hseqI := dpe_seq_good bit.val hb1 hb2 msb ctb (digits vt input) i o hseq K
          (by rw [hdsl, hinl]; exact Nat.mul_le_mul_left _ (by omega)) hgoodK
        generalize ho1 : o ++ bytesD bit.val msb (((digits vt input).drop (decLen bit.val * i)).take
          (decLen bit.val * K)) = o1 at hseqI
        have ho1l : o1.length = o.length + encLen bit.val * K := by rw [← ho1, List.length_append, hpxl]
        rw [hp]
        split
        · contradiction
        rename_i dp' hdp'
        cases hdp'
        have hmx1 : ip'.val + p.read.val ≤ Usize.max := by rw [hip, hread]; nlinarith
        step as ⟨i7, hi7⟩
        have hi7v : i7.val = decLen bit.val * (i + K) := by rw [hi7, hip, hread]; ring
        have hmx2 : op'.val + p.written.val ≤ Usize.max := by
          have : encLen bit.val * K ≤ encLen bit.val * (N - i) := Nat.mul_le_mul_left _ (by omega)
          rw [hop, hwrit]; nlinarith
        step as ⟨i8, hi8⟩
        have hi8v : i8.val = o1.length := by rw [hi8, hop, hwrit, ho1l]; ring
        have hIN : decLen bit.val * (i + K) + decLen bit.val ≤ input.length := by
          rw [hinl]; have := Nat.mul_le_mul_left (decLen bit.val) (show i + K + 1 ≤ N by omega)
          rw [Nat.mul_add, Nat.mul_one] at this; rw [Nat.mul_add]; omega
        have hmx3 : i7.val + d.val ≤ Usize.max := by rw [hi7v, hd]; omega
        step as ⟨i9, hi9⟩
        have hi9v : i9.val = decLen bit.val * (i + K) + decLen bit.val := by rw [hi9, hi7v, hd]
        step as ⟨s3, hs3, hs3l⟩
        have hds3 : digits vt s3 = dpe_blockAt (decLen bit.val) (digits vt input) (i + K) := by
          unfold digits dpe_blockAt
          rw [vals_slice input s3 _ _ hs3, hi7v, hi9v,
            show decLen bit.val * (i + K) + decLen bit.val - decLen bit.val * (i + K) = decLen bit.val by omega,
            Nat.mul_comm (i + K)]
          simp [List.map_drop, List.map_take]
        have hblkl : (dpe_blockAt (decLen bit.val) (digits vt input) (i + K)).length = decLen bit.val := by
          unfold dpe_blockAt; rw [List.length_take, List.length_drop, hdsl, Nat.mul_comm (i + K)]; omega
        have hs3len : s3.length = decLen bit.val := by rw [← digits_length vt s3, hds3, hblkl]
        generalize hblk : dpe_blockAt (decLen bit.val) (digits vt input) (i + K) = blk at hds3 hblkl
        -- output prefix after the first attempt
        have hwl : p.written.val ≤ (vals s2).length := by
          have := congrArg List.length htake
          rw [List.length_take, dpe_bytesD_length, List.length_take, hread, hdrl] at this
          have e1 : min (K * decLen bit.val) (decLen bit.val * (N - i)) = K * decLen bit.val := by
            apply Nat.min_eq_left; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
          rw [e1, Nat.mul_comm K, (dpe_full_len bit.val hb1 hb2 K).2] at this
          rw [hwrit, Nat.mul_comm]; omega
        have hpre1 : (vals (back s2)).take o1.length = o1 := by
          rw [hvback, ← hi8v, hi8, dpe_take_setSlice _ _ _ _ hwl (by
            rw [vals_length, hout, ho, hop, hwrit]
            have : encLen bit.val * K ≤ encLen bit.val * (N - i) := Nat.mul_le_mul_left _ (by omega)
            nlinarith), htake, hop, hpre, hread, ← ho1, Nat.mul_comm K]
        apply WP.spec_bind (dpe_check_pad_a bit vt s3 hb1 hb2 hs3len); intro r1 hr1
        rw [hds3] at hr1
        obtain ⟨hr1a, hr1b⟩ := hr1
        by_cases hbadL : dpe_dataLen 130 blk = 0 ∨ ¬validUnpadLen bit.val (dpe_dataLen 130 blk)
        · -- the padding check fails
          obtain ⟨ce, rfl, hce⟩ := hr1a hbadL
          erw [map_err_err_eq]
          have hLle : dpe_dataLen 130 blk ≤ decLen bit.val := by unfold dpe_dataLen; omega
          have hcm : i7.val + ce.val ≤ Usize.max := by rw [hi7v, hce]; omega
          step with (dpe_pad_closure_spec i7 i8 ce hcm) as ⟨dp2, hdp2r, hdp2w, hdp2p, hdp2k⟩
          rw [branch_err_eq, bind_ok]
          split
          · rename_i h; cases h
          rename_i r4 h
          cases h
          rw [from_residual_err_eq, bind_ok, WP.spec_ok]
          refine Or.inr ⟨dp2, i + K, o1, rfl, hI, hseqI, ?_, ?_, ?_, hpre1⟩
          · rw [hblk, hdp2k, hdp2p, hi7v, hce]
            unfold dpe_blockD; rw [if_pos hbadL]
            simp only [kindOf, Nat.mul_comm (i + K)]
          · rw [hdp2r, hi7v, Nat.mul_comm]
          · rw [hdp2w, hi8v]
        · -- the padding check passes
          obtain ⟨q, rfl, hqv⟩ := hr1b hbadL
          erw [map_err_ok_eq]
          rw [bind_ok, branch_ok_eq, bind_ok]
          split
          · rename_i q' hq'
            cases hq'
            have hLle : dpe_dataLen 130 blk ≤ decLen bit.val := by unfold dpe_dataLen; omega
            have hL0 : 0 < dpe_dataLen 130 blk := by
              rcases Nat.eq_zero_or_pos (dpe_dataLen 130 blk) with h | h
              · exact absurd (Or.inl h) hbadL
              · exact h
            have hLv : dpe_dataLen 130 blk * bit.val % 8 < bit.val := by
              have : validUnpadLen bit.val (dpe_dataLen 130 blk) = true := by
                by_contra h; exact hbadL (Or.inr h)
              simpa [validUnpadLen] using this
            have hql : q.val ≤ Usize.max / 8 := by rw [hqv]; have := hdl8.2; omega
            step with (decode_base_len_ok bit q hb1 hb2 (dpe_dataLen 130 blk * bit.val / 8)
              (by rw [hqv]; unfold encodedLenBase; exact (ceil_valid _ _ hb1 hLv).symm) hql)
              as ⟨r3, o', hr3, hov⟩
            rw [hr3]
            split
            · rename_i o2 ho2
              cases ho2
              have hol' : dpe_dataLen 130 blk * bit.val / 8 ≤ encLen bit.val := by
                have := (dpe_full_len bit.val hb1 hb2 1).2
                rw [Nat.mul_one, Nat.mul_one] at this
                rw [← this]; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hLle)
              have hmx4 : i7.val + q.val ≤ Usize.max := by rw [hi7v, hqv]; omega
              step as ⟨i12, hi12⟩
              have hi12v : i12.val = decLen bit.val * (i + K) + dpe_dataLen 130 blk := by rw [hi12, hi7v, hqv]
              step as ⟨s4, hs4, hs4l⟩
              have hds4 : digits vt s4 = blk.take (dpe_dataLen 130 blk) := by
                rw [← hblk]
                unfold digits dpe_blockAt
                rw [vals_slice input s4 _ _ hs4, hi7v, hi12v,
                  show decLen bit.val * (i + K) + dpe_dataLen 130 blk - decLen bit.val * (i + K) =
                    dpe_dataLen 130 blk by omega, Nat.mul_comm (i + K)]
                simp [List.map_drop, List.map_take, List.take_take]
                omega
              have hs4len : s4.length = dpe_dataLen 130 blk := by
                rw [← digits_length vt s4, hds4, List.length_take]; omega
              have hmx5 : i8.val + o'.val ≤ Usize.max := by
                rw [hi8v, hov, ho1l]
                have : encLen bit.val * K + encLen bit.val ≤ encLen bit.val * (N - i) := by
                  have := Nat.mul_le_mul_left (encLen bit.val) (show K + 1 ≤ N - i by omega)
                  rw [Nat.mul_add, Nat.mul_one] at this; exact this
                omega
              step as ⟨i13, hi13⟩
              have hi13v : i13.val = o1.length + dpe_dataLen 130 blk * bit.val / 8 := by
                rw [hi13, hi8v, hov]
              have hi13le : i13.val ≤ (back s2).length := by
                rw [hbl, hi13v, ho1l, ho]
                have : encLen bit.val * K + encLen bit.val ≤ encLen bit.val * (N - i) := by
                  have := Nat.mul_le_mul_left (encLen bit.val) (show K + 1 ≤ N - i by omega)
                  rw [Nat.mul_add, Nat.mul_one] at this; exact this
                omega
              step as ⟨s5, back1, hs5, hs5l, hback1⟩
              have hs5len : s5.length = dpe_dataLen 130 blk * bit.val / 8 := by
                rw [hs5l, hi13v, hi8v]; omega
              have hdb2 := HB s4 s5 (by rw [hs4len]; exact hLv) (by rw [hs4len, hs5len])
                (by rw [hs4len]; have := hdl8.2; omega)
              step with hdb2 as ⟨r4, s6, hbp2⟩
              obtain ⟨d1, d2, d3⟩ := hbp2
              rw [hds4, hs4len] at d1 d2 d3
              have hvback1 : vals (back1 s6) = (vals (back s2)).setSlice! i8.val (vals s6) := by
                unfold vals; rw [hback1]; simp [List.map_setSlice!]
              have hpre2 : (vals (back1 s6)).take o1.length = o1 := by
                rw [hvback1, ← hi8v, de_take_setSlice_le _ _ _ _ le_rfl, hi8v, hpre1]
              cases hfi2 : (blk.take (dpe_dataLen 130 blk)).findIdx? (badD bit.val) with
              | some j2 =>
                obtain ⟨p2, hp2, hpos2, hkind2, hread2, hwrit2, _⟩ := d1 j2 hfi2
                obtain ⟨hj2L, _, _⟩ := findIdx_some_lt _ _ j2 hfi2
                rw [List.length_take] at hj2L
                have hj20 : j2 / decLen bit.val = 0 := Nat.div_eq_of_lt (by omega)
                rw [hp2]
                erw [map_err_err_eq]
                have hcm : i7.val + p2.error.position.val ≤ Usize.max := by rw [hi7v, hpos2]; omega
                step with (dpe_pad_closure_1_spec i7 i8 p2 (by rw [hread2, hj20]; simp)
                  (by rw [hwrit2, hj20]; simp) hcm) as ⟨dp4, hdp4r, hdp4w, hdp4p, hdp4k⟩
                rw [branch_err_eq, bind_ok]
                split
                · rename_i h; cases h
                rename_i r6 h
                cases h
                rw [from_residual_err_eq, bind_ok, WP.spec_ok]
                refine Or.inr ⟨dp4, i + K, o1, rfl, hI, hseqI, ?_, ?_, ?_, hpre2⟩
                · rw [hblk, hdp4k, hkind2, hdp4p, hi7v, hpos2]
                  unfold dpe_blockD; rw [if_neg hbadL, hfi2]
                  simp only [kindOf, Nat.mul_comm (i + K)]
                · rw [hdp4r, hi7v, Nat.mul_comm]
                · rw [hdp4w, hi8v]
              | none =>
                cases htr2 : (ctb && (trailD bit.val msb (blk.take (dpe_dataLen 130 blk))).any id) with
                | true =>
                  obtain ⟨p2, hp2, hpos2, hkind2, hread2, hwrit2⟩ := d2 hfi2 htr2
                  have hj20 : (dpe_dataLen 130 blk - 1) / decLen bit.val = 0 := Nat.div_eq_of_lt (by omega)
                  rw [hp2]
                  erw [map_err_err_eq]
                  have hcm : i7.val + p2.error.position.val ≤ Usize.max := by rw [hi7v, hpos2]; omega
                  step with (dpe_pad_closure_1_spec i7 i8 p2 (by rw [hread2, hj20]; simp)
                    (by rw [hwrit2, hj20]; simp) hcm) as ⟨dp4, hdp4r, hdp4w, hdp4p, hdp4k⟩
                  rw [branch_err_eq, bind_ok]
                  split
                  · rename_i h; cases h
                  rename_i r6 h
                  cases h
                  rw [from_residual_err_eq, bind_ok, WP.spec_ok]
                  refine Or.inr ⟨dp4, i + K, o1, rfl, hI, hseqI, ?_, ?_, ?_, hpre2⟩
                  · rw [hblk, hdp4k, hkind2, hdp4p, hi7v, hpos2]
                    unfold dpe_blockD; rw [if_neg hbadL, hfi2]
                    simp only [htr2, ite_true, kindOf, Nat.mul_comm (i + K)]
                    congr 1; omega
                  · rw [hdp4r, hi7v, Nat.mul_comm]
                  · rw [hdp4w, hi8v]
                | false =>
                  obtain ⟨n2, hn2, hn2v, hs6⟩ := d3 hfi2 htr2
                  rw [hn2]
                  erw [map_err_ok_eq]
                  rw [bind_ok, branch_ok_eq, bind_ok]
                  split
                  · rename_i n3 hn3
                    cases hn3
                    have hno : n2 = o' := by apply UScalar.eq_of_val_eq; rw [hn2v, hov]
                    simp only [hno, decide_true, massert, ite_true, bind_ok]
                    have hmx6 : o'.val ≤ e.val := by rw [hov, he]; exact hol'
                    step as ⟨i15, hi15⟩
                    have hmx7 : i15.val ≤ oe'.val := by
                      rw [hi15, he, hoe]
                      have : encLen bit.val ≤ encLen bit.val * (N - i) := by
                        have := Nat.mul_le_mul_left (encLen bit.val) (show 1 ≤ N - i by omega)
                        rw [Nat.mul_one] at this; exact this
                      omega
                    step as ⟨i16, hi16⟩
                    have hbyl2 : (bytesD bit.val msb (blk.take (dpe_dataLen 130 blk))).length =
                        dpe_dataLen 130 blk * bit.val / 8 := by
                      rw [dpe_bytesD_length, List.length_take]; congr 2; omega
                    have hseqI1 : seqBlocks (dpe_blocksD bit.val msb ctb (digits vt input) (i + K + 1)) =
                        .ok (o1 ++ bytesD bit.val msb (blk.take (dpe_dataLen 130 blk))) := by
                      rw [dpe_blocksD_succ, hblk]
                      apply dpe_seq_append_ok _ _ _ _ hseqI
                      have : dpe_blockD bit.val msb ctb blk ((i + K) * decLen bit.val) =
                          .ok (bytesD bit.val msb (blk.take (dpe_dataLen 130 blk))) := by
                        unfold dpe_blockD; rw [if_neg hbadL, hfi2]; simp [htr2]
                      rw [this]; simp [seqBlocks]
                    refine ⟨⟨i + K + 1, o1 ++ bytesD bit.val msb (blk.take (dpe_dataLen 130 blk)),
                      by omega, by rw [hi9v]; ring, hseqI1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
                    · rw [hi13v, List.length_append, hbyl2]
                    · rw [List.length_append, hbyl2, ho1l, Nat.mul_add, Nat.mul_add, Nat.mul_one]
                      have : encLen bit.val * K ≤ encLen bit.val * K := le_rfl
                      omega
                    · rw [hi16, hi15, he, hoe, List.length_append, hbyl2, ho1l, hov]
                      have e1 : encLen bit.val * (N - i) =
                          encLen bit.val * K + encLen bit.val + encLen bit.val * (N - (i + K + 1)) := by
                        rw [show N - i = K + 1 + (N - (i + K + 1)) by omega]; ring
                      omega
                    · have := hback1 s6
                      simp [Slice.length] at this ⊢
                      rw [← vals_length (back1 s6)] at *
                      rw [hvback1, List.length_setSlice!, vals_length, hbl]
                    · have hs6l : (vals s6).length = dpe_dataLen 130 blk * bit.val / 8 := by rw [hs6, hbyl2]
                      rw [hvback1, List.length_append, hbyl2, ← hs6l, ← hi8v,
                        take_setSlice _ _ _ (by rw [vals_length, hs6l, ← hi13v]; exact hi13le),
                        hi8v, hpre1, hs6]
                    · rw [hi9v, hip]
                      have := Nat.mul_le_mul_left (decLen bit.val) (show i + K + 1 ≤ N by omega)
                      rw [hinl]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
                      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
                      have := hdl8.1
                      omega
                  · contradiction
            · contradiction
          · contradiction
  · exact ⟨i0, o0, hiN0, hip0, hseq0, hop0, hol0, hoe0, hout0, hpre0⟩

/-- `decode_pad_mut_a` with padding, on any input whose length is a multiple of the block size
and a buffer of the documented size: the actual block-wise behaviour `dpe_padPost`. -/
theorem dpe_decode_pad_mut_a (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (HB : dpe_BaseSpec bit msb ctb vt)
    (input output : Slice Std.U8) (hdiv : input.length % decLen bit.val = 0)
    (ho : output.length = input.length / decLen bit.val * encLen bit.val)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_pad_mut_a bit msb ctb vt true input output ⦃ res =>
      dpe_padPost bit.val msb ctb (digits vt input) (input.length / decLen bit.val) res ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdl8 := decLen_pos bit.val hb1 hb2
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hinl : input.length = decLen bit.val * (input.length / decLen bit.val) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)).symm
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
  exact dpe_pad_loop bit msb ctb vt hb1 hb2 HB input output _ hinl (by rw [ho, Nat.mul_comm]) hl e d he hd
    output 0#usize 0#usize output.len 0 [] (by omega) (by simp) (by simp [dpe_blocksD, seqBlocks])
    (by simp) (by simp) (by rw [holv, Nat.mul_comm]; simp) rfl (by simp)

end DataEncodingProofs
