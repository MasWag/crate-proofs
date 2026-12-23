/-
  Finding DE-002, checked on the adapted model: for `BASE64` and the input `"!==="`, the adapted
  `decode_mut_adapted` returns `Err` with a `Padding` error at position 1 (read 0, written 0),
  while the specification model `Params.decode` gives a `Symbol` error at position 0. This
  refutes the C-DEC-MUT-ERR instance (strong form) for this padded constant and input.
-/
import Proofs.DecodeErr
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- The input `"!==="`. -/
def de002Input : List Nat := [33, 61, 61, 61]

theorem de002_ascii : ascii "!===" = de002Input := by decide

/-- The model rejects `"!==="` with `Symbol` at position 0. -/
theorem de002_model : DataEncodingSpec.BASE64.decode de002Input = .err .symbol 0 := by decide

/-- One instance of C-DEC-MUT-ERR (strong form): every model error is reported with the same
kind and position. -/
def decMutErrInst (P : Params) (input : List Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8) : Prop :=
  ∀ k q, P.decode input = .err k q → ∃ pe : DecodePartial,
    res.1 = core.result.Result.Err pe ∧ pe.error.position.val = q ∧ kindOf pe.error.kind = k

theorem vals_getD_val (s : Slice Std.U8) (k : Nat) (hk : k < s.val.length) :
    (s.val[k]).val = (vals s).getD k 0 := by
  simp [vals, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem de002_check_pad_loop (vt : Std.Array Std.U8 256#usize) (s : Slice Std.U8)
    (hs : vals s = de002Input) (h33 : vtf vt 33 = 128) (h61 : vtf vt 61 = 130) (i : Std.Usize)
    (hi : i.val ≤ 3) : adapted.check_pad_a_loop vt s i ⦃ r => r.val = 3 ⦄ := by
  have hsl : s.val.length = 4 := by
    have := congrArg List.length hs; simp [vals] at this; simpa [de002Input] using this
  have hlen : (Slice.len s).val = 4 := by simp [Slice.len, Slice.length, hsl]
  have hP : (PADDING : Std.U8).val = 130 := by unfold PADDING; rfl
  unfold adapted.check_pad_a_loop
  apply loop.spec_decr_nat (measure := fun (j : Std.Usize) => 4 - j.val) (inv := fun j => j.val ≤ 3)
  · intro j hj
    unfold adapted.check_pad_a_loop.body
    have hlt : j < Slice.len s := by scalar_tac
    simp only [hlt, ite_true]
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = 3 - j.val := by rw [hi4, hi3, hlen]
    have hi4l : i4.val < s.val.length := by rw [hi4v, hsl]; omega
    step as ⟨i5, hi5⟩
    have hi5v : i5.val = de002Input.getD (3 - j.val) 0 := by
      rw [hi5, vals_getD_val s _ hi4l, hs, hi4v]
    simp only [lift, bind_ok]
    have hi5b : i5.val < 256 := by have := i5.hBounds; simpa using this
    have hcast : (UScalar.cast UScalarTy.Usize i5).val = i5.val := by
      simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by omega : i5.val < 2 ^ 32))]
    have hidx : (UScalar.cast UScalarTy.Usize i5).val < vt.length := by
      rw [hcast]; simp [Std.Array.length]; omega
    step as ⟨i7, hi7⟩
    have hi7v : i7.val = vtf vt (de002Input.getD (3 - j.val) 0) := by
      have hvl : i5.val < vt.val.length := by
        have := hidx; rw [hcast] at this; simpa [Std.Array.length] using this
      have e : i7 = vt.val[i5.val]! := by
        rw [hi7]; simp [hcast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl]
      rw [e, ← hi5v]; rfl
    by_cases hj3 : j.val = 3
    · have h128 : i7.val = 128 := by rw [hi7v, hj3]; exact h33
      have hne : ¬ i7 = PADDING := fun h => by rw [h, hP] at h128; omega
      simp only [hne, ite_false, WP.spec_ok]
      exact hj3
    · have h130 : i7.val = 130 := by
        rw [hi7v]
        have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases this with h | h | h <;> simp [h, de002Input, h61]
      have heq : i7 = PADDING := UScalar.eq_of_val_eq (by rw [h130, hP])
      simp only [heq, ite_true]
      step as ⟨i8, hi8⟩
      exact ⟨by omega, by omega⟩
  · exact hi

theorem de002_check_pad (bit : Std.Usize) (hb : bit.val = 6) (vt : Std.Array Std.U8 256#usize)
    (s : Slice Std.U8) (hs : vals s = de002Input) (h33 : vtf vt 33 = 128) (h61 : vtf vt 61 = 130) :
    adapted.check_pad_a bit vt s ⦃ r => ∃ u : Std.Usize, r = core.result.Result.Err u ∧ u.val = 1 ⦄ := by
  have hsl : s.val.length = 4 := by
    have := congrArg List.length hs; simp [vals] at this; simpa [de002Input] using this
  have hlen : (Slice.len s).val = 4 := by simp [Slice.len, Slice.length, hsl]
  unfold adapted.check_pad_a
  step as ⟨d, hd⟩
  have hde : Slice.len s = d := by apply UScalar.eq_of_val_eq; rw [hlen, hd, hb]; decide
  simp only [hde, massert, decide_true, ite_true, bind_ok]
  step with (de002_check_pad_loop vt s hs h33 h61 0#usize (by simp)) as ⟨c, hc⟩
  have hdv : d.val = 4 := by rw [hd, hb]; decide
  step as ⟨i4, hi4⟩
  have hi4v : i4.val = 1 := by rw [hi4, hdv, hc]
  have hpos : i4 > 0#usize := by scalar_tac
  simp only [hpos, ite_true]
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hi6v : i6.val = 6 := by rw [hi6, hi5, hb, hi4v]
  have hnlt : ¬ (i6 < bit) := by scalar_tac
  simp only [hnlt, ite_false, WP.spec_ok]
  exact ⟨i4, rfl, hi4v⟩

theorem de002_pad_closure (a w u : Std.Usize) (h : a.val + u.val ≤ Usize.max) :
    adapted.decode_pad_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once (a, w) u
      ⦃ pe => pe.read = a ∧ pe.written = w ∧ pe.error.position.val = a.val + u.val ∧
        pe.error.kind = DecodeKind.Padding ⦄ := by
  unfold adapted.decode_pad_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
  step as ⟨i2, hi2⟩
  all_goals (try simp only [WP.spec_ok])
  all_goals (try exact ⟨rfl, rfl, hi2, rfl⟩)
  all_goals (try exact hi2)

theorem de002_pad_len (b len : Std.Usize) (hb : b.val = 6) (hl : len.val = 4) :
    adapted.decode_pad_len_a b true len ⦃ r => ∃ k : Std.Usize, r = core.result.Result.Ok k ∧ k.val = 3 ⦄ := by
  have hU : 64 ≤ Usize.max := by scalar_tac
  unfold adapted.decode_pad_len_a
  apply WP.spec_bind (decode_wrap_len_a_spec b true len (by omega) (by omega) (by rw [hl]; omega))
  rintro ⟨i, i1⟩ hi'
  simp only [ite_true] at hi'
  obtain ⟨hi1, hi2⟩ := hi'
  rw [hb, hl] at hi1 hi2
  have hie : i = len := UScalar.eq_of_val_eq (by rw [hi1, hl]; decide)
  show (if i = len then ok (core.result.Result.Ok i1 : core.result.Result Std.Usize DecodeError)
    else ok (core.result.Result.Err ({ position := i, kind := DecodeKind.Length } : DecodeError))) ⦃ r =>
      ∃ k : Std.Usize, r = core.result.Result.Ok k ∧ k.val = 3 ⦄
  rw [if_pos hie, WP.spec_ok]
  exact ⟨i1, rfl, by rw [hi2]; decide⟩

set_option maxHeartbeats 800000 in
/-- The adapted decoder on `BASE64` and `"!==="`: `Err` with `Padding` at position 1. -/
theorem de002_adapted (input output : Slice Std.U8) (hin : vals input = de002Input)
    (ho : output.length = 3) :
    adapted.Encoding.decode_mut_adapted BASE64_IMPL input output ⦃ res =>
      ∃ pe : DecodePartial, res.1 = core.result.Result.Err pe ∧ pe.read.val = 0 ∧
        pe.written.val = 0 ∧ pe.error.position.val = 1 ∧ pe.error.kind = DecodeKind.Padding ⦄ := by
  have F : Facts BASE64_IMPL DataEncodingSpec.BASE64 := facts_of_valid valid_BASE64.2
  have hil : input.val.length = 4 := by
    have := congrArg List.length hin; simp [vals] at this; simpa [de002Input] using this
  have hilv : input.len.val = 4 := by simp [Slice.len, Slice.length, hil]
  have holv : output.len.val = 3 := by simp [Slice.len, Slice.length] at ho ⊢; exact ho
  have hU : 64 ≤ Usize.max := by scalar_tac
  unfold adapted.Encoding.decode_mut_adapted
  apply WP.spec_bind (decode_len_generic F input.len (by rw [hilv]; omega)); intro r hr
  have hdl : DataEncodingSpec.BASE64.decodeLen 4 = .ok 3 := by decide
  rw [hilv, hdl] at hr
  cases r with
  | Err _ => simp [lenRel] at hr
  | Ok n =>
    simp only [lenRel] at hr
    have hn : n = Slice.len output := UScalar.eq_of_val_eq (by rw [hr, holv])
    simp only [adapted.ok_eq_a, hn, decide_true, bind_ok, massert, ite_true]
    apply WP.spec_bind F.bit_spec; intro b hb
    have hb6 : b.val = 6 := by rw [hb]; rfl
    apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
    apply WP.spec_bind F.msb_spec; intro m hm
    apply WP.spec_bind F.pad_spec; intro o ho'
    have hos : core.option.Option.is_some o = true := by
      cases o with
      | none => simp at ho'; exact absurd ho' (by decide)
      | some _ => rfl
    apply WP.spec_bind F.has_ignore_spec; intro hi hhi
    have hif : hi = false := by rw [hhi]; decide
    apply WP.spec_bind F.ctb_spec; intro c hc
    have hc' : c = true := by rw [hc]; decide
    apply WP.spec_bind F.val_a_spec; intro vt hvt
    have h33 : vtf vt 33 = 128 := by unfold vtf; rw [hvt 33 (by decide)]; decide
    have h61 : vtf vt 61 = 130 := by unfold vtf; rw [hvt 61 (by decide)]; decide
    rw [hos, hif, hc']
    unfold adapted.decode_wrap_mut_a adapted.decode_pad_mut_a
    simp only [Bool.false_eq_true, ite_false, ite_true]
    -- `decode_pad_len_a` accepts length 4 with 3 output bytes
    step with (de002_pad_len b input.len hb6 hilv) as ⟨r0, k, hr0, hk⟩
    have hke : k = Slice.len output := UScalar.eq_of_val_eq (by rw [hk, holv])
    rw [hr0, hke]
    simp only [adapted.ok_eq_a, decide_true, bind_ok, massert, ite_true]
    step with (enc_val_spec b (by omega) (by omega)) as ⟨e, he⟩
    step with (dec_val_spec b (by omega) (by omega)) as ⟨d, hd⟩
    have hev : e.val = 3 := by rw [he, hb6]; decide
    have hdv : d.val = 4 := by rw [hd, hb6]; decide
    -- the block loop: the first iteration returns
    unfold adapted.decode_pad_mut_a_loop
    apply loop.spec_decr_nat (measure := fun _ => 0)
      (inv := fun p => p = (output, 0#usize, 0#usize, Slice.len output))
    · rintro ⟨out', i5, i6, i7⟩ hinv
      simp only [Prod.mk.injEq] at hinv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hinv
      unfold adapted.decode_pad_mut_a_loop.body
      have h04 : (0#usize) < Slice.len input := by scalar_tac
      simp only [h04, Bool.true_or, decide_true, massert, ite_true, bind_ok]
      step as ⟨s, hs1, hs2⟩
      step as ⟨s1, back, hs1v, hs1l, hback⟩
      have hsv : vals s = de002Input := by
        unfold vals; rw [hs1]; simpa [vals] using hin
      have hsl : s.length = 4 := by rw [← vals_length, hsv]; rfl
      have hs1l' : s1.length = 3 := by rw [hs1l, holv] <;> simp
      have hdig : digits vt s = [128, 130, 130, 130] := by
        unfold digits; rw [hsv]; simp [de002Input, h33, h61]
      step with (decode_base_mut_a_gen b m vt (by omega) (by omega) s s1
        (by rw [hsl, hb6]; decide) (by rw [hs1l', hsl, hb6] <;> rfl) (by rw [hsl]; omega))
        as ⟨r, s2, hpost⟩
      obtain ⟨b1, _, _⟩ := hpost
      have hfi : (digits vt s).findIdx? (badD b.val) = some 0 := by rw [hdig, hb6]; decide
      obtain ⟨pp, hp, hpos, hkind, hread, hwrit, _⟩ := b1 0 hfi
      simp only at hp
      rw [hp]
      simp only
      have hread0 : pp.read.val = 0 := by rw [hread]; simp
      have hwrit0 : pp.written.val = 0 := by rw [hwrit]; simp
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8⟩
      have hi7v : i7.val = 0 := by rw [hi7, hread0] <;> simp
      have hi8v : i8.val = 0 := by rw [hi8, hwrit0] <;> simp
      step as ⟨i9, hi9⟩
      have hi9v : i9.val = 4 := by rw [hi9, hi7v, hdv]
      step as ⟨s3, hs3, hs3l⟩
      have hs3v : vals s3 = de002Input := by
        unfold vals; rw [hs3, hi7v, hi9v]
        have : input.val.slice 0 4 = input.val := by
          simp [List.slice, hil]
        rw [this]; exact hin
      step with (de002_check_pad b hb6 vt s3 hs3v h33 h61) as ⟨r1, u, hr1, hu⟩
      rw [hr1]
      erw [de_map_err_err_eq]
      simp only [bind_assoc_eq, bind_ok]
      step with (de002_pad_closure i7 i8 u (by rw [hi7v, hu]; omega)) as ⟨pe, hpe1, hpe2, hpe3, hpe4⟩
      rw [de_branch_err_eq, bind_ok]
      simp only
      rw [de_from_residual_err_eq, bind_ok]
      simp only [WP.spec_ok]
      exact ⟨pe, rfl, by rw [hpe1, hi7v], by rw [hpe2, hi8v], by rw [hpe3, hi7v, hu], hpe4⟩
    · rfl

/-- DE-002 refutes C-DEC-MUT-ERR (strong form) for `BASE64`: on the input `"!==="` (which
satisfies every precondition of the contract) the model error is `Symbol` at 0, while the
adapted `decode_mut_adapted` reports `Padding` at 1, so the contract instance fails. -/
theorem de002_refutes_dec_mut_err :
    ∃ e, data_encoding.BASE64 = ok e ∧
    ∃ input output : Slice Std.U8, vals input = ascii "!===" ∧ output.length = 3 ∧
      input.length ≤ Usize.max / 8 ∧
      DataEncodingSpec.BASE64.decodeLen input.length = .ok output.length ∧
      DataEncodingSpec.BASE64.decode (vals input) = .err .symbol 0 ∧
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        (∃ pe : DecodePartial, res.1 = core.result.Result.Err pe ∧ pe.read.val = 0 ∧
          pe.written.val = 0 ∧ pe.error.position.val = 1 ∧ pe.error.kind = DecodeKind.Padding) ∧
        ¬ decMutErrInst DataEncodingSpec.BASE64 (vals input) res := by
  have hU : 64 ≤ Usize.max := by scalar_tac
  let input : Slice Std.U8 := Slice.from [33#u8, 61#u8, 61#u8, 61#u8] (by simp; omega)
  let output : Slice Std.U8 := Slice.from [0#u8, 0#u8, 0#u8] (by simp; omega)
  have hin : vals input = de002Input := by simp [input, vals, de002Input]
  have ho : output.length = 3 := by simp [output]
  obtain ⟨res, hres, pe, hpe, hr, hw, hpos, hk⟩ := spec_result_ok (de002_adapted input output hin ho)
  refine ⟨BASE64_IMPL, valid_BASE64.1, input, output, by rw [hin, de002_ascii], ho,
    by simp [input]; omega, by rw [ho]; simp only [input, Slice.length, Slice.from_val, List.length_cons, List.length_nil]; decide,
    by rw [hin]; exact de002_model, res, hres, ⟨pe, hpe, hr, hw, hpos, hk⟩, ?_⟩
  intro h
  obtain ⟨pe', hpe', hpos', _⟩ := h .symbol 0 (by rw [hin]; exact de002_model)
  rw [hpe] at hpe'
  simp only [core.result.Result.Err.injEq] at hpe'
  subst hpe'
  omega

end DataEncodingProofs
