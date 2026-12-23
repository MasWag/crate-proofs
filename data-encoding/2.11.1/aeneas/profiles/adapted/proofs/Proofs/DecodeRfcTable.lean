/-
  Adapted profile: the crate-level decoding table for BASE64 (part of C-RFC-VECTORS), checked on
  the extracted adapted bodies.
  * `AAB=` → `Trailing(2)`, `-_\r\n` → `Symbol(0)`, `AA==AA==` → `[0, 0]`: results of
    `decode_mut_adapted` (WP stepping through the padded block loop).
  * `AA\nB=`, `A\rA\nB=` → `Length(4)`, `AAB`, `AAA` → `Length(0)`: the `Length` error is the
    result of `decode_len_adapted` (which the alloc `decode` calls before `decode_mut`), and on
    these lengths `decode_mut_adapted` itself fails (documented panic, C-PANIC-DEC-MUT).
-/
import Proofs.DecodeRfc
import Proofs.DE002
import Proofs.Panic
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-! ## Helpers -/

theorem rfc_ne_pad (vt : Std.Array Std.U8 256#usize) (x : Nat) (h : vtf vt x ≠ 130) :
    vt.val[x]! ≠ PADDING := by
  intro he; apply h; unfold vtf; rw [he]; unfold PADDING; rfl

theorem rfc_eq_pad (vt : Std.Array Std.U8 256#usize) (x : Nat) (h : vtf vt x = 130) :
    vt.val[x]! = PADDING := by
  apply UScalar.eq_of_val_eq
  have : (PADDING : Std.U8).val = 130 := by unfold PADDING; rfl
  rw [this]; exact h

theorem rfc_digit_get (vt : Std.Array Std.U8 256#usize) (s : Slice Std.U8) (j : Nat)
    (hj : j < s.length) : vtf vt ((vals s)[j]!) = (digits vt s)[j]! := by
  unfold digits
  rw [map_getElem!_eq _ _ _ (by rw [vals_length]; exact hj)]
  congr 1
  simp [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]

theorem rfc_b64_pad_len (b len : Std.Usize) (hb : b.val = 6) (k : Nat) (hl : len.val = 4 * k)
    (hmax : len.val ≤ Usize.max / 8) :
    adapted.decode_pad_len_a b true len ⦃ r =>
      ∃ q : Std.Usize, r = core.result.Result.Ok q ∧ q.val = 3 * k ⦄ := by
  unfold adapted.decode_pad_len_a
  apply WP.spec_bind (decode_wrap_len_a_spec b true len (by omega) (by omega) hmax)
  rintro ⟨i, i1⟩ hi'
  simp only [ite_true] at hi'
  obtain ⟨hi1, hi2⟩ := hi'
  rw [hb, hl] at hi1 hi2
  have hie : i = len := UScalar.eq_of_val_eq (by rw [hi1, hl]; simp [decLen_6]; omega)
  show (if i = len then ok (core.result.Result.Ok i1 : core.result.Result Std.Usize DecodeError)
    else ok (core.result.Result.Err ({ position := i, kind := DecodeKind.Length } : DecodeError))) ⦃ r =>
      ∃ q : Std.Usize, r = core.result.Result.Ok q ∧ q.val = 3 * k ⦄
  rw [if_pos hie, WP.spec_ok]
  exact ⟨i1, rfl, by rw [hi2]; simp [decLen_6, encLen_6]; omega⟩

/-- `decode_mut_adapted` for `BASE64` on an input of `4k` bytes reduces to its padded block loop. -/
theorem rfc_b64_api (input output : Slice Std.U8) (k : Nat) (hil : input.length = 4 * k)
    (hol : output.length = 3 * k) (hmax : input.length ≤ Usize.max / 8)
    (post : core.result.Result Std.Usize DecodePartial × Slice Std.U8 → Prop)
    (hloop : ∀ (b : Std.Usize) (m : Bool) (vt : Std.Array Std.U8 256#usize) (e d : Std.Usize),
      b.val = 6 → m = true → (∀ c < 256, vtf vt c = classByte (DataEncodingSpec.BASE64.classify c)) →
      e.val = 3 → d.val = 4 →
      adapted.decode_pad_mut_a_loop b m true vt input output e d 0#usize 0#usize (Slice.len output)
        ⦃ post ⦄) :
    adapted.Encoding.decode_mut_adapted BASE64_IMPL input output ⦃ post ⦄ := by
  have F : Facts BASE64_IMPL DataEncodingSpec.BASE64 := facts_of_valid valid_BASE64.2
  have hilv : input.len.val = 4 * k := by simp [Slice.len, Slice.length] at hil ⊢; exact hil
  have holv : output.len.val = 3 * k := by simp [Slice.len, Slice.length] at hol ⊢; exact hol
  unfold adapted.Encoding.decode_mut_adapted
  apply WP.spec_bind (decode_len_generic F input.len (by rw [hilv, ← hil]; exact hmax)); intro r hr
  have hdl : DataEncodingSpec.BASE64.decodeLen (4 * k) = .ok (3 * k) := by
    simp [Params.decodeLen, DataEncodingSpec.BASE64, decLen_6, encLen_6] <;> omega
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
    rw [hos, hif, hc']
    unfold adapted.decode_wrap_mut_a adapted.decode_pad_mut_a
    simp only [Bool.false_eq_true, ite_false, ite_true]
    step with (rfc_b64_pad_len b input.len hb6 k hilv (by rw [hilv, ← hil]; exact hmax))
      as ⟨r0, q, hr0, hq⟩
    have hqe : q = Slice.len output := UScalar.eq_of_val_eq (by rw [hq, holv])
    rw [hr0, hqe]
    simp only [adapted.ok_eq_a, decide_true, bind_ok, massert, ite_true]
    step with (enc_val_spec b (by omega) (by omega)) as ⟨e, he⟩
    step with (dec_val_spec b (by omega) (by omega)) as ⟨d, hd⟩
    exact hloop b m vt e d hb6 (by rw [hm]; rfl) (fun c hcl => by unfold vtf; exact hvt c hcl)
      (by rw [he, hb6]; decide) (by rw [hd, hb6]; decide)

theorem rfc_pad_closure1 (a w : Std.Usize) (dp : DecodePartial) (hr : dp.read.val = 0)
    (hw : dp.written.val = 0) (h : a.val + dp.error.position.val ≤ Usize.max) :
    adapted.decode_pad_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleDecodePartialDecodePartial.call_once
      (a, w) dp ⦃ pe => pe.read = a ∧ pe.written = w ∧
        pe.error.position.val = a.val + dp.error.position.val ∧ pe.error.kind = dp.error.kind ⦄ := by
  have h1 : dp.read = 0#usize := UScalar.eq_of_val_eq (by rw [hr]; rfl)
  have h2 : dp.written = 0#usize := UScalar.eq_of_val_eq (by rw [hw]; rfl)
  unfold adapted.decode_pad_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleDecodePartialDecodePartial.call_once
  simp only [h1, h2, massert, ite_true, bind_ok]
  step as ⟨i2, hi2⟩
  all_goals (try simp only [WP.spec_ok])
  all_goals (try exact ⟨rfl, rfl, hi2, rfl⟩)

theorem rfc_vals_slice (x s : Slice Std.U8) (a b : Nat) (h : s.val = x.val.slice a b) :
    vals s = ((vals x).drop a).take (b - a) := by
  unfold vals; rw [h]; simp [List.slice, List.map_take, List.map_drop]

set_option maxHeartbeats 1600000 in
/-- One padded block (4 symbols, `bit = 6`) on which the whole-input decoder fails, the padding
check accepts `m` data characters, and the decoder of those `m` characters fails at `q` with
kind `K` (read 0, written 0): the block loop returns `Err` at `q` with kind `K`. -/
theorem rfc_b64_one_block (b : Std.Usize) (m : Bool) (vt : Std.Array Std.U8 256#usize)
    (e d : Std.Usize) (hb : b.val = 6) (he : e.val = 3) (hd : d.val = 4)
    (input output : Slice Std.U8) (hil : input.length = 4) (hol : output.length = 3)
    (j0 : Nat) (hfirst : (digits vt input).findIdx? (badD 6) = some j0)
    (mm : Nat) (hm0 : 0 < mm) (hm4 : mm ≤ 4) (hmv : 6 * mm % 8 < 6)
    (hsym : ∀ j < mm, (digits vt input)[j]! ≠ 130)
    (hpad : ∀ j, mm ≤ j → j < 4 → (digits vt input)[j]! = 130)
    (q : Nat) (K : DecodeKind)
    (hsecond : ((digits vt input).take mm).findIdx? (badD 6) = some q ∧ K = DecodeKind.Symbol ∨
      (((digits vt input).take mm).findIdx? (badD 6) = none ∧
        (trailD 6 m ((digits vt input).take mm)).any id = true ∧ q = mm - 1 ∧ K = DecodeKind.Trailing)) :
    adapted.decode_pad_mut_a_loop b m true vt input output e d 0#usize 0#usize (Slice.len output)
      ⦃ res => ∃ pe : DecodePartial, res.1 = core.result.Result.Err pe ∧ pe.read.val = 0 ∧
        pe.written.val = 0 ∧ pe.error.position.val = q ∧ pe.error.kind = K ⦄ := by
  have hU : 64 ≤ Usize.max := by scalar_tac
  have hilv : (Slice.len input).val = 4 := by simp [Slice.len, Slice.length] at hil ⊢; exact hil
  have holv : (Slice.len output).val = 3 := by simp [Slice.len, Slice.length] at hol ⊢; exact hol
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
    have hsv : vals s = vals input := by unfold vals; rw [hs1]; simp
    have hsl : s.length = 4 := by rw [← vals_length, hsv, vals_length, hil]
    have hs1l' : s1.length = 3 := by rw [hs1l, holv] <;> simp
    have hdig : digits vt s = digits vt input := by unfold digits; rw [hsv]
    step with (decode_base_mut_a_gen b m vt (by omega) (by omega) s s1
      (by rw [hsl, hb]; decide) (by rw [hs1l', hsl, hb] <;> rfl) (by rw [hsl]; omega))
      as ⟨r, s2, hpost⟩
    obtain ⟨b1, _, _⟩ := hpost
    have hfi : (digits vt s).findIdx? (badD b.val) = some j0 := by rw [hdig, hb]; exact hfirst
    obtain ⟨pp, hp, _, _, hread, hwrit, _⟩ := b1 j0 hfi
    have hj04 : j0 < 4 := by
      have := (findIdx_some_lt _ _ _ hfirst).1; rw [digits_length, ← hil]; exact this
    simp only at hp
    rw [hp]
    simp only
    rw [hb] at hread hwrit
    have hread0 : pp.read.val = 0 := by
      rw [hread]; have : j0 / decLen 6 = 0 := by rw [decLen_6]; omega
      rw [this]; simp
    have hwrit0 : pp.written.val = 0 := by
      rw [hwrit]; have : j0 / decLen 6 = 0 := by rw [decLen_6]; omega
      rw [this]; simp
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    have hi7v : i7.val = 0 := by rw [hi7, hread0] <;> simp
    have hi8v : i8.val = 0 := by rw [hi8, hwrit0] <;> simp
    step as ⟨i9, hi9⟩
    have hi9v : i9.val = 4 := by rw [hi9, hi7v, hd]
    step as ⟨s3, hs3, hs3l⟩
    have hs3v : vals s3 = vals input := by
      rw [rfc_vals_slice input s3 _ _ hs3, hi7v, hi9v]
      simp [vals_length, hil]
    have hs3len : s3.length = 4 := by rw [← vals_length, hs3v, vals_length, hil]
    have hdig3 : digits vt s3 = digits vt input := by unfold digits; rw [hs3v]
    step with (check_pad_a_spec b vt s3 (by omega) (by omega) (by rw [hs3len, hb]; decide) mm
      (by omega) hm0 (by rw [hb]; exact hmv)
      (fun j hj => by
        rw [vals_getElem!]; apply rfc_ne_pad
        rw [rfc_digit_get vt s3 j (by omega), hdig3]; exact hsym j hj)
      (fun j hj1 hj2 => by
        rw [vals_getElem!]; apply rfc_eq_pad
        rw [rfc_digit_get vt s3 j hj2, hdig3]; exact hpad j hj1 (by omega)))
      as ⟨r1, qq, hr1, hqq⟩
    rw [hr1]
    erw [map_err_ok_eq]
    rw [bind_ok, branch_ok_eq, bind_ok]
    simp only
    have hlenm : qq.val = encodedLenBase b.val (mm * 6 / 8) := by
      rw [hqq, hb]; unfold encodedLenBase
      rw [ceil_valid 6 mm (by decide) (by rw [Nat.mul_comm]; exact hmv)]
    step with (decode_base_len_ok b qq (by omega) (by omega) (mm * 6 / 8) hlenm
      (by rw [hqq]; omega)) as ⟨r3, o3, hr3, ho3⟩
    rw [hr3]
    simp only
    step as ⟨i12, hi12⟩
    have hi12v : i12.val = mm := by rw [hi12, hi7v, hqq]; simp
    step as ⟨s4, hs4, hs4l⟩
    have hs4v : vals s4 = (vals input).take mm := by
      rw [rfc_vals_slice input s4 _ _ hs4, hi7v, hi12v]; simp
    have hs4len : s4.length = mm := by rw [← vals_length, hs4v]; simp [vals_length, hil]; omega
    have hdig4 : digits vt s4 = (digits vt input).take mm := by
      unfold digits; rw [hs4v, List.map_take]
    have hblen : (back s2).length = 3 := by
      have := hback s2; simp only [Slice.length] at hol ⊢; rw [this]; simp [hol]
    step as ⟨i13, hi13⟩
    have hi13v : i13.val = mm * 6 / 8 := by rw [hi13, hi8v, ho3]; simp
    have hm68 : mm * 6 / 8 ≤ 3 := by omega
    step as ⟨s5, back1, hs5, hs5l, hback1⟩
    have hs5len : s5.length = mm * 6 / 8 := by rw [hs5l, hi13v, hi8v]; simp
    step with (decode_base_mut_a_gen b m vt (by omega) (by omega) s4 s5
      (by rw [hs4len, hb, Nat.mul_comm]; exact hmv) (by rw [hs5len, hs4len, hb])
      (by rw [hs4len]; omega)) as ⟨r4, s6, hpost2⟩
    obtain ⟨c1, c2, _⟩ := hpost2
    rw [hdig4, hb] at c1 c2
    obtain ⟨pp2, hp2, hpos2, hkind2, hread2, hwrit2⟩ : ∃ pp2 : DecodePartial,
        r4 = core.result.Result.Err pp2 ∧ pp2.error.position.val = q ∧ pp2.error.kind = K ∧
        pp2.read.val = 0 ∧ pp2.written.val = 0 := by
      rcases hsecond with ⟨hf2, hK⟩ | ⟨hf2, hany2, hq, hK⟩
      · obtain ⟨pp2, hp2, hpos2, hkind2, hread2, hwrit2, _⟩ := c1 q hf2
        have hq4 : q < mm := by
          have := (findIdx_some_lt _ _ _ hf2).1; simp at this; omega
        refine ⟨pp2, hp2, hpos2, by rw [hkind2, hK], ?_, ?_⟩
        · rw [hread2]; have : q / decLen 6 = 0 := by rw [decLen_6]; omega
          rw [this]; simp
        · rw [hwrit2]; have : q / decLen 6 = 0 := by rw [decLen_6]; omega
          rw [this]; simp
      · obtain ⟨pp2, hp2, hpos2, hkind2, hread2, hwrit2, _⟩ := c2 hf2 hany2
        rw [hs4len] at hpos2 hread2 hwrit2
        refine ⟨pp2, hp2, by rw [hpos2, hq], by rw [hkind2, hK], ?_, ?_⟩
        · rw [hread2]; have : (mm - 1) / decLen 6 = 0 := by rw [decLen_6]; omega
          rw [this]; simp
        · rw [hwrit2]; have : (mm - 1) / decLen 6 = 0 := by rw [decLen_6]; omega
          rw [this]; simp
    have hq4 : q < 4 := by
      rcases hsecond with ⟨hf2, _⟩ | ⟨_, _, hq, _⟩
      · have := (findIdx_some_lt _ _ _ hf2).1; simp at this; omega
      · omega
    simp only at hp2
    rw [hp2]
    erw [de_map_err_err_eq]
    simp only [bind_assoc_eq, bind_ok]
    step with (rfc_pad_closure1 i7 i8 pp2 hread2 hwrit2 (by rw [hi7v, hpos2]; omega))
      as ⟨pe, hpe1, hpe2, hpe3, hpe4⟩
    rw [de_branch_err_eq, bind_ok]
    simp only
    rw [de_from_residual_err_eq, bind_ok]
    simp only [WP.spec_ok]
    exact ⟨pe, rfl, by rw [hpe1, hi7v], by rw [hpe2, hi8v], by rw [hpe3, hi7v, hpos2]; simp,
      by rw [hpe4, hkind2]⟩
  · rfl

theorem rfc_b64_digits (vt : Std.Array Std.U8 256#usize)
    (hvt : ∀ c < 256, vtf vt c = classByte (DataEncodingSpec.BASE64.classify c)) (s : Slice Std.U8) :
    digits vt s = (vals s).map (fun c => classByte (DataEncodingSpec.BASE64.classify c)) := by
  unfold digits
  apply List.map_congr_left
  intro c hc; exact hvt c (vals_lt s c hc)

/-- Crate-level table, `AAB=` → `Trailing(2)` (adapted `decode_mut`). -/
theorem rfc_table_AABeq (input output : Slice Std.U8) (hin : vals input = ascii "AAB=")
    (ho : output.length = 3) :
    adapted.Encoding.decode_mut_adapted BASE64_IMPL input output ⦃ res =>
      ∃ pe : DecodePartial, res.1 = core.result.Result.Err pe ∧ pe.read.val = 0 ∧
        pe.written.val = 0 ∧ pe.error.position.val = 2 ∧ pe.error.kind = DecodeKind.Trailing ⦄ := by
  have hU : 64 ≤ Usize.max := by scalar_tac
  have hil : input.length = 4 := by rw [← vals_length, hin]; decide
  apply rfc_b64_api input output 1 hil ho (by rw [hil]; omega)
  intro b m vt e d hb hm hvt he hd
  have hdig : digits vt input = [0, 0, 1, 130] := by rw [rfc_b64_digits vt hvt, hin]; decide
  subst hm
  exact rfc_b64_one_block b true vt e d hb he hd input output hil ho 3 (by rw [hdig]; decide)
    3 (by decide) (by decide) (by decide)
    (fun j hj => by rw [hdig]; interval_cases j <;> decide)
    (fun j hj1 hj2 => by rw [hdig]; interval_cases j <;> decide)
    2 DecodeKind.Trailing (Or.inr ⟨by rw [hdig]; decide, by rw [hdig]; decide, rfl, rfl⟩)

/-- Crate-level table, `-_\r\n` → `Symbol(0)` (adapted `decode_mut`). -/
theorem rfc_table_symbol (input output : Slice Std.U8) (hin : vals input = ascii "-_\r\n")
    (ho : output.length = 3) :
    adapted.Encoding.decode_mut_adapted BASE64_IMPL input output ⦃ res =>
      ∃ pe : DecodePartial, res.1 = core.result.Result.Err pe ∧ pe.read.val = 0 ∧
        pe.written.val = 0 ∧ pe.error.position.val = 0 ∧ pe.error.kind = DecodeKind.Symbol ⦄ := by
  have hU : 64 ≤ Usize.max := by scalar_tac
  have hil : input.length = 4 := by rw [← vals_length, hin]; decide
  apply rfc_b64_api input output 1 hil ho (by rw [hil]; omega)
  intro b m vt e d hb hm hvt he hd
  have hdig : digits vt input = [128, 128, 128, 128] := by rw [rfc_b64_digits vt hvt, hin]; decide
  exact rfc_b64_one_block b m vt e d hb he hd input output hil ho 0 (by rw [hdig]; decide)
    4 (by decide) (by decide) (by decide)
    (fun j hj => by rw [hdig]; interval_cases j <;> decide)
    (fun j hj1 hj2 => absurd hj2 (by omega))
    0 DecodeKind.Symbol (Or.inl ⟨by rw [hdig]; decide, rfl⟩)

/-- Rows of the crate-level table whose documented result is a `Length` error. -/
def rfcTableLen : List (List Nat × Nat) :=
  [(ascii "AA\nB=", 4), (ascii "AAB", 0), (ascii "AAA", 0), (ascii "A\rA\nB=", 4)]

/-- Crate-level table, `Length` rows: the model gives `Length(q)`; on the adapted code the
`Length(q)` error is the result of `decode_len_adapted` (the length check that the alloc `decode`
performs before `decode_mut`), and `decode_mut_adapted` itself fails on these inputs, whatever the
output buffer (documented panic). -/
theorem rfc_table_length : ∀ v ∈ rfcTableLen,
    DataEncodingSpec.BASE64.decode v.1 = .err .length v.2 ∧
    ∀ input output : Slice Std.U8, vals input = v.1 →
      (∃ r, adapted.Encoding.decode_len_adapted BASE64_IMPL input.len = ok r ∧
        ∃ de : DecodeError, r = core.result.Result.Err de ∧ de.position.val = v.2 ∧
          de.kind = DecodeKind.Length) ∧
      ∃ err, adapted.Encoding.decode_mut_adapted BASE64_IMPL input output = fail err := by
  intro v hv
  have hm : DataEncodingSpec.BASE64.decode v.1 = .err .length v.2 ∧
      DataEncodingSpec.BASE64.decodeLen v.1.length = .lengthErr v.2 ∧ v.1.length ≤ 8 := by
    simp only [rfcTableLen, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  refine ⟨hm.1, fun input output hin => ?_⟩
  have hU : 64 ≤ Usize.max := by scalar_tac
  have hil : input.length = v.1.length := by rw [← vals_length, hin]
  have hilv : input.len.val = v.1.length := by simp [Slice.len, Slice.length] at hil ⊢; exact hil
  have F : Facts BASE64_IMPL DataEncodingSpec.BASE64 := facts_of_valid valid_BASE64.2
  obtain ⟨r, hr, hrel⟩ := spec_result_ok (decode_len_generic F input.len (by rw [hilv]; omega))
  rw [hilv, hm.2.1] at hrel
  refine ⟨⟨r, hr, ?_⟩, ?_⟩
  · cases r with
    | Ok _ => simp [lenRel] at hrel
    | Err de => exact ⟨de, rfl, hrel.1, hrel.2⟩
  · obtain ⟨e, he, hp⟩ := panic_decode_mut_consts _ rfc_mem_BASE64
    have hee : e = BASE64_IMPL := by
      have := valid_BASE64.1; simp only at he; rw [he] at this; simpa using this
    subst hee
    exact hp input output (by rw [hil]; omega) (Or.inl ⟨v.2, by rw [hil]; exact hm.2.1⟩)

set_option maxHeartbeats 1600000 in
/-- One iteration of the padded block loop on `AA==AA==` at block `ip ∈ {0, 4}`: the block
`AA==` decodes to the byte `0`, written at `op`, and the loop continues. -/
theorem rfc_b64_concat_step (b : Std.Usize) (vt : Std.Array Std.U8 256#usize)
    (e d : Std.Usize) (hb : b.val = 6) (he : e.val = 3) (hd : d.val = 4)
    (input : Slice Std.U8) (hil : input.length = 8)
    (hdig : digits vt input = [0, 0, 130, 130, 0, 0, 130, 130])
    (out' : Slice Std.U8) (hol : out'.length = 6) (ip op oe : Std.Usize)
    (hip : ip.val = 0 ∧ op.val = 0 ∧ oe.val = 6 ∨ ip.val = 4 ∧ op.val = 1 ∧ oe.val = 4) :
    adapted.decode_pad_mut_a_loop.body b true true vt input e d out' ip op oe ⦃ r =>
      ∃ p' : Slice Std.U8 × Std.Usize × Std.Usize × Std.Usize,
        r = ControlFlow.cont p' ∧ p'.1.length = 6 ∧ p'.2.1.val = ip.val + 4 ∧
        p'.2.2.1.val = op.val + 1 ∧ p'.2.2.2.val = oe.val - 2 ∧
        (vals p'.1).take (op.val + 1) = (vals out').take op.val ++ [0] ⦄ := by
  have hU : 64 ≤ Usize.max := by scalar_tac
  have hilv : (Slice.len input).val = 8 := by simp [Slice.len, Slice.length] at hil ⊢; exact hil
  have hip8 : ip.val + 4 ≤ 8 := by omega
  unfold adapted.decode_pad_mut_a_loop.body
  have hlt : ip < Slice.len input := by scalar_tac
  simp only [hlt, Bool.true_or, decide_true, massert, ite_true, bind_ok]
  step as ⟨s, hs1, hs2⟩
  have hs1l' : op ≤ oe := by scalar_tac
  step as ⟨s1, back, hs1v, hs1l, hback⟩
  have hsv : vals s = (vals input).drop ip.val := by unfold vals; rw [hs1]; simp [List.map_drop]
  have hsl : s.length = 8 - ip.val := by rw [← vals_length, hsv]; simp [vals_length, hil]
  have hs1len : s1.length = oe.val - op.val := by rw [hs1l]
  have hdigs : digits vt s = (digits vt input).drop ip.val := by
    unfold digits; rw [hsv, List.map_drop]
  step with (decode_base_mut_a_gen b true vt (by omega) (by omega) s s1
    (by rw [hsl, hb]; rcases hip with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide)
    (by rw [hs1len, hsl, hb]; rcases hip with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rw [h1, h2, h3])
    (by rw [hsl]; omega)) as ⟨r, s2, hpost⟩
  obtain ⟨b1, _, _⟩ := hpost
  have hfi : (digits vt s).findIdx? (badD b.val) = some 2 := by
    rw [hdigs, hdig, hb]; rcases hip with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  obtain ⟨pp, hp, _, _, hread, hwrit, _⟩ := b1 2 hfi
  simp only at hp
  rw [hp]
  simp only
  rw [hb] at hread hwrit
  have hread0 : pp.read.val = 0 := by rw [hread]; simp [decLen_6]
  have hwrit0 : pp.written.val = 0 := by rw [hwrit]; simp [decLen_6]
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have hi7v : i7.val = ip.val := by rw [hi7, hread0]
  have hi8v : i8.val = op.val := by rw [hi8, hwrit0]
  step as ⟨i9, hi9⟩
  have hi9v : i9.val = ip.val + 4 := by rw [hi9, hi7v, hd]
  step as ⟨s3, hs3, hs3l⟩
  have hs3v : vals s3 = ((vals input).drop ip.val).take 4 := by
    rw [rfc_vals_slice input s3 _ _ hs3, hi7v, hi9v]; simp
  have hs3len : s3.length = 4 := by rw [← vals_length, hs3v]; simp [vals_length, hil]; omega
  have hdig3 : digits vt s3 = [0, 0, 130, 130] := by
    unfold digits; rw [hs3v, List.map_take, List.map_drop]
    have : (vals input).map (vtf vt) = digits vt input := rfl
    rw [this, hdig]; rcases hip with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  step with (check_pad_a_spec b vt s3 (by omega) (by omega) (by rw [hs3len, hb]; decide) 2
      (by omega) (by decide) (by rw [hb]; decide)
      (fun j hj => by
        rw [vals_getElem!]; apply rfc_ne_pad
        rw [rfc_digit_get vt s3 j (by omega), hdig3]; interval_cases j <;> decide)
      (fun j hj1 hj2 => by
        rw [vals_getElem!]; apply rfc_eq_pad
        rw [rfc_digit_get vt s3 j hj2, hdig3]; interval_cases j <;> first | omega | decide))
    as ⟨r1, qq, hr1, hqq⟩
  rw [hr1]
  erw [map_err_ok_eq]
  rw [bind_ok, branch_ok_eq, bind_ok]
  simp only
  step with (decode_base_len_ok b qq (by omega) (by omega) 1 (by rw [hqq, hb]; decide)
    (by rw [hqq]; omega)) as ⟨r3, o3, hr3, ho3⟩
  rw [hr3]
  simp only
  step as ⟨i12, hi12⟩
  have hi12v : i12.val = ip.val + 2 := by rw [hi12, hi7v, hqq]
  step as ⟨s4, hs4, hs4l⟩
  have hs4v : vals s4 = ((vals input).drop ip.val).take 2 := by
    rw [rfc_vals_slice input s4 _ _ hs4, hi7v, hi12v]; simp
  have hs4len : s4.length = 2 := by rw [← vals_length, hs4v]; simp [vals_length, hil]; omega
  have hdig4 : digits vt s4 = [0, 0] := by
    unfold digits; rw [hs4v, List.map_take, List.map_drop]
    have : (vals input).map (vtf vt) = digits vt input := rfl
    rw [this, hdig]; rcases hip with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have hblen : (back s2).length = 6 := by
    have := hback s2; simp only [Slice.length] at hol ⊢; rw [this]; simp [hol]
  step as ⟨i13, hi13⟩
  have hi13v : i13.val = op.val + 1 := by rw [hi13, hi8v, ho3]
  step as ⟨s5, back1, hs5, hs5l, hback1⟩
  have hs5len : s5.length = 1 := by rw [hs5l, hi13v, hi8v]; omega
  step with (decode_base_mut_a_gen b true vt (by omega) (by omega) s4 s5
    (by rw [hs4len, hb]; decide) (by rw [hs5len, hs4len, hb]) (by rw [hs4len]; omega))
    as ⟨r4, s6, hpost2⟩
  obtain ⟨_, _, c3⟩ := hpost2
  rw [hdig4, hb] at c3
  obtain ⟨n4, hn4, hn4v, hs6⟩ := c3 (by decide) (by decide)
  have hs6' : vals s6 = [0] := by rw [hs6]; decide
  simp only at hn4
  rw [hn4]
  erw [map_err_ok_eq]
  rw [bind_ok, branch_ok_eq, bind_ok]
  simp only
  have hn4o : n4 = o3 := UScalar.eq_of_val_eq (by rw [hn4v, ho3]; decide)
  simp only [hn4o, massert, decide_true, ite_true, bind_ok]
  step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩
  simp only [WP.spec_ok]
  refine ⟨_, rfl, ?_, hi9v, hi13v, ?_, ?_⟩
  · have := hback1 s6; simp only [Slice.length] at hblen ⊢; rw [this]; simp [hblen]
  · rw [hi16, hi15, he, ho3]
  · have hvb1 : vals (back1 s6) = (vals (back s2)).setSlice! op.val (vals s6) := by
      unfold vals; rw [hback1]; simp [List.map_setSlice!, hi8v]
    have hvb : vals (back s2) = (vals out').setSlice! op.val (vals s2) := by
      unfold vals; rw [hback]; simp [List.map_setSlice!]
    rw [hvb1, hs6']
    have key := take_setSlice (vals (back s2)) [0] op.val (by
      rw [vals_length, hblen]; simp; rcases hip with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> omega)
    simp only [List.length_singleton] at key
    rw [key, hvb, de_take_setSlice_le _ _ _ _ le_rfl]

set_option maxHeartbeats 1600000 in
/-- Crate-level table, `AA==AA==` → `[0, 0]` (adapted `decode_mut`, three loop iterations). -/
theorem rfc_table_concat (input output : Slice Std.U8) (hin : vals input = ascii "AA==AA==")
    (ho : output.length = 6) :
    adapted.Encoding.decode_mut_adapted BASE64_IMPL input output ⦃ res =>
      ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = 2 ∧
        (vals res.2).take n.val = [0, 0] ⦄ := by
  have hU : 64 ≤ Usize.max := by scalar_tac
  have hil : input.length = 8 := by rw [← vals_length, hin]; decide
  apply rfc_b64_api input output 2 hil ho (by rw [hil]; omega)
  intro b m vt e d hb hm hvt he hd
  subst hm
  have hdig : digits vt input = [0, 0, 130, 130, 0, 0, 130, 130] := by
    rw [rfc_b64_digits vt hvt, hin]; decide
  have holv : (Slice.len output).val = 6 := by simp [Slice.len, Slice.length] at ho ⊢; exact ho
  unfold adapted.decode_pad_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Slice Std.U8 × Std.Usize × Std.Usize × Std.Usize) => 8 - p.2.1.val)
    (inv := fun p => p.1.length = 6 ∧
      ((p.2.1.val = 0 ∧ p.2.2.1.val = 0 ∧ p.2.2.2.val = 6) ∨
       (p.2.1.val = 4 ∧ p.2.2.1.val = 1 ∧ p.2.2.2.val = 4 ∧ (vals p.1).take 1 = [0]) ∨
       (p.2.1.val = 8 ∧ p.2.2.1.val = 2 ∧ p.2.2.2.val = 2 ∧ (vals p.1).take 2 = [0, 0])))
  · rintro ⟨out', ip, op, oe⟩ ⟨hl, hst⟩
    simp only at hl hst
    rcases hst with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · apply WP.spec_mono (rfc_b64_concat_step b vt e d hb he hd input hil hdig out' hl ip op oe
        (Or.inl ⟨h1, h2, h3⟩))
      rintro r ⟨p', rfl, hp1, hp2, hp3, hp4, hp5⟩
      simp only
      refine ⟨⟨hp1, Or.inr (Or.inl ⟨by omega, by omega, by omega, ?_⟩)⟩, by omega⟩
      rw [hp3, h2] at hp5; rw [hp5]; simp
    · apply WP.spec_mono (rfc_b64_concat_step b vt e d hb he hd input hil hdig out' hl ip op oe
        (Or.inr ⟨h1, h2, h3⟩))
      rintro r ⟨p', rfl, hp1, hp2, hp3, hp4, hp5⟩
      simp only
      refine ⟨⟨hp1, Or.inr (Or.inr ⟨by omega, by omega, by omega, ?_⟩)⟩, by omega⟩
      rw [hp3, h2] at hp5; rw [show (1 + 1 : Nat) = 2 from rfl] at hp5; rw [hp5, h4]
    · unfold adapted.decode_pad_mut_a_loop.body
      have hilv : (Slice.len input).val = 8 := by simp [Slice.len, Slice.length] at hil ⊢; exact hil
      have hn : ¬ (ip < Slice.len input) := by scalar_tac
      have he' : ip = Slice.len input := by scalar_tac
      have hoe : op = oe := by scalar_tac
      simp only [hn, he', Bool.false_or, decide_true, massert, ite_true, ite_false, bind_ok, hoe]
      simp only [WP.spec_ok]
      exact ⟨oe, rfl, h3, by rw [h3]; exact h4⟩
  · exact ⟨ho, Or.inl ⟨rfl, rfl, holv⟩⟩

end DataEncodingProofs
