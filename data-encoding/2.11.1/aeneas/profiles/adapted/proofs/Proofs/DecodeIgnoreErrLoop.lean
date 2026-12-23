/-
  Adapted profile: the outer loop of `decode_wrap_mut_a` (`has_ignore = true`) on arbitrary
  input, relative to `die_PadArb`. Invariant: the characters consumed so far, without the
  ignored ones, are a block-aligned string that the model accepts, and its decoding is the
  output prefix.
-/
import Proofs.DecodeIgnoreErrBlock
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

def die_Inv (P : Params) (ig : Nat → Bool) (s : List Nat) (outLen : Nat) (out : Slice Std.U8)
    (ip op : Nat) : Prop :=
  ip ≤ s.length ∧ out.length = outLen ∧ (die_strip ig (s.take ip)).length % decLen P.bit = 0 ∧
  ∃ y, die_D P (die_strip ig (s.take ip)) = some y ∧ op = y.length ∧ (vals out).take y.length = y

/-- Outcome of the ignored-character path on `s` (C-DEC-MUT-IGNORE, C-DEC-ERR-POS weak form,
C-DEC-PARTIAL, stated on the stripped string). -/
def die_Post (P : Params) (ig : Nat → Bool) (s : List Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8) : Prop :=
  (∀ n : Std.Usize, res.1 = core.result.Result.Ok n →
    ∃ x, die_D P (die_strip ig s) = some x ∧ n.val = x.length ∧ (vals res.2).take x.length = x) ∧
  (∀ pe : DecodePartial, res.1 = core.result.Result.Err pe →
    die_D P (die_strip ig s) = none ∧ pe.error.position.val < s.length ∧
    die_cls P (s.getD pe.error.position.val 0) pe.error.kind ∧
    pe.read.val ≤ pe.error.position.val ∧
    pe.written.val ≤ pe.read.val / decLen P.bit * encLen P.bit ∧
    die_D P (die_strip ig (s.take pe.read.val)) = some ((vals res.2).take pe.written.val))

theorem die_outer_closure_spec (i i1 : Std.Usize) (e : DecodeError)
    (h : e.position.val + i.val ≤ Usize.max) :
    adapted.decode_wrap_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleDecodeErrorDecodePartial.call_once
      (i, i1) e ⦃ r => r.read = i ∧ r.written = i1 ∧ r.error.position.val = e.position.val + i.val ∧
        r.error.kind = e.kind ⦄ := by
  unfold adapted.decode_wrap_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleDecodeErrorDecodePartial.call_once
  step as ⟨i2, hi2⟩
  exact ⟨rfl, rfl, hi2, rfl⟩

theorem die_mod_ne (d k r : Nat) (h1 : 0 < r) (h2 : r < d) : (d * k + r) % d ≠ 0 := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]; omega

theorem die_getD_drop (l : List Nat) (i j : Nat) : (l.drop i).getD j 0 = l.getD (i + j) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

/-- A failing block after a block-aligned accepted prefix makes the whole string fail. -/
theorem die_D_block_none (P : Params) (p : Nat) (hp : P.pad = some p) (hb1 : 1 ≤ P.bit)
    (hb2 : P.bit ≤ 6) (A B R : List Nat) (m : Nat) (hA : A.length = decLen P.bit * m)
    (hB : B.length = decLen P.bit) (hBn : die_D P B = none) : die_D P (A ++ (B ++ R)) = none := by
  have hd := ew_decLen_pos P.bit hb1 hb2
  unfold die_D at hBn ⊢; rw [hp] at hBn ⊢
  rw [die_append P.bit P.msb P.symbols P.ctbEff p hd m A _ hA,
    die_cons_block P.bit P.msb P.symbols P.ctbEff p hd B R hB]
  have h0 := die_cons_block P.bit P.msb P.symbols P.ctbEff p hd B [] hB
  rw [List.append_nil, hBn, die_decode_nil] at h0
  have hb0 : die_okOf (decodePadBlock P.bit P.msb P.symbols P.ctbEff p B 0) = none := by
    cases h : die_okOf (decodePadBlock P.bit P.msb P.symbols P.ctbEff p B 0) with
    | none => rfl
    | some a => rw [h] at h0; cases h0
  rw [hb0]
  cases die_okOf (decode P.bit P.msb P.symbols (some p) P.ctbEff A) <;> rfl

theorem die_D_append (P : Params) (p : Nat) (hp : P.pad = some p) (hb1 : 1 ≤ P.bit)
    (hb2 : P.bit ≤ 6) (A B : List Nat) (m : Nat) (hA : A.length = decLen P.bit * m) (y z : List Nat)
    (hy : die_D P A = some y) (hz : die_D P B = some z) : die_D P (A ++ B) = some (y ++ z) := by
  have hd := ew_decLen_pos P.bit hb1 hb2
  unfold die_D at hy hz ⊢; rw [hp] at hy hz ⊢
  rw [die_append P.bit P.msb P.symbols P.ctbEff p hd m A B hA, hy, hz]; rfl

theorem die_D_len (P : Params) (p : Nat) (hp : P.pad = some p) (t : List Nat)
    (h : t.length % decLen P.bit ≠ 0) : die_D P t = none := by
  unfold die_D; rw [hp]; exact die_decode_len _ _ _ _ _ _ h

set_option maxHeartbeats 1600000 in
theorem die_loop_spec (P : Params) (p : Nat) (hp : P.pad = some p) (hArb : die_PadArb P)
    (bit : Std.Usize) (hb : bit.val = P.bit) (hb1 : 1 ≤ P.bit) (hb2 : P.bit ≤ 6)
    (vt : Std.Array Std.U8 256#usize)
    (htab : ∀ c < 256, (vt.val[c]!).val = classByte (P.classify c))
    (ig : Nat → Bool) (hig : ∀ c < 256, (wiIgn vt c ↔ ig c = true))
    (hsi : ∀ c, (c ∈ P.symbols ∨ c = p) → ig c = false)
    (input output : Slice Std.U8)
    (ho : output.length = input.length / decLen P.bit * encLen P.bit)
    (hl : input.length ≤ Usize.max / 8) :
    ∀ (out : Slice Std.U8) (ip op : Std.Usize),
    die_Inv P ig (vals input) output.length out ip.val op.val →
    adapted.decode_wrap_mut_a_loop bit P.msb P.ctbEff vt true input out ip op ⦃ res =>
      die_Post P ig (vals input) res ⦄ := by
  intro out ip op hinv
  have hsz := block_sizes P.bit hb1 hb2
  have hdl1 := ew_decLen_pos P.bit hb1 hb2
  have hel1 := hsz.2.1
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hOmax : output.length ≤ Usize.max := by scalar_tac
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hsl : (vals input).length = input.length := vals_length input
  have hmulb : ∀ k, k * decLen P.bit ≤ input.length → k * encLen P.bit ≤ output.length := by
    intro k hk; rw [ho]; apply Nat.mul_le_mul_right
    exact (Nat.le_div_iff_mul_le (by omega)).2 hk
  have hsle : ∀ i, (die_strip ig ((vals input).take i)).length ≤ i := by
    intro i; have := die_strip_length_le ig ((vals input).take i)
    rw [List.length_take] at this; omega
  unfold adapted.decode_wrap_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice Std.U8 × Std.Usize × Std.Usize) => input.length - q.2.1.val)
    (inv := fun q => die_Inv P ig (vals input) output.length q.1 q.2.1.val q.2.2.val)
  · rintro ⟨out', ip', op'⟩ ⟨hip, hol', hmod, y, hy, hop, hpy⟩
    simp only at hip hol' hmod hy hop hpy
    unfold adapted.decode_wrap_mut_a_loop.body
    dsimp only
    obtain ⟨m0, hm0⟩ : ∃ m0, (die_strip ig ((vals input).take ip'.val)).length = decLen P.bit * m0 :=
      ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
    have hS0le : decLen P.bit * m0 ≤ ip'.val := by rw [← hm0]; exact hsle _
    have hyle : y.length ≤ m0 * encLen P.bit := (die_D_facts P p hp hb1 hb2 m0 _ y hm0 hy).2
    by_cases hlt : ip' < Slice.len input
    · rw [if_pos hlt]
      have hipl : ip'.val < input.length := by
        have := (UScalar.lt_equiv ip' (Slice.len input)).mp hlt; rw [hilv] at this; exact this
      step as ⟨i4, hi4⟩
      have hi4v : i4.val = input.length - ip'.val := by rw [hi4, hilv]
      step with (decode_wrap_len_a_spec bit true i4 (by omega) (by omega) (by rw [hi4v]; omega))
        as ⟨i5, i6, h56⟩
      simp only [ite_true] at h56
      obtain ⟨hi5, hi6⟩ := h56
      rw [hb] at hi5 hi6
      have hi5le : i5.val ≤ i4.val := by rw [hi5]; exact Nat.div_mul_le_self _ _
      have hi56 : i5.val / decLen P.bit = i4.val / decLen P.bit := by
        rw [hi5, Nat.mul_div_cancel _ (by omega)]
      step as ⟨i7, hi7⟩
      step as ⟨sW, hsWv, hsWl⟩
      have hsWl' : sW.length = i5.val := by rw [hsWl, hi7]; omega
      have hvW : vals sW = ((vals input).drop ip'.val).take i5.val := by
        rw [wi_vals_slice input sW ip'.val i7.val hsWv, hi7]; congr 1; omega
      have hwin : op'.val + i6.val ≤ output.length := by
        have h1 : (m0 + i4.val / decLen P.bit) * decLen P.bit ≤ input.length := by
          rw [Nat.add_mul]; have := Nat.div_mul_le_self i4.val (decLen P.bit)
          rw [Nat.mul_comm m0]; omega
        have := hmulb _ h1
        rw [Nat.add_mul] at this; rw [hi6, hop]; omega
      step as ⟨i8, hi8⟩
      step as ⟨s1, back, hs1v, hs1l, hback⟩
      have hs1l' : s1.length = i6.val := by rw [hs1l, hi8]; omega
      have hi5d : i5.val % decLen P.bit = 0 := by rw [hi5]; exact Nat.mul_mod_left _ _
      have hwinS : s1.length = sW.length / decLen P.bit * encLen P.bit := by
        rw [hs1l', hsWl', hi6, hi56]
      have e0 := wi_vals_back out' sW back op'.val hback
      have hbl : ∀ s2, (back s2).length = output.length := by
        intro s2; rw [hback]; simp [Slice.length] at hol' ⊢; exact hol'
      have htakeAdd : (vals input).take i7.val = (vals input).take ip'.val ++ vals sW := by
        rw [hvW, hi7, List.take_add]
      step with (hArb bit vt hb htab sW s1 (by rw [hsWl']; exact hi5d) hwinS (by rw [hsWl']; omega))
        as ⟨r, s2, hok, herr⟩
      rcases die_D_cases P (vals sW) with ⟨z, hz, hDz⟩ | ⟨k, q, hkq, hDn⟩
      · ---- the window decodes: stop after it
        obtain ⟨n, hr, hn, hpz⟩ := hok z hz
        rw [hr]
        split
        case h_2 => rename_i hc; cases hc
        rename_i hc; cases hc
        obtain ⟨hWs, hzle⟩ := die_D_facts P p hp hb1 hb2 (i5.val / decLen P.bit) (vals sW) z
          (by rw [vals_length, hsWl', hi5, Nat.mul_div_cancel _ (by omega), Nat.mul_comm]) hDz
        have hWst : die_strip ig (vals sW) = vals sW :=
          die_strip_of_none ig _ (fun c hc => hsi c (hWs c hc))
        have hS7 : die_strip ig ((vals input).take i7.val) =
            die_strip ig ((vals input).take ip'.val) ++ vals sW := by
          rw [htakeAdd, die_strip_append, hWst]
        have hD7 : die_D P (die_strip ig ((vals input).take i7.val)) = some (y ++ z) := by
          rw [hS7]; exact die_D_append P p hp hb1 hb2 _ _ m0 hm0 y z hy hDz
        have hzi6 : z.length ≤ i6.val := by rw [hi6, ← hi56]; exact hzle
        have hmx : op'.val + n.val ≤ Usize.max := by rw [hn]; omega
        step as ⟨i10, hi10⟩
        apply WP.spec_bind (die_skip_ignore_spec vt input i7 (by omega))
        rintro r' ⟨hr1, hr2, hr3, hr4⟩
        have hskip : die_strip ig ((vals input).take r'.val) =
            die_strip ig ((vals input).take i7.val) :=
          die_strip_take_skip ig _ _ _ hr1 (fun k hk1 hk2 =>
            (die_ig_of_wi vt ig hig input k (by omega)).mp (hr3 k hk1 hk2))
        have hz2 : z.length ≤ (vals s2).length := by
          have := congrArg List.length hpz; rw [List.length_take] at this; omega
        have hpre2 : (vals (back s2)).take (y.length + z.length) = y ++ z := by
          rw [e0, show y.length + z.length = op'.val + z.length by rw [hop],
            take_setSlice_le _ _ _ _ (by rw [vals_length, hol']; omega) hz2, ← hop, hpy, hpz]
        by_cases hend : r' = Slice.len input
        · rw [if_pos hend]
          simp only [WP.spec_ok]
          have hr'N : r'.val = input.length := by rw [hend, hilv]
          refine ⟨fun n' hn' => ?_, fun pe hpe => ?_⟩
          · cases hn'
            refine ⟨y ++ z, ?_, ?_, ?_⟩
            · rw [← List.take_of_length_le (show (vals input).length ≤ r'.val by omega), hskip]
              exact hD7
            · rw [hi10, hop, hn, List.length_append]
            · rw [List.length_append]; exact hpre2
          · cases hpe
        · rw [if_neg hend]
          simp only [WP.spec_ok]
          have hr'lt : r'.val < input.length := by
            have : r'.val ≠ input.length := fun h => hend (UScalar.eq_of_val_eq (by rw [h, hilv]))
            omega
          refine ⟨fun n' hn' => by cases hn', fun pe hpe => ?_⟩
          cases hpe
          -- the remaining characters do not fill a block
          have hrestpos : 0 < (die_strip ig ((vals input).drop i7.val)).length := by
            apply List.length_pos_iff.mpr
            intro h0
            have hjl : r'.val - i7.val < ((vals input).drop i7.val).length := by
              rw [List.length_drop, hsl]; omega
            have hm := List.getElem_mem hjl
            have heq : ((vals input).drop i7.val)[r'.val - i7.val] = (vals input)[r'.val]! := by
              rw [List.getElem_drop]
              simp only [show i7.val + (r'.val - i7.val) = r'.val by omega]
              simp [List.getElem!_eq_getElem?_getD,
                List.getElem?_eq_getElem (show r'.val < (vals input).length by rw [hsl]; omega)]
            rw [heq] at hm
            have hnig : ig ((vals input)[r'.val]!) = false := by
              have := (die_ig_of_wi vt ig hig input r'.val hr'lt).not.mp (hr4 hr'lt)
              simpa using this
            have : (vals input)[r'.val]! ∈ die_strip ig ((vals input).drop i7.val) := by
              unfold die_strip; rw [List.mem_filter]; exact ⟨hm, by simp [hnig]⟩
            rw [h0] at this; simp at this
          have hrestlt : (die_strip ig ((vals input).drop i7.val)).length < decLen P.bit := by
            have h1 := die_strip_length_le ig ((vals input).drop i7.val)
            rw [List.length_drop, hsl] at h1
            have h2 := Nat.mod_add_div i4.val (decLen P.bit)
            have h3 := Nat.mod_lt i4.val (show decLen P.bit > 0 by omega)
            rw [hi5] at hi7
            rw [Nat.mul_comm] at h2
            omega
          have hNone : die_D P (die_strip ig (vals input)) = none := by
            apply die_D_len P p hp
            rw [die_strip_prefix ig (vals input) i7.val, hS7, List.length_append, List.length_append,
              hm0, vals_length, hsWl']
            obtain ⟨q5, hq5⟩ : ∃ q5, i5.val = decLen P.bit * q5 :=
              ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hi5d)).symm⟩
            rw [hq5, ← Nat.mul_add]
            exact die_mod_ne _ _ _ hrestpos hrestlt
          have h7le : decLen P.bit * (m0 + i5.val / decLen P.bit) ≤ r'.val := by
            have := hsle i7.val
            rw [hS7, List.length_append, hm0, vals_length, hsWl'] at this
            have h' := Nat.div_mul_le_self i5.val (decLen P.bit)
            rw [Nat.mul_add, Nat.mul_comm (decLen P.bit) (i5.val / decLen P.bit)]; omega
          refine ⟨hNone, by rw [hsl]; exact hr'lt, ?_, le_rfl, ?_, ?_⟩
          · exact ⟨fun h => by cases h, fun h => by cases h, fun h => by cases h⟩
          · show i10.val ≤ r'.val / decLen P.bit * encLen P.bit
            have h1 : m0 + i5.val / decLen P.bit ≤ r'.val / decLen P.bit :=
              (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact h7le)
            have h2 := Nat.mul_le_mul_right (encLen P.bit) h1
            rw [Nat.add_mul] at h2
            rw [hi10, hop, hn]
            have : z.length ≤ i5.val / decLen P.bit * encLen P.bit := hzle
            omega
          · show die_D P (die_strip ig ((vals input).take r'.val)) =
              some ((vals (back s2)).take i10.val)
            rw [hskip, hD7, hi10, hop, hn, hpre2]
      · ---- the window fails: one block through `decode_wrap_block_a`
        obtain ⟨part, hr, hrd, hrp, hpl, hplen, ⟨yW, hyW, hwy, hpyW⟩, _, _, _, _, _⟩ := herr k q hkq
        rw [hr]
        split
        case h_1 => rename_i hc; cases hc
        rename_i dp hdp
        cases hdp
        rw [hsWl'] at hplen
        have hRle : part.read.val ≤ i5.val := by omega
        obtain ⟨mR, hmR⟩ : ∃ mR, part.read.val = decLen P.bit * mR :=
          ⟨_, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hrd)).symm⟩
        have hWR' : (vals sW).take part.read.val = ((vals input).drop ip'.val).take part.read.val := by
          rw [hvW, List.take_take, Nat.min_eq_left hRle]
        have hWR : ((vals sW).take part.read.val).length = decLen P.bit * mR := by
          rw [List.length_take, vals_length, hsWl']; omega
        obtain ⟨hWRs, hyWle⟩ := die_D_facts P p hp hb1 hb2 mR _ yW hWR (die_D_ok hyW)
        have hWRst := die_strip_of_none ig _ (fun c hc => hsi c (hWRs c hc))
        have hm1 : ip'.val + part.read.val ≤ Usize.max := by omega
        step as ⟨i9, hi9⟩
        have hyWi6 : yW.length ≤ i6.val := by
          rw [hi6]
          have : mR ≤ i4.val / decLen P.bit := by
            apply (Nat.le_div_iff_mul_le (by omega)).2
            have := Nat.div_mul_le_self i4.val (decLen P.bit)
            rw [hi5] at hRle; rw [hmR] at hRle; rw [Nat.mul_comm]; omega
          have := Nat.mul_le_mul_right (encLen P.bit) this; omega
        have hm2 : op'.val + part.written.val ≤ Usize.max := by rw [hwy]; omega
        step as ⟨i10, hi10⟩
        have hi9v : i9.val = ip'.val + part.read.val := hi9
        have hi10v : i10.val = y.length + yW.length := by rw [hi10, hop, hwy]
        have hS9 : die_strip ig ((vals input).take i9.val) =
            die_strip ig ((vals input).take ip'.val) ++ (vals sW).take part.read.val := by
          rw [hi9v, List.take_add, die_strip_append, ← hWR', hWRst]
        have hD9 : die_D P (die_strip ig ((vals input).take i9.val)) = some (y ++ yW) := by
          rw [hS9]; exact die_D_append P p hp hb1 hb2 _ _ m0 hm0 y yW hy (die_D_ok hyW)
        have hmod9 : (die_strip ig ((vals input).take i9.val)).length = decLen P.bit * (m0 + mR) := by
          rw [hS9, List.length_append, hm0, hWR, Nat.mul_add]
        have hS9le : decLen P.bit * (m0 + mR) ≤ i9.val := by rw [← hmod9]; exact hsle _
        have hi9le : i9.val ≤ input.length := by omega
        step as ⟨s3, hs3v, hs3l⟩
        have hvs3 : vals s3 = (vals input).drop i9.val := wi_vals_drop input s3 _ hs3v
        have hbl1 : (back s2).length = output.length := hbl s2
        have hyW2 : yW.length ≤ (vals s2).length := by
          have := congrArg List.length hpyW; rw [List.length_take] at this; omega
        have hi10le : i10.val ≤ (back s2).length := by rw [hbl1, hi10v]; omega
        step as ⟨s4, back1, hs4v, hs4l, hback1⟩
        have hpre10 : (vals (back s2)).take i10.val = y ++ yW := by
          rw [e0, hi10v, show y.length + yW.length = op'.val + yW.length by rw [hop],
            take_setSlice_le _ _ _ _ (by rw [vals_length, hol']; omega) hyW2, ← hop, hpy, hpyW]
        have hall := die_strip_prefix ig (vals input) i9.val
        have hlenall := die_strip_length_le ig (vals input)
        rw [hsl] at hlenall
        have hO : decLen P.bit ≤ (die_strip ig (vals s3)).length → encLen P.bit ≤ s4.length := by
          intro hT
          rw [hs4l, hbl1, hi10v]
          rw [hvs3] at hT
          have h1 : (m0 + mR + 1) * decLen P.bit ≤ input.length := by
            have h' := congrArg List.length hall
            rw [List.length_append, hmod9] at h'
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
          have := hmulb _ h1
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
          omega
        step with (die_wrap_block_spec P p hp hArb bit hb hb1 hb2 vt htab ig hig s3 s4 hO)
          as ⟨r1, s5, hWB⟩
        obtain ⟨hs5l, hWB0, hWBp, hWBf⟩ := hWB
        have e1 := wi_vals_back' (back s2) s4 back1 i10.val hback1 s5
        have hbl2 : (back1 s5).length = output.length := by
          simp only [Slice.length] at hbl1 ⊢; rw [hback1, List.length_setSlice!]; exact hbl1
        have hpre1 : (vals (back1 s5)).take i10.val = y ++ yW := by
          rw [e1, de_take_setSlice_le _ _ _ _ le_rfl, hpre10]
        rw [hvs3] at hWB0 hWBp hWBf
        have hs3l' : s3.length = input.length - i9.val := by rw [hs3l]
        have hwr9 : i10.val ≤ i9.val / decLen P.bit * encLen P.bit := by
          have h1 : m0 + mR ≤ i9.val / decLen P.bit :=
            (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hS9le)
          have h2 := Nat.mul_le_mul_right (encLen P.bit) h1
          rw [Nat.add_mul] at h2; rw [hi10v]; omega
        rcases Nat.eq_zero_or_pos (die_strip ig ((vals input).drop i9.val)).length with hU0 | hUpos
        · -- only ignored characters remain
          have hU : die_strip ig ((vals input).drop i9.val) = [] := List.eq_nil_of_length_eq_zero hU0
          obtain ⟨i, n, hr1, hi, hn⟩ := hWB0 hU
          rw [hr1]
          erw [map_err_ok_eq]
          rw [bind_ok, branch_ok_eq, bind_ok]
          split
          case h_2 => rename_i hc; cases hc
          rename_i pp hc
          cases hc
          try dsimp only
          have hm3 : i9.val + i.val ≤ Usize.max := by rw [hi, hs3l']; omega
          step as ⟨i13, hi13⟩
          have hm4 : i10.val + n.val ≤ Usize.max := by rw [hn]; omega
          step as ⟨i14, hi14⟩
          have hi13v : i13.val = input.length := by rw [hi13, hi, hs3l']; omega
          have hfull : (vals input).take i13.val = vals input :=
            List.take_of_length_le (by rw [hsl]; omega)
          have hstr : die_strip ig (vals input) = die_strip ig ((vals input).take i9.val) := by
            rw [hall, hU, List.append_nil]
          refine ⟨⟨by rw [hsl]; omega, hbl2, ?_, y ++ yW, ?_, ?_, ?_⟩, by omega⟩
          · rw [hfull, hstr, hmod9]; exact Nat.mul_mod_right _ _
          · rw [hfull, hstr]; exact hD9
          · rw [hi14, hn, hi10v, List.length_append]
          · rw [List.length_append, ← hi10v]; exact hpre1
        · by_cases hUl : (die_strip ig ((vals input).drop i9.val)).length < decLen P.bit
          · -- a partial block remains: length error
            obtain ⟨e, hr1, hek, hep⟩ := hWBp hUpos hUl
            rw [hr1]
            erw [de_map_err_err_eq]
            have hcm : e.position.val + i9.val ≤ Usize.max := by rw [hs3l'] at hep; omega
            step with (die_outer_closure_spec i9 i10 e hcm) as ⟨pe, hpr, hpw, hpp, hpk⟩
            rw [de_branch_err_eq, bind_ok]
            split
            · rename_i h; cases h
            rename_i r4 h
            cases h
            rw [de_from_residual_err_eq, bind_ok, WP.spec_ok]
            refine ⟨fun n hn => by cases hn, fun pe' hpe' => ?_⟩
            cases hpe'
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · apply die_D_len P p hp
              rw [hall, List.length_append, hmod9]
              exact die_mod_ne _ _ _ hUpos hUl
            · rw [hpp, hsl]; rw [hs3l'] at hep; omega
            · rw [hpk, hek]; exact ⟨fun h => by cases h, fun h => by cases h, fun h => by cases h⟩
            · rw [hpr, hpp]; omega
            · rw [hpw, hpr]; exact hwr9
            · rw [hpr, hpw, hD9, hpre1]
          · -- a full block follows
            have hUge : decLen P.bit ≤ (die_strip ig ((vals input).drop i9.val)).length := by omega
            obtain ⟨hWBok, hWBerr⟩ := hWBf hUge
            have hBl : ((die_strip ig ((vals input).drop i9.val)).take (decLen P.bit)).length =
                decLen P.bit := by rw [List.length_take]; omega
            have hOel := hO (by rw [hvs3]; exact hUge)
            rw [hs4l, hbl1] at hOel
            rcases die_D_cases P ((die_strip ig ((vals input).drop i9.val)).take (decLen P.bit))
              with ⟨z, _, hDz⟩ | ⟨k', q', _, hDn'⟩
            · obtain ⟨i, n, hr1, hi0, hiT, hsB, hn, hpz⟩ := hWBok z hDz
              rw [hr1]
              erw [map_err_ok_eq]
              rw [bind_ok, branch_ok_eq, bind_ok]
              split
              case h_2 => rename_i hc; cases hc
              rename_i pp hc
              cases hc
              try dsimp only
              have hm3 : i9.val + i.val ≤ Usize.max := by rw [hs3l'] at hiT; omega
              step as ⟨i13, hi13⟩
              have hzle : z.length ≤ encLen P.bit := by
                have := (die_D_facts P p hp hb1 hb2 1 _ z (by rw [hBl]; ring) hDz).2; omega
              have hm4 : i10.val + n.val ≤ Usize.max := by rw [hn]; omega
              step as ⟨i14, hi14⟩
              have hS13 : die_strip ig ((vals input).take i13.val) =
                  die_strip ig ((vals input).take i9.val) ++
                    (die_strip ig ((vals input).drop i9.val)).take (decLen P.bit) := by
                rw [hi13, List.take_add, die_strip_append, hsB]
              have hz5 : z.length ≤ (vals s5).length := by
                have := congrArg List.length hpz; rw [List.length_take] at this; omega
              refine ⟨⟨?_, hbl2, ?_, y ++ yW ++ z, ?_, ?_, ?_⟩, ?_⟩
              · rw [hi13, hsl]; rw [hs3l'] at hiT; omega
              · rw [hS13, List.length_append, hmod9, hBl,
                  show decLen P.bit * (m0 + mR) + decLen P.bit = decLen P.bit * (m0 + mR + 1) by ring]
                exact Nat.mul_mod_right _ _
              · rw [hS13]; exact die_D_append P p hp hb1 hb2 _ _ (m0 + mR) hmod9 _ _ hD9 hDz
              · rw [hi14, hi10v, hn, List.length_append, List.length_append]
              · rw [e1, show (y ++ yW ++ z).length = i10.val + z.length by
                    rw [hi10v]; simp [List.length_append],
                  take_setSlice_le _ _ _ _ (by rw [vals_length, hbl1]; omega) hz5, hpre10, hpz]
              · rw [hi13]; omega
            · obtain ⟨e, hr1, hep, hek, hcls⟩ := hWBerr hDn'
              rw [hr1]
              erw [de_map_err_err_eq]
              have hcm : e.position.val + i9.val ≤ Usize.max := by rw [hs3l'] at hep; omega
              step with (die_outer_closure_spec i9 i10 e hcm) as ⟨pe, hpr, hpw, hpp, hpk⟩
              rw [de_branch_err_eq, bind_ok]
              split
              · rename_i h; cases h
              rename_i r4 h
              cases h
              rw [de_from_residual_err_eq, bind_ok, WP.spec_ok]
              refine ⟨fun n hn => by cases hn, fun pe' hpe' => ?_⟩
              cases hpe'
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hall, ← List.take_append_drop (decLen P.bit) (die_strip ig ((vals input).drop i9.val))]
                exact die_D_block_none P p hp hb1 hb2 _ _ _ (m0 + mR) hmod9 hBl hDn'
              · rw [hpp, hsl]; rw [hs3l'] at hep; omega
              · rw [hpk, hpp, Nat.add_comm, ← die_getD_drop]; exact hcls
              · rw [hpr, hpp]; omega
              · rw [hpw, hpr]; exact hwr9
              · rw [hpr, hpw, hD9, hpre1]
    · -- end of input
      rw [if_neg hlt]
      have hipN : ip'.val = input.length := by
        have : ¬ ip'.val < input.length := fun h =>
          hlt ((UScalar.lt_equiv ip' (Slice.len input)).mpr (by rw [hilv]; exact h))
        rw [hsl] at hip; omega
      apply WP.spec_bind (die_skip_ignore_spec vt input ip' (by omega))
      rintro r ⟨hr1, hr2, _, _⟩
      have hrN : r = Slice.len input := UScalar.eq_of_val_eq (by rw [hilv]; omega)
      rw [if_pos hrN]
      simp only [WP.spec_ok]
      have hall : (vals input).take ip'.val = vals input :=
        List.take_of_length_le (by rw [hsl]; omega)
      rw [hall] at hy
      refine ⟨fun n hn => ?_, fun pe hpe => by cases hpe⟩
      cases hn
      exact ⟨y, hy, hop, hpy⟩
  · exact hinv

/-- The ignored-character path of `decode_wrap_mut_a` on arbitrary input. -/
theorem die_decode_wrap_mut_a_spec (P : Params) (p : Nat) (hp : P.pad = some p)
    (hArb : die_PadArb P) (bit : Std.Usize) (hb : bit.val = P.bit) (hb1 : 1 ≤ P.bit)
    (hb2 : P.bit ≤ 6) (vt : Std.Array Std.U8 256#usize)
    (htab : ∀ c < 256, (vt.val[c]!).val = classByte (P.classify c))
    (ig : Nat → Bool) (hig : ∀ c < 256, (wiIgn vt c ↔ ig c = true))
    (hsi : ∀ c, (c ∈ P.symbols ∨ c = p) → ig c = false)
    (input output : Slice Std.U8)
    (ho : output.length = input.length / decLen P.bit * encLen P.bit)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_wrap_mut_a bit P.msb P.ctbEff vt true true input output ⦃ res =>
      die_Post P ig (vals input) res ⦄ := by
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  unfold adapted.decode_wrap_mut_a
  simp only [ite_true]
  step with (decode_wrap_len_a_spec bit true input.len (by omega) (by omega)
    (by rw [hilv]; exact hl)) as ⟨i3, i2, h⟩
  simp only [ite_true] at h
  have : Slice.len output = i2 := UScalar.eq_of_val_eq (by
    rw [h.2, hilv, hb]; simp [Slice.len, Slice.length] at ho ⊢; exact ho)
  simp only [this, massert, ite_true, bind_ok]
  apply WP.spec_mono (die_loop_spec P p hp hArb bit hb hb1 hb2 vt htab ig hig hsi input output ho hl
    output 0#usize 0#usize ⟨by simp, rfl, by simp [die_strip], [], by simp [die_strip, die_D_nil P p hp],
      by simp, by simp⟩)
  intro res hres; exact hres

end DataEncodingProofs
