/-
  Adapted profile: `Encoding`-level round trip through the ignored-character decode path
  (C-DEC-MUT-IGNORE success direction on encoder output, C-ROUNDTRIP) for tables with
  padding and wrapping, in particular `BASE64_MIME` and `BASE64_MIME_PERMISSIVE`, relative to
  the two properties `PadDecodeOk`/`PadDecodeStop` of `decode_pad_mut_a` for the constant's
  values table.
-/
import Proofs.DecodeIgnoreLoop
import Proofs.DecodeApi
import Proofs.EncodeWrapApi
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- `PadDecodeOk` for every values table that is the one of `P`. -/
def PadOkFor (P : Params) (p : Nat) : Prop :=
  ∀ (bit : Std.Usize) (vt : Std.Array Std.U8 256#usize), bit.val = P.bit →
    (∀ c < 256, (vt.val[c]!).val = classByte (P.classify c)) →
    PadDecodeOk bit P.msb P.ctbEff vt P.symbols p

/-- `PadDecodeStop` for every values table that is the one of `P`. -/
def PadStopFor (P : Params) : Prop :=
  ∀ (bit : Std.Usize) (vt : Std.Array Std.U8 256#usize), bit.val = P.bit →
    (∀ c < 256, (vt.val[c]!).val = classByte (P.classify c)) →
    PadDecodeStop bit P.msb P.ctbEff vt P.symbols

theorem decode_ignore_roundtrip_generic {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (p : Nat) (hp : P.pad = some p) (w : Nat) (sep : List Nat) (hwr : P.wrap = some (w, sep))
    (hsepl : sep.length < decLen P.bit)
    (hsepI : ∀ c ∈ sep, c < 256 ∧ classByte (P.classify c) = 129)
    (hnI : ∀ c, (c ∈ P.symbols ∨ c = 0 ∨ c = p) → c < 256 ∧ classByte (P.classify c) ≠ 129)
    (hOk : PadOkFor P p) (hStop : PadStopFor P)
    (x input output : Slice Std.U8) (hin : vals input = P.encode (vals x))
    (ho : output.length = input.length / decLen P.bit * encLen P.bit)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.Encoding.decode_mut_adapted e input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hwf := F.wrap
  simp only [hwr, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, ne_eq] at hwf
  obtain ⟨⟨⟨⟨⟨hw0, hw1⟩, hsne⟩, _⟩, hmod⟩, hsle⟩ := hwf
  obtain ⟨k, hk⟩ : ∃ k, w = decLen P.bit * k :=
    ⟨w / decLen P.bit, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)).symm⟩
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hk; omega
    · exact h
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hig : P.ignored ≠ [] := by
    simp only [Params.ignored, hwr]; intro h; apply hsne; exact (List.append_eq_nil_iff.mp h).2
  unfold adapted.Encoding.decode_mut_adapted
  apply WP.spec_bind (decode_len_generic F input.len (by rw [hilv]; exact hl)); intro r hr
  unfold Params.decodeLen at hr
  have hig' : ¬ P.ignored.isEmpty = true := by simpa using hig
  simp only [hp, hig', Bool.false_eq_true, not_false_eq_true, or_true, ite_true, hilv] at hr
  cases r with
  | Err _ => simp [lenRel] at hr
  | Ok n =>
    simp only [lenRel] at hr
    have hn : n = Slice.len output := by
      apply UScalar.eq_of_val_eq; rw [hr]; simp [Slice.len, Slice.length] at ho ⊢; rw [ho]
    simp only [adapted.ok_eq_a, hn, decide_true, bind_ok, massert, ite_true]
    apply WP.spec_bind F.bit_spec; intro b hb
    apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
    apply WP.spec_bind F.msb_spec; intro m hm
    apply WP.spec_bind F.pad_spec; intro o ho'
    have hos : core.option.Option.is_some o = true := by
      rw [hp] at ho'; cases o <;> simp_all
    apply WP.spec_bind F.has_ignore_spec; intro hi hhi
    have hit : hi = true := by rw [hhi]; simp [tableTail, hwr]
    apply WP.spec_bind F.ctb_spec; intro c hc
    apply WP.spec_bind F.val_a_spec; intro vt hvt
    rw [hos, hit]
    have hvtb : ∀ c < 256, (vt.val[c]!).val = classByte (P.classify c) := hvt
    have henc : vals input = wrap (decLen b.val * k) sep
        (encode b.val m P.symbols (some p) (vals x)) := by
      rw [hin, hb, hm, ← hk]; simp [Params.encode, hwr, hp]
    apply WP.spec_mono (decode_wrap_mut_a_ignore_roundtrip b m c vt P.symbols p (by omega)
      (by omega) (by rw [hm, hc]; exact hOk b vt hb hvtb) (by rw [hm, hc]; exact hStop b vt hb hvtb)
      k hk1 sep hsne (by rw [hb]; exact hsepl)
      (fun c' hc' => by unfold wiIgn; rw [hvtb c' (hsepI c' hc').1]; exact (hsepI c' hc').2)
      (vals x) (vals_lt x)
      (fun c' hc' => by
        unfold wiIgn
        have hmem := mem_encode _ _ _ _ _ c' hc'
        have : c' ∈ P.symbols ∨ c' = 0 ∨ c' = p := by
          rcases hmem with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Option.some.inj h).symm)
        rw [hvtb c' (hnI c' this).1]; exact (hnI c' this).2)
      input output henc (by rw [ho, hb]) hl)
    intro res hres
    rw [vals_length] at hres
    exact hres

set_option maxRecDepth 10000 in
theorem mime_side_conditions :
    ((ascii "\r\n").all fun c => decide (c < 256) && classByte (DataEncodingSpec.BASE64_MIME.classify c) == 129) &&
    ((symBase64 ++ [0, eq]).all fun c => decide (c < 256) && classByte (DataEncodingSpec.BASE64_MIME.classify c) != 129) &&
    ((ascii "\r\n").all fun c => decide (c < 256) && classByte (DataEncodingSpec.BASE64_MIME_PERMISSIVE.classify c) == 129) &&
    ((symBase64 ++ [0, eq]).all fun c => decide (c < 256) && classByte (DataEncodingSpec.BASE64_MIME_PERMISSIVE.classify c) != 129) = true := by
  decide +kernel

theorem decode_ignore_roundtrip_mime_generic {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (hP : P = DataEncodingSpec.BASE64_MIME ∨ P = DataEncodingSpec.BASE64_MIME_PERMISSIVE)
    (hOk : PadOkFor P eq) (hStop : PadStopFor P)
    (x input output : Slice Std.U8) (hin : vals input = P.encode (vals x))
    (ho : output.length = input.length / 4 * 3)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.Encoding.decode_mut_adapted e input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x ⦄ := by
  have hsc := mime_side_conditions
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne,
    ne_eq] at hsc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hsc
  rcases hP with rfl | rfl
  · exact decode_ignore_roundtrip_generic F eq rfl 76 (ascii "\r\n") rfl (by decide)
      (fun c hc => h1 c hc)
      (fun c hc => h2 c (by
        rcases hc with h | h | h
        · exact List.mem_append_left _ h
        · subst h; simp
        · subst h; simp))
      hOk hStop x input output hin (by rw [ho]; rfl) hl
  · exact decode_ignore_roundtrip_generic F eq rfl 76 (ascii "\r\n") rfl (by decide)
      (fun c hc => h3 c hc)
      (fun c hc => h4 c (by
        rcases hc with h | h | h
        · exact List.mem_append_left _ h
        · subst h; simp
        · subst h; simp))
      hOk hStop x input output hin (by rw [ho]; rfl) hl

/-- C-DEC-MUT-IGNORE (success direction, on encoder output) for `BASE64_MIME`, relative to
`PadOkFor`/`PadStopFor` (properties of `decode_pad_mut_a` alone). -/
theorem decode_roundtrip_BASE64_MIME_of_pad
    (hOk : PadOkFor DataEncodingSpec.BASE64_MIME eq) (hStop : PadStopFor DataEncodingSpec.BASE64_MIME) :
    ∀ x input output : Slice Std.U8, vals input = DataEncodingSpec.BASE64_MIME.encode (vals x) →
    output.length = input.length / 4 * 3 → input.length ≤ Usize.max / 8 →
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_IMPL input output = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x :=
  fun x input output hin ho hl => spec_result_ok (decode_ignore_roundtrip_mime_generic
    (facts_of_valid valid_BASE64_MIME.2) (Or.inl rfl) hOk hStop x input output hin ho hl)

/-- As `decode_roundtrip_BASE64_MIME_of_pad`, for `BASE64_MIME_PERMISSIVE`. -/
theorem decode_roundtrip_BASE64_MIME_PERMISSIVE_of_pad
    (hOk : PadOkFor DataEncodingSpec.BASE64_MIME_PERMISSIVE eq)
    (hStop : PadStopFor DataEncodingSpec.BASE64_MIME_PERMISSIVE) :
    ∀ x input output : Slice Std.U8,
    vals input = DataEncodingSpec.BASE64_MIME_PERMISSIVE.encode (vals x) →
    output.length = input.length / 4 * 3 → input.length ≤ Usize.max / 8 →
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_PERMISSIVE_IMPL input output =
        ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x :=
  fun x input output hin ho hl => spec_result_ok (decode_ignore_roundtrip_mime_generic
    (facts_of_valid valid_BASE64_MIME_PERMISSIVE.2) (Or.inr rfl) hOk hStop x input output hin ho hl)

/-- Length of a wrapped encoding (M-ENC-LEN for wrapped parameters). -/
theorem encode_length_wrapped (P : Params) (hb1 : 1 ≤ P.bit) (hb2 : P.bit ≤ 6) (w : Nat)
    (sep : List Nat) (hwr : P.wrap = some (w, sep)) (hw : 0 < w) (hsep : sep ≠ [])
    (xs : List Nat) (hx : ∀ z ∈ xs, z < 256) :
    (P.encode xs).length = P.encodedLen xs.length := by
  simp only [Params.encode, Params.encodedLen, hwr]
  rw [wrap_eq_wrapL _ hw hsep, wrapL_length w hw sep _ _ le_rfl,
    encode_length P.bit hb1 hb2 P.msb P.symbols P.pad xs hx]
  rfl

theorem mime_roundtrip_aux (P : Params)
    (hP : P = DataEncodingSpec.BASE64_MIME ∨ P = DataEncodingSpec.BASE64_MIME_PERMISSIVE)
    (e : Slice Std.U8) (hv : Valid (bytes e) P = true)
    (hOk : PadOkFor P eq) (hStop : PadStopFor P) :
    ∀ x out0 dout : Slice Std.U8, x.length ≤ Usize.max / 512 →
    out0.length = P.encodedLen x.length → dout.length = out0.length / 4 * 3 →
    ∃ enc, adapted.Encoding.encode_mut_adapted e x out0 = ok enc ∧
    ∃ res, adapted.Encoding.decode_mut_adapted e enc dout = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x := by
  intro x out0 dout hl ho hd
  have F := facts_of_valid hv
  obtain ⟨enc, henc, hencv⟩ := spec_result_ok (encode_mut_generic_all F x out0 hl ho)
  have hb : P.bit = 6 := by rcases hP with rfl | rfl <;> rfl
  have hwr : P.wrap = some (76, ascii "\r\n") := by rcases hP with rfl | rfl <;> rfl
  have hpad : P.pad = some eq := by rcases hP with rfl | rfl <;> rfl
  have hencl : enc.length = out0.length := by
    rw [← vals_length enc, hencv, encode_length_wrapped P (by omega) (by omega) 76 (ascii "\r\n")
      hwr (by decide) (by decide) (vals x) (vals_lt x), vals_length, ho]
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hlen : enc.length ≤ Usize.max / 8 := by
    rw [hencl, ho]
    simp only [Params.encodedLen, hwr, encodedLenWrap, hpad, Option.isSome_some, hb]
    have h1 := lenUnwrapped_le 6 (by omega) (by omega) true x.length
    have h2 : ceilDiv (encodedLenUnwrapped 6 true x.length) 76 ≤
        encodedLenUnwrapped 6 true x.length + 1 := by
      unfold ceilDiv; apply Nat.div_le_of_le_mul; omega
    have : (ascii "\r\n").length = 2 := by decide
    rw [this]
    have := Nat.div_mul_le_self Usize.max 512
    have := Nat.div_mul_le_self Usize.max 8
    omega
  obtain ⟨res, hres, hpost⟩ := spec_result_ok (decode_ignore_roundtrip_mime_generic F hP hOk hStop
    x enc dout hencv (by rw [hd, hencl]) hlen)
  exact ⟨enc, henc, res, hres, hpost⟩

/-- C-ROUNDTRIP for `BASE64_MIME` (adapted bodies), relative to `PadOkFor`/`PadStopFor`:
`encode_mut_adapted` followed by `decode_mut_adapted` on a buffer of length
`decode_len (encode_len |x|)` returns `Ok |x|` and writes back `x`. -/
theorem encode_decode_roundtrip_BASE64_MIME_of_pad
    (hOk : PadOkFor DataEncodingSpec.BASE64_MIME eq) (hStop : PadStopFor DataEncodingSpec.BASE64_MIME) :
    ∀ x out0 dout : Slice Std.U8, x.length ≤ Usize.max / 512 →
    out0.length = DataEncodingSpec.BASE64_MIME.encodedLen x.length →
    dout.length = out0.length / 4 * 3 →
    ∃ enc, adapted.Encoding.encode_mut_adapted data_encoding.BASE64_MIME_IMPL x out0 = ok enc ∧
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_IMPL enc dout = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x :=
  mime_roundtrip_aux _ (Or.inl rfl) _ valid_BASE64_MIME.2 hOk hStop

/-- C-ROUNDTRIP for `BASE64_MIME_PERMISSIVE`, relative to `PadOkFor`/`PadStopFor`. -/
theorem encode_decode_roundtrip_BASE64_MIME_PERMISSIVE_of_pad
    (hOk : PadOkFor DataEncodingSpec.BASE64_MIME_PERMISSIVE eq)
    (hStop : PadStopFor DataEncodingSpec.BASE64_MIME_PERMISSIVE) :
    ∀ x out0 dout : Slice Std.U8, x.length ≤ Usize.max / 512 →
    out0.length = DataEncodingSpec.BASE64_MIME_PERMISSIVE.encodedLen x.length →
    dout.length = out0.length / 4 * 3 →
    ∃ enc, adapted.Encoding.encode_mut_adapted data_encoding.BASE64_MIME_PERMISSIVE_IMPL x out0 =
        ok enc ∧
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_PERMISSIVE_IMPL enc dout =
        ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x :=
  mime_roundtrip_aux _ (Or.inr rfl) _ valid_BASE64_MIME_PERMISSIVE.2 hOk hStop

end DataEncodingProofs
