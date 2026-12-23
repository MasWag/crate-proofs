/-
  Adapted profile: discharges `PadOkFor` and `PadStopFor` for BASE64_MIME and
  BASE64_MIME_PERMISSIVE, and with them the unconditional decode round trips of these two
  constants (via the `_of_pad` theorems of `Proofs.DecodeIgnoreApi`).
-/
import Proofs.DecodePad
import Proofs.DecodeIgnoreApi
import Proofs.DecodeMimeImpl
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- `PadOkFor` for any parameters whose symbols invert their values table and whose padding
character is a byte classified as padding. -/
theorem dm_padOkFor_of (P : Params) (p : Nat) (h1 : 1 ≤ P.bit) (h2 : P.bit ≤ 6)
    (hinv : symInv P = true) (hp : p < 256) (hpc : classByte (P.classify p) = 130) : PadOkFor P p := by
  intro bit vt hb htab
  unfold PadDecodeOk
  intro y hy input output hin ho hl
  have hval : ∀ v < 2 ^ bit.val, (vt.val[P.symbols.getD v 0]!).val = v := by
    intro v hv
    have := hinv
    simp only [symInv, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at this
    rw [hb] at hv
    obtain ⟨hlt, heq⟩ := this v hv
    rw [htab _ hlt, heq]
  obtain ⟨p8, hp8⟩ : ∃ p8 : Std.U8, p8.val = p :=
    ⟨UScalar.ofNatCore p (by simp [UScalarTy.numBits]; omega), UScalar.ofNatCore_val_eq _⟩
  subst hp8
  have hpvt : vt.val[p8.val]! = PADDING := by
    apply UScalar.eq_of_val_eq
    rw [htab _ hp, hpc]; unfold PADDING; rfl
  exact decode_pad_mut_a_roundtrip bit P.msb P.ctbEff vt P.symbols (by omega) (by omega) hval p8 hpvt
    y hy input output hin ho hl

/-- `PadStopFor` for any parameters whose symbols invert their values table. -/
theorem dm_padStopFor_of (P : Params) (h1 : 1 ≤ P.bit) (h2 : P.bit ≤ 6) (hinv : symInv P = true) :
    PadStopFor P := by
  intro bit vt hb htab
  unfold PadDecodeStop
  intro y hy hym c rest input output hc hin hrest hdiv ho hl
  have hval : ∀ v < 2 ^ bit.val, (vt.val[P.symbols.getD v 0]!).val = v := by
    intro v hv
    have := hinv
    simp only [symInv, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at this
    rw [hb] at hv
    obtain ⟨hlt, heq⟩ := this v hv
    rw [htab _ hlt, heq]
  exact dm_decode_pad_mut_a_stop bit P.msb P.ctbEff vt P.symbols (by omega) (by omega) hval y hy hym c rest
    hc input output hin hrest hdiv ho hl

theorem dm_symInv_BASE64_MIME : symInv DataEncodingSpec.BASE64_MIME = true := by decide +kernel

theorem dm_symInv_BASE64_MIME_PERMISSIVE : symInv DataEncodingSpec.BASE64_MIME_PERMISSIVE = true := by
  decide +kernel

theorem padOkFor_BASE64_MIME : PadOkFor DataEncodingSpec.BASE64_MIME eq :=
  dm_padOkFor_of _ _ (by decide) (by decide) dm_symInv_BASE64_MIME (by decide) (by decide +kernel)

theorem padOkFor_BASE64_MIME_PERMISSIVE : PadOkFor DataEncodingSpec.BASE64_MIME_PERMISSIVE eq :=
  dm_padOkFor_of _ _ (by decide) (by decide) dm_symInv_BASE64_MIME_PERMISSIVE (by decide)
    (by decide +kernel)

theorem padStopFor_BASE64_MIME : PadStopFor DataEncodingSpec.BASE64_MIME :=
  dm_padStopFor_of _ (by decide) (by decide) dm_symInv_BASE64_MIME

theorem padStopFor_BASE64_MIME_PERMISSIVE : PadStopFor DataEncodingSpec.BASE64_MIME_PERMISSIVE :=
  dm_padStopFor_of _ (by decide) (by decide) dm_symInv_BASE64_MIME_PERMISSIVE

/-- C-ROUNDTRIP (decode part, adapted body) for `BASE64_MIME`: decoding the specification's
encoding of any byte string into a buffer of the documented `decode_len` size returns `Ok` with
its length, and the first that many output bytes are exactly those bytes. -/
theorem decode_roundtrip_BASE64_MIME :
    ∀ x input output : Slice Std.U8, vals input = DataEncodingSpec.BASE64_MIME.encode (vals x) →
    output.length = input.length / 4 * 3 → input.length ≤ Usize.max / 8 →
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_IMPL input output = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x :=
  decode_roundtrip_BASE64_MIME_of_pad padOkFor_BASE64_MIME padStopFor_BASE64_MIME

/-- As `decode_roundtrip_BASE64_MIME`, for `BASE64_MIME_PERMISSIVE`. -/
theorem decode_roundtrip_BASE64_MIME_PERMISSIVE :
    ∀ x input output : Slice Std.U8,
    vals input = DataEncodingSpec.BASE64_MIME_PERMISSIVE.encode (vals x) →
    output.length = input.length / 4 * 3 → input.length ≤ Usize.max / 8 →
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_PERMISSIVE_IMPL input output =
        ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x :=
  decode_roundtrip_BASE64_MIME_PERMISSIVE_of_pad padOkFor_BASE64_MIME_PERMISSIVE
    padStopFor_BASE64_MIME_PERMISSIVE

/-- C-ROUNDTRIP (adapted bodies) for `BASE64_MIME`: `encode_mut_adapted` followed by
`decode_mut_adapted` returns `Ok` with the input length and the input as output prefix. -/
theorem encode_decode_roundtrip_BASE64_MIME :
    ∀ x out0 dout : Slice Std.U8, x.length ≤ Usize.max / 512 →
    out0.length = DataEncodingSpec.BASE64_MIME.encodedLen x.length →
    dout.length = out0.length / 4 * 3 →
    ∃ enc, adapted.Encoding.encode_mut_adapted data_encoding.BASE64_MIME_IMPL x out0 = ok enc ∧
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_IMPL enc dout = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x :=
  encode_decode_roundtrip_BASE64_MIME_of_pad padOkFor_BASE64_MIME padStopFor_BASE64_MIME

/-- As `encode_decode_roundtrip_BASE64_MIME`, for `BASE64_MIME_PERMISSIVE`. -/
theorem encode_decode_roundtrip_BASE64_MIME_PERMISSIVE :
    ∀ x out0 dout : Slice Std.U8, x.length ≤ Usize.max / 512 →
    out0.length = DataEncodingSpec.BASE64_MIME_PERMISSIVE.encodedLen x.length →
    dout.length = out0.length / 4 * 3 →
    ∃ enc, adapted.Encoding.encode_mut_adapted data_encoding.BASE64_MIME_PERMISSIVE_IMPL x out0 =
        ok enc ∧
    ∃ res, adapted.Encoding.decode_mut_adapted data_encoding.BASE64_MIME_PERMISSIVE_IMPL enc dout =
        ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x :=
  encode_decode_roundtrip_BASE64_MIME_PERMISSIVE_of_pad padOkFor_BASE64_MIME_PERMISSIVE
    padStopFor_BASE64_MIME_PERMISSIVE

end DataEncodingProofs
