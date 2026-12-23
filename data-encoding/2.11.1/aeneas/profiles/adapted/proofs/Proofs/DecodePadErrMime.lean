/-
  Adapted profile: the arbitrary-input property `die_PadArb` of the padded decoder
  `decode_pad_mut_a` (Proofs/DecodeIgnoreErrHyp.lean) for BASE64_MIME, from the generic
  actual-behaviour spec `dpe_decode_pad_mut_a`, for BASE64_MIME (trailing-bit check on) and
  BASE64_MIME_PERMISSIVE (check off, via `dpe_baseSpec_false`).
-/
import Proofs.DecodePadErr
import Proofs.DecodePadErrCtb
import Proofs.DecodeIgnoreErrHyp
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- `die_PadArb` for padded encodings without translation, relative to a specification of the
unpadded decoder for their `msb`/`ctbEff`: the alphabet has at most `2^bit` symbols and the
padding character is classified as padding. Ignored characters are allowed. -/
theorem dpe_padArb_gen (P : Params) (p : Nat) (hpad : P.pad = some p) (htf : P.translateFrom = [])
    (hb1 : 1 ≤ P.bit) (hb2 : P.bit ≤ 6) (hsl : P.symbols.length ≤ 2 ^ P.bit)
    (hpv : classByte (P.classify p) = 130)
    (HB : ∀ (bit : Std.Usize) (vt : Std.Array Std.U8 256#usize), bit.val = P.bit →
      dpe_BaseSpec bit P.msb P.ctbEff vt) : die_PadArb P := by
  intro bit vt hb htab input output hdiv ho hl
  have hpns := dpe_pad_not_symbol P p htf hb2 hsl hpv
  have hr := dpe_rel_of_class P p hpad htf hb2 hsl hpns (vtf vt) (fun c hc => htab c hc)
  rw [hpad]
  apply WP.spec_mono (dpe_decode_pad_mut_a bit P.msb P.ctbEff vt (by omega) (by omega) (HB bit vt hb)
    input output (by rw [hb]; exact hdiv) (by rw [hb]; exact ho) hl)
  intro res hres
  rw [hb] at hres
  have hsl' := vals_length input
  obtain ⟨s1, _, s3, s4⟩ := dpe_post_spec P.bit P.msb P.symbols p P.ctbEff (vtf vt) hb1 hb2 hr
    (vals input) (vals_lt input) (by rw [hsl']; exact hdiv) res (by rw [hsl']; exact hres)
  have hgetD_lt : ∀ j, (vals input).getD j 0 < 256 := by
    intro j
    by_cases hj : j < (vals input).length
    · rw [List.getD_eq_getElem _ _ hj]; exact vals_lt input _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  refine ⟨fun x hx => ?_, fun k q hkq => ?_⟩
  · obtain ⟨n, hn, hnx, _, htk⟩ := s1 x hx
    exact ⟨n, hn, hnx, htk⟩
  · obtain ⟨pt, hpt⟩ := s3 k q hkq
    obtain ⟨_, _, hnl, hrm, hrp, hpr, _, ⟨o, hdo, hwo, _, htk⟩, hblkfail, hpad', hsym', htr'⟩ := s4 pt hpt
    have hcl := dpe_class_of_digit P htf hsl hb2 (vtf vt) (fun c hc => htab c hc)
      ((vals input).getD pt.error.position.val 0) (hgetD_lt _)
    exact ⟨pt, hpt, hrm, hrp, hpr, by rw [← hsl']; omega, ⟨o, hdo, hwo, htk⟩, hblkfail, hnl,
      fun hk => hcl.2.1 (hsym' hk), fun hk => ⟨hcl.2.2 (htr' hk).1, (htr' hk).2⟩,
      fun hk => hcl.1 (hpad' hk)⟩

theorem dpe_padArb_BASE64_MIME : die_PadArb DataEncodingSpec.BASE64_MIME :=
  dpe_padArb_gen _ eq rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)
    (fun bit vt hb => by
      rw [show DataEncodingSpec.BASE64_MIME.ctbEff = true by decide]
      exact dpe_baseSpec_true bit _ vt (by rw [hb]; decide) (by rw [hb]; decide))

theorem dpe_padArb_BASE64_MIME_PERMISSIVE : die_PadArb DataEncodingSpec.BASE64_MIME_PERMISSIVE :=
  dpe_padArb_gen _ eq rfl rfl (by decide) (by decide) (by decide) (by decide +kernel)
    (fun bit vt hb => by
      rw [show DataEncodingSpec.BASE64_MIME_PERMISSIVE.ctbEff = false by decide,
        show DataEncodingSpec.BASE64_MIME_PERMISSIVE.msb = true by decide]
      exact dpe_baseSpec_false bit vt (by rw [hb]; decide) (by rw [hb]; decide))

end DataEncodingProofs
