/-
  Adapted profile: contracts of the adapted `Encoding` methods for the 18 constants.
  Subjects are the adapted functions (`encode_len_adapted`, `encode_mut_adapted`,
  `decode_len_adapted`), not the release methods; see ../specification.md.
-/
import Proofs.DecodeLen
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- C-ENC-LEN on the adapted body, for every standard constant. -/
theorem encode_len_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧ ∀ len : Std.Usize,
    len.val ≤ Usize.max / 512 →
    ∃ r, adapted.Encoding.encode_len_adapted e len = ok r ∧ r.val = p.2.encodedLen len.val := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  exact ⟨e, he, fun len hl => spec_result_ok (encode_len_generic (facts_of_valid hv) len hl)⟩

/-- C-ENC-MUT on the adapted body, for every unwrapped standard constant (all except the
two `BASE64_MIME` constants): the output buffer receives exactly the specification's
encoding of the input. -/
theorem encode_mut_consts : ∀ p ∈ consts, p.2.wrap = none → ∃ e, p.1 = ok e ∧
    ∀ input output : Slice Std.U8, input.length ≤ Usize.max / 512 →
    output.length = p.2.encodedLen input.length →
    ∃ res, adapted.Encoding.encode_mut_adapted e input output = ok res ∧
      vals res = p.2.encode (vals input) := by
  intro p hp hw
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  exact ⟨e, he, fun input output hl ho =>
    spec_result_ok (encode_mut_generic (facts_of_valid hv) hw input output hl ho)⟩

/-- C-DEC-LEN on the adapted body, for every standard constant. -/
theorem decode_len_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧ ∀ len : Std.Usize,
    len.val ≤ Usize.max / 8 →
    ∃ r, adapted.Encoding.decode_len_adapted e len = ok r ∧ lenRel r (p.2.decodeLen len.val) := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  exact ⟨e, he, fun len hl => spec_result_ok (decode_len_generic (facts_of_valid hv) len hl)⟩

end DataEncodingProofs
