/-
  Adapted profile: `Encoding`-level C-ENC-MUT for every valid table, wrapped or not, and
  its instances for the 18 constants, in particular `BASE64_MIME` and
  `BASE64_MIME_PERMISSIVE` (the two wrapped constants).
-/
import Proofs.EncodeWrap
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- C-ENC-MUT (adapted body), generic over valid tables, including wrapping. -/
theorem encode_mut_generic_all {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (input output : Slice Std.U8) (hl : input.length ≤ Usize.max / 512)
    (ho : output.length = P.encodedLen input.length) :
    adapted.Encoding.encode_mut_adapted e input output ⦃ res =>
      vals res = P.encode (vals input) ⦄ := by
  cases hP : P.wrap with
  | none => exact encode_mut_generic F hP input output hl ho
  | some ws =>
    obtain ⟨wd, sep⟩ := ws
    have h1 := F.bit_lo; have h2 := F.bit_hi
    have hmx : 16 * input.length + 600 ≤ Usize.max := by
      have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
      have := Nat.div_mul_le_self Usize.max 512; omega
    have hlv : input.len.val = input.length := by simp [Slice.len, Slice.length]
    have hwf := F.wrap
    simp only [hP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, ne_eq] at hwf
    obtain ⟨⟨⟨⟨⟨hw0, hw1⟩, hsne⟩, _⟩, hmod⟩, hsle⟩ := hwf
    unfold adapted.Encoding.encode_mut_adapted
    apply WP.spec_bind (encode_len_generic F input.len (by rw [hlv]; exact hl)); intro i2 hi2
    have : Slice.len output = i2 := by
      apply UScalar.eq_of_val_eq; rw [hi2, hlv, ← ho]; simp [Slice.len, Slice.length]
    simp only [massert, this, ite_true, bind_ok]
    apply WP.spec_bind F.bit_spec; intro b hb
    apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
    apply WP.spec_bind F.msb_spec; intro m hm
    apply WP.spec_bind F.pad_spec; intro o ho'
    apply WP.spec_bind F.wrap_spec; intro w hw
    apply WP.spec_bind F.sym_a_spec; intro a ha
    simp only [hP] at hw
    obtain ⟨c, s, rfl, hc, hs⟩ := hw
    have hsl : s.length = sep.length := by rw [← hs]; simp [Slice.length]
    have hvs : vals s = sep := hs
    have hos : o.isSome = P.pad.isSome := by rw [← ho']; cases o <;> rfl
    apply WP.spec_mono (encode_wrap_mut_a_some_spec b m a P.symbols (by omega) (by omega)
      (by intro q hq; rw [ha q hq, hb]) o c s (by omega) (by omega)
      (by rw [hsl]; intro h; apply hsne; exact List.eq_nil_of_length_eq_zero h)
      (by omega) (by rw [hc, hb]; exact hmod) input output hmx
      (by rw [ho]; simp [Params.encodedLen, hP, hos, hb, hc, hsl]))
    intro res hres
    rw [hres, ho', hb, hm, hc, hvs]
    simp [Params.encode, hP]

/-- C-ENC-MUT on the adapted body, for every standard constant (wrapped or not): the output
buffer receives exactly the specification's encoding of the input. -/
theorem encode_mut_consts_all : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧
    ∀ input output : Slice Std.U8, input.length ≤ Usize.max / 512 →
    output.length = p.2.encodedLen input.length →
    ∃ res, adapted.Encoding.encode_mut_adapted e input output = ok res ∧
      vals res = p.2.encode (vals input) := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  exact ⟨e, he, fun input output hl ho =>
    spec_result_ok (encode_mut_generic_all (facts_of_valid hv) input output hl ho)⟩

/-- C-ENC-MUT for `BASE64_MIME` (wrapped at 76 columns with `"\r\n"`). -/
theorem encode_mut_BASE64_MIME :
    data_encoding.BASE64_MIME = ok data_encoding.BASE64_MIME_IMPL ∧
    ∀ input output : Slice Std.U8, input.length ≤ Usize.max / 512 →
    output.length = DataEncodingSpec.BASE64_MIME.encodedLen input.length →
    ∃ res, adapted.Encoding.encode_mut_adapted data_encoding.BASE64_MIME_IMPL input output = ok res ∧
      vals res = DataEncodingSpec.BASE64_MIME.encode (vals input) :=
  ⟨valid_BASE64_MIME.1, fun input output hl ho =>
    spec_result_ok (encode_mut_generic_all (facts_of_valid valid_BASE64_MIME.2) input output hl ho)⟩

/-- C-ENC-MUT for `BASE64_MIME_PERMISSIVE`. -/
theorem encode_mut_BASE64_MIME_PERMISSIVE :
    data_encoding.BASE64_MIME_PERMISSIVE = ok data_encoding.BASE64_MIME_PERMISSIVE_IMPL ∧
    ∀ input output : Slice Std.U8, input.length ≤ Usize.max / 512 →
    output.length = DataEncodingSpec.BASE64_MIME_PERMISSIVE.encodedLen input.length →
    ∃ res, adapted.Encoding.encode_mut_adapted data_encoding.BASE64_MIME_PERMISSIVE_IMPL input output =
        ok res ∧
      vals res = DataEncodingSpec.BASE64_MIME_PERMISSIVE.encode (vals input) :=
  ⟨valid_BASE64_MIME_PERMISSIVE.1, fun input output hl ho =>
    spec_result_ok (encode_mut_generic_all (facts_of_valid valid_BASE64_MIME_PERMISSIVE.2)
      input output hl ho)⟩

end DataEncodingProofs
