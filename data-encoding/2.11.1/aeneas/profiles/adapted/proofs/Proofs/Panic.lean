/-
  Adapted profile: documented panics of `encode_mut` and `decode_mut` (C-PANIC-ENC-MUT,
  C-PANIC-DEC-MUT) on the adapted bodies, for the 18 standard constants.
-/
import Proofs.ApiConsts
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- C-PANIC-ENC-MUT (adapted body), for every standard constant: within the length limit, an
output buffer whose length is not the documented encoded length makes `encode_mut` fail. -/
theorem panic_encode_mut_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧
    ∀ input output : Slice Std.U8, input.length ≤ Usize.max / 512 →
    output.length ≠ p.2.encodedLen input.length →
    ∃ err, adapted.Encoding.encode_mut_adapted e input output = fail err := by
  intro p hp
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  refine ⟨e, he, fun input output hl ho => ?_⟩
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  obtain ⟨r, hr, hrv⟩ := spec_result_ok
    (encode_len_generic (facts_of_valid hv) input.len (by rw [hilv]; exact hl))
  have hne : ¬ (Slice.len output = r) := by
    intro h
    apply ho
    have := congrArg UScalar.val h
    rw [hrv, hilv] at this
    simpa [Slice.len, Slice.length] using this
  refine ⟨Error.assertionFailure, ?_⟩
  unfold adapted.Encoding.encode_mut_adapted
  simp only [hr, bind_ok, massert, hne, ite_false, bind_fail]

/-- C-PANIC-DEC-MUT (adapted body), for every standard constant: within the length limit, an
input length rejected by `decode_len`, or an output buffer whose length is not the documented
decoded length, makes `decode_mut` fail. -/
theorem panic_decode_mut_consts : ∀ p ∈ consts, ∃ e, p.1 = ok e ∧
    ∀ input output : Slice Std.U8, input.length ≤ Usize.max / 8 →
    ((∃ q, p.2.decodeLen input.length = .lengthErr q) ∨
      (∃ m, p.2.decodeLen input.length = .ok m ∧ output.length ≠ m)) →
    ∃ err, adapted.Encoding.decode_mut_adapted e input output = fail err := by
  intro p hp
  obtain ⟨e, he, hlen⟩ := decode_len_consts p hp
  refine ⟨e, he, fun input output hl hbad => ?_⟩
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  obtain ⟨r, hr, hrel⟩ := hlen input.len (by rw [hilv]; exact hl)
  rw [hilv] at hrel
  refine ⟨Error.assertionFailure, ?_⟩
  unfold adapted.Encoding.decode_mut_adapted
  simp only [hr, bind_ok]
  cases r with
  | Err d =>
    simp [adapted.ok_eq_a, massert]
  | Ok n =>
    have hne : ¬ (n = Slice.len output) := by
      intro h
      rcases hbad with ⟨q, hq⟩ | ⟨m, hm, hom⟩
      · rw [hq] at hrel; simp [lenRel] at hrel
      · rw [hm] at hrel
        simp only [lenRel] at hrel
        apply hom
        have := congrArg UScalar.val h
        rw [hrel] at this
        simpa [Slice.len, Slice.length] using this.symm
    simp [adapted.ok_eq_a, massert, hne]

end DataEncodingProofs
