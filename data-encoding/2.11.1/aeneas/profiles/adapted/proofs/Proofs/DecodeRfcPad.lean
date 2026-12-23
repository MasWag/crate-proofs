/-
  Adapted profile: C-RFC "only if" half (M-DEC-CANON-PAD lifted to `decode_mut_adapted`) for the
  padded constants BASE32, BASE32HEX, BASE64 and BASE64URL, from the converse of C-DEC-MUT-OK
  (`Ok` only when the model accepts, with the model's output).
-/
import Proofs.DecodeRfc
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

set_option maxRecDepth 100000 in
theorem rfc_padded_facts_consts :
    (consts.map Prod.snd).all (fun P => !plainPadded P || (P.ctbEff && P.translateFrom.isEmpty)) = true := by
  decide +kernel

/-- C-RFC, "only if" half, on the adapted body, for the padded constants, given the converse of
C-DEC-MUT-OK for them: when the padding character occurs only in the last block of the input
and `decode_mut` returns `Ok n`, the input is the RFC (model) encoding of the decoded prefix. -/
theorem rfc_canon_pad_of_conv (p : Result Encoding × Params) (hp : p ∈ consts)
    (hplain : plainPadded p.2 = true)
    (hconv : ∃ e, p.1 = ok e ∧ ∀ (input output : Slice Std.U8) (m : Nat),
      input.length ≤ Usize.max / 8 → p.2.decodeLen input.length = .ok m → output.length = m →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∀ n : Std.Usize, res.1 = core.result.Result.Ok n →
          ∃ x, p.2.decode (vals input) = .ok x ∧ n.val = x.length ∧ (vals res.2).take n.val = x) :
    ∃ e, p.1 = ok e ∧ ∀ (input output : Slice Std.U8) (m pv : Nat), p.2.pad = some pv →
      input.length ≤ Usize.max / 8 → p.2.decodeLen input.length = .ok m → output.length = m →
      (∀ c ∈ (vals input).take (input.length - decLen p.2.bit), c ≠ pv) →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∀ n : Std.Usize, res.1 = core.result.Result.Ok n →
          p.2.encode ((vals res.2).take n.val) = vals input := by
  obtain ⟨e, he, hc⟩ := hconv
  obtain ⟨e2, he2, hv⟩ := consts_valid p hp
  have hee : e2 = e := by rw [he] at he2; simpa using he2.symm
  subst hee
  have F := facts_of_valid hv
  have hsym : p.2.symbols.length ≤ 2 ^ p.2.bit := by
    have := symbols_len_consts
    simp only [List.all_eq_true, List.mem_map, beq_iff_eq] at this
    rw [this p.2 ⟨p, hp, rfl⟩]
  have hf : p.2.ctbEff = true ∧ p.2.translateFrom = [] := by
    have := rfc_padded_facts_consts
    simp only [List.all_eq_true, List.mem_map] at this
    have h := this p.2 ⟨p, hp, rfl⟩
    rw [hplain] at h
    simpa using h
  have hig : p.2.ignored = [] := by
    simp only [plainPadded, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hplain
    simp [Params.ignored, hplain.2, hplain.1.2]
  refine ⟨e2, he, fun input output m pv hpad hl hdl ho hlast => ?_⟩
  obtain ⟨res, hres, hok⟩ := hc input output m hl hdl ho
  refine ⟨res, hres, fun n hn => ?_⟩
  obtain ⟨x, hx, _, htake⟩ := hok n hn
  rw [htake]
  exact m_dec_canon_pad p.2 pv F.bit_lo F.bit_hi hsym hpad hf.1 hf.2 hig _ _
    (by rw [vals_length]; exact hlast) hx

end DataEncodingProofs
