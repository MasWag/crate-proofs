/-
  Adapted profile: `Encoding`-level decode round trip (C-ROUNDTRIP, unpadded part) for the
  standard constants without padding, wrapping or ignored characters.
-/
import Proofs.DecodeImpl
import Proofs.Canonical
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- The values table inverts the alphabet on symbol values (checked per constant). -/
def symInv (P : Params) : Bool :=
  (List.range (2 ^ P.bit)).all (fun v =>
    P.symbols.getD v 0 < 256 && classByte (P.classify (P.symbols.getD v 0)) == v)

/-- Constants covered by the unpadded round trip. -/
def plainUnpadded (P : Params) : Bool := P.pad.isNone && P.wrap.isNone && P.ignore.isEmpty

set_option maxRecDepth 100000 in
theorem symInv_consts : (consts.map Prod.snd).all (fun P => symInv P) = true := by
  decide +kernel

theorem decode_roundtrip_generic {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (hplain : plainUnpadded P = true) (hinv : symInv P = true)
    (x : Slice Std.U8) (input output : Slice Std.U8)
    (hin : vals input = P.encode (vals x)) (ho : output.length = x.length)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.Encoding.decode_mut_adapted e input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧ vals res.2 = vals x ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  simp only [plainUnpadded, Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at hplain
  obtain ⟨⟨hpad, hwr⟩, hign⟩ := hplain
  have henc : P.encode (vals x) = encode P.bit P.msb P.symbols none (vals x) := by
    simp [Params.encode, hwr, hpad]
  rw [henc] at hin
  have hlen : input.length = encodedLenBase P.bit x.length := by
    rw [← vals_length, hin, encode_none_length P.bit h1 h2 P.msb P.symbols _ (vals_lt x), vals_length]
  obtain ⟨hbits, hzb, _, _, _⟩ := unpadded_bits P.bit h1 h2 x.length
  generalize ceilDiv (8 * (x.length - encLen P.bit * (x.length / encLen P.bit))) P.bit * P.bit -
    8 * (x.length - encLen P.bit * (x.length / encLen P.bit)) = t at hbits hzb
  have hig : P.ignored = [] := by simp [Params.ignored, hign, hwr]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hvalid : validUnpadLen P.bit input.length = true := by
    unfold validUnpadLen; rw [hlen, Nat.mul_comm, hbits]
    simp only [decide_eq_true_eq]; omega
  have hdl : input.length * P.bit / 8 = x.length := by
    rw [hlen, Nat.mul_comm, hbits]; omega
  unfold adapted.Encoding.decode_mut_adapted
  apply WP.spec_bind (decode_len_generic F input.len (by rw [hilv]; exact hl)); intro r hr
  unfold Params.decodeLen at hr
  simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false, hilv, hvalid, ite_true] at hr
  cases r with
  | Err _ => simp [lenRel] at hr
  | Ok n =>
    simp only [lenRel] at hr
    have hn : n = Slice.len output := by
      apply UScalar.eq_of_val_eq; rw [hr, hdl]; simp [Slice.len, Slice.length, ho]
    simp only [adapted.ok_eq_a, hn, decide_true, bind_ok, massert, ite_true]
    apply WP.spec_bind F.bit_spec; intro b hb
    apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
    apply WP.spec_bind F.msb_spec; intro m hm
    apply WP.spec_bind F.pad_spec; intro o ho'
    have hos : core.option.Option.is_some o = false := by
      rw [hpad] at ho'; cases o <;> simp_all
    apply WP.spec_bind F.has_ignore_spec; intro hi hhi
    have hif : hi = false := by
      rw [hhi]; simp [tableTail, hwr, hig]
    apply WP.spec_bind F.ctb_spec; intro c hc
    apply WP.spec_bind F.val_a_spec; intro vt hvt
    rw [hos, hif]
    have hval : ∀ v < 2 ^ b.val, (vt.val[P.symbols.getD v 0]!).val = v := by
      intro v hv
      have := hinv
      simp only [symInv, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at this
      rw [hb] at hv
      obtain ⟨hlt, heq⟩ := this v hv
      rw [hvt _ hlt, heq]
    apply WP.spec_mono (decode_wrap_mut_a_roundtrip_nopad b m c vt P.symbols (by omega) (by omega)
      hval (vals x) (vals_lt x) input output (by rw [hin, hb, hm]) (by rw [ho, vals_length]) hl)
    intro res hres
    rw [vals_length] at hres
    exact hres

/-- C-ROUNDTRIP (unpadded part, adapted body): for the 12 constants without padding, wrapping
or ignored characters, decoding the specification's encoding of any byte string returns `Ok`
with its length and writes exactly those bytes. -/
theorem decode_roundtrip_consts : ∀ p ∈ consts, plainUnpadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ x input output : Slice Std.U8, vals input = p.2.encode (vals x) →
    output.length = x.length → input.length ≤ Usize.max / 8 →
    ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧ vals res.2 = vals x := by
  intro p hp hplain
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  have hinv : symInv p.2 = true := by
    have := symInv_consts
    simp only [List.all_eq_true, List.mem_map] at this
    exact this p.2 ⟨p, hp, rfl⟩
  exact ⟨e, he, fun x input output hin ho hl =>
    spec_result_ok (decode_roundtrip_generic (facts_of_valid hv) hplain hinv x input output hin ho hl)⟩

/-- C-ROUNDTRIP (unpadded part, adapted bodies): for the 12 constants without padding, wrapping
or ignored characters, `encode_mut_adapted` followed by `decode_mut_adapted` on a buffer of the
input's length returns `Ok` with that length and writes back exactly the input bytes. -/
theorem encode_decode_roundtrip_consts : ∀ p ∈ consts, plainUnpadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ x out0 dout : Slice Std.U8, x.length ≤ Usize.max / 512 →
    out0.length = p.2.encodedLen x.length → dout.length = x.length →
    ∃ enc, adapted.Encoding.encode_mut_adapted e x out0 = ok enc ∧
    ∃ res, adapted.Encoding.decode_mut_adapted e enc dout = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧ vals res.2 = vals x := by
  intro p hp hplain
  have hw : p.2.wrap = none := by
    simp only [plainUnpadded, Bool.and_eq_true, Option.isNone_iff_eq_none] at hplain; exact hplain.1.2
  obtain ⟨e, he, henc⟩ := encode_mut_consts p hp hw
  obtain ⟨e', he', hdec⟩ := decode_roundtrip_consts p hp hplain
  have hee : e' = e := by rw [he] at he'; simpa using he'.symm
  subst hee
  refine ⟨e', he', fun x out0 dout hl ho hd => ?_⟩
  obtain ⟨enc, hencEq, hencv⟩ := henc x out0 hl ho
  obtain ⟨e2, he2, hv⟩ := consts_valid p hp
  have hee2 : e2 = e' := by rw [he'] at he2; simpa using he2.symm
  subst hee2
  have F := facts_of_valid hv
  have h1 := F.bit_lo; have h2 := F.bit_hi
  simp only [plainUnpadded, Bool.and_eq_true, Option.isNone_iff_eq_none] at hplain
  have hpad := hplain.1.1
  have hencl : enc.length ≤ 8 * x.length + 8 := by
    rw [← vals_length, hencv]
    simp only [Params.encode, hw, hpad]
    rw [encode_none_length _ h1 h2 _ _ _ (vals_lt x), vals_length]
    have := lenUnwrapped_le p.2.bit h1 h2 false x.length
    simpa [encodedLenUnwrapped] using this
  have hmx : 8 * x.length + 8 ≤ Usize.max / 8 := by
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    have := Nat.div_mul_le_self Usize.max 512
    have := Nat.div_mul_le_self Usize.max 8
    omega
  obtain ⟨res, hres, hpost⟩ := hdec x enc dout hencv hd (by omega)
  exact ⟨enc, hencEq, res, hres, hpost⟩

end DataEncodingProofs
