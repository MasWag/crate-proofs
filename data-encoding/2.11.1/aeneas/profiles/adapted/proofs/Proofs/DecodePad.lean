/-
  Adapted profile: `Encoding`-level padded decode round trip (C-ROUNDTRIP, padded part) for the
  standard constants with padding and without wrapping or ignored characters
  (BASE32, BASE32HEX, BASE64, BASE64URL).
-/
import Proofs.DecodePadImpl
import Proofs.DecodeApi
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- The padding character is ASCII and classified as padding (checked per constant). -/
def padOk (P : Params) : Bool :=
  match P.pad with
  | some c => c < 128 && classByte (P.classify c) == 130
  | none => true

/-- Constants covered by the padded round trip. -/
def plainPadded (P : Params) : Bool := P.pad.isSome && P.wrap.isNone && P.ignore.isEmpty

set_option maxRecDepth 100000 in
theorem padOk_consts : (consts.map Prod.snd).all (fun P => padOk P) = true := by
  decide +kernel

theorem decode_roundtrip_pad_generic {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (hplain : plainPadded P = true) (hinv : symInv P = true) (hpok : padOk P = true)
    (x : Slice Std.U8) (input output : Slice Std.U8)
    (hin : vals input = P.encode (vals x))
    (ho : output.length = input.length / decLen P.bit * encLen P.bit)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.Encoding.decode_mut_adapted e input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  simp only [plainPadded, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hplain
  obtain ⟨⟨⟨pv, hpad⟩, hwr⟩, hign⟩ := hplain
  have henc : P.encode (vals x) = encode P.bit P.msb P.symbols (some pv) (vals x) := by
    simp [Params.encode, hwr, hpad]
  rw [henc] at hin
  have hig : P.ignored = [] := by simp [Params.ignored, hign, hwr]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hdiv : input.length % decLen P.bit = 0 := by
    rw [← vals_length, hin, (encode_some_length P.bit h1 h2 P.msb P.symbols pv _ (vals_lt x)).2]
    unfold encodedLenPad; exact Nat.mul_mod_left _ _
  have hpv : pv < 128 ∧ classByte (P.classify pv) = 130 := by
    simp only [padOk, hpad, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpok; exact hpok
  unfold adapted.Encoding.decode_mut_adapted
  apply WP.spec_bind (decode_len_generic F input.len (by rw [hilv]; exact hl)); intro r hr
  unfold Params.decodeLen at hr
  simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false, hilv, hdiv, ite_true] at hr
  cases r with
  | Err _ => simp [lenRel] at hr
  | Ok n =>
    simp only [lenRel] at hr
    have hn : n = Slice.len output := by
      apply UScalar.eq_of_val_eq; rw [hr]; simp [Slice.len, Slice.length, ho]
    simp only [adapted.ok_eq_a, hn, decide_true, bind_ok, massert, ite_true]
    apply WP.spec_bind F.bit_spec; intro b hb
    apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
    apply WP.spec_bind F.msb_spec; intro m hm
    apply WP.spec_bind F.pad_spec; intro o ho'
    rw [hpad] at ho'
    obtain ⟨p8, rfl, hp8⟩ : ∃ p8 : Std.U8, o = some p8 ∧ p8.val = pv := by
      cases o with
      | none => simp at ho'
      | some p8 => exact ⟨p8, rfl, by simpa using ho'⟩
    have hos : core.option.Option.is_some (some p8) = true := rfl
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
    have hpvt : vt.val[p8.val]! = PADDING := by
      apply UScalar.eq_of_val_eq
      rw [hvt _ (by rw [hp8]; omega), hp8, hpv.2]; unfold PADDING; rfl
    have hin' : vals input = encode b.val m P.symbols (some p8.val) (vals x) := by
      rw [hin, hb, hm, hp8]
    apply WP.spec_mono (decode_wrap_mut_a_roundtrip_pad b m c vt P.symbols (by omega) (by omega)
      hval p8 hpvt (vals x) (vals_lt x) input output hin' (by rw [ho, hb]) hl)
    intro res hres
    rw [vals_length] at hres
    exact hres

/-- C-ROUNDTRIP (padded part, adapted body): for BASE32, BASE32HEX, BASE64 and BASE64URL,
decoding the specification's encoding of any byte string into a buffer of the documented
`decode_len` size returns `Ok` with its length, and the first that many output bytes are exactly
those bytes. -/
theorem decode_roundtrip_pad_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ x input output : Slice Std.U8, vals input = p.2.encode (vals x) →
    output.length = input.length / decLen p.2.bit * encLen p.2.bit → input.length ≤ Usize.max / 8 →
    ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x := by
  intro p hp hplain
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  have hinv : symInv p.2 = true := by
    have := symInv_consts
    simp only [List.all_eq_true, List.mem_map] at this
    exact this p.2 ⟨p, hp, rfl⟩
  have hpok : padOk p.2 = true := by
    have := padOk_consts
    simp only [List.all_eq_true, List.mem_map] at this
    exact this p.2 ⟨p, hp, rfl⟩
  exact ⟨e, he, fun x input output hin ho hl =>
    spec_result_ok (decode_roundtrip_pad_generic (facts_of_valid hv) hplain hinv hpok x input output
      hin ho hl)⟩

/-- C-ROUNDTRIP (padded part, adapted bodies): for BASE32, BASE32HEX, BASE64 and BASE64URL,
`encode_mut_adapted` followed by `decode_mut_adapted` (into a buffer of the documented
`decode_len` size of the encoded length) returns `Ok` with the input length, and the first that
many output bytes are exactly the input. -/
theorem encode_decode_roundtrip_pad_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ x out0 dout : Slice Std.U8, x.length ≤ Usize.max / 512 →
    out0.length = p.2.encodedLen x.length →
    dout.length = out0.length / decLen p.2.bit * encLen p.2.bit →
    ∃ enc, adapted.Encoding.encode_mut_adapted e x out0 = ok enc ∧
    ∃ res, adapted.Encoding.decode_mut_adapted e enc dout = ok res ∧
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = vals x := by
  intro p hp hplain
  have hw : p.2.wrap = none := by
    simp only [plainPadded, Bool.and_eq_true, Option.isNone_iff_eq_none] at hplain; exact hplain.1.2
  obtain ⟨e, he, henc⟩ := encode_mut_consts p hp hw
  obtain ⟨e', he', hdec⟩ := decode_roundtrip_pad_consts p hp hplain
  have hee : e' = e := by rw [he] at he'; simpa using he'.symm
  subst hee
  refine ⟨e', he', fun x out0 dout hl ho hd => ?_⟩
  obtain ⟨enc, hencEq, hencv⟩ := henc x out0 hl ho
  obtain ⟨e2, he2, hv⟩ := consts_valid p hp
  have hee2 : e2 = e' := by rw [he'] at he2; simpa using he2.symm
  subst hee2
  have F := facts_of_valid hv
  have h1 := F.bit_lo; have h2 := F.bit_hi
  obtain ⟨pv, hpad⟩ : ∃ pv, p.2.pad = some pv := by
    simp only [plainPadded, Bool.and_eq_true, Option.isSome_iff_exists] at hplain; exact hplain.1.1
  have hencl : enc.length = out0.length := by
    rw [← vals_length, hencv, ho]
    simp only [Params.encode, Params.encodedLen, hw, hpad]
    rw [(encode_some_length _ h1 h2 _ _ pv _ (vals_lt x)).2, vals_length]
    simp [encodedLenUnwrapped]
  have hencb : enc.length ≤ 8 * x.length + 8 := by
    rw [hencl, ho]
    have := lenUnwrapped_le p.2.bit h1 h2 true x.length
    simpa [Params.encodedLen, hw, hpad, encodedLenUnwrapped] using this
  have hmx : 8 * x.length + 8 ≤ Usize.max / 8 := by
    have : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
    have := Nat.div_mul_le_self Usize.max 512
    have := Nat.div_mul_le_self Usize.max 8
    omega
  obtain ⟨res, hres, hpost⟩ := hdec x enc dout hencv (by rw [hd, hencl]) (by omega)
  exact ⟨enc, hencEq, res, hres, hpost⟩

end DataEncodingProofs
