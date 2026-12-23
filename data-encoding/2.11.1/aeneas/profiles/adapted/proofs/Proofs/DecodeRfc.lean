/-
  Adapted profile: C-RFC-VECTORS (RFC 4648 §10 vectors, both directions) and C-RFC (decode
  side) for HEXUPPER, BASE32, BASE32HEX, BASE64 and BASE64URL, derived from the general
  adapted-body theorems and kernel evaluation of the specification model.
-/
import Proofs.DecodeErr
import Proofs.DecodePad
import Proofs.EncodeWrapApi
import Proofs.DecodeRfcMath
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-! ## Slices from byte lists -/

theorem rfc_slice_of (l : List Nat) (hl : ∀ y ∈ l, y < 256) (hlen : l.length ≤ Usize.max) :
    ∃ s : Slice Std.U8, vals s = l := by
  let f : (y : Nat) → y ∈ l → Std.U8 := fun y hy => U8.ofNatCore y (by
    have := hl y hy; simp [UScalarTy.U8_numBits_eq]; omega)
  refine ⟨Slice.from (l.pmap f (fun _ h => h)) (by simpa using hlen), ?_⟩
  unfold vals
  rw [Slice.from_val, List.map_pmap]
  conv_rhs => rw [← List.pmap_eq_self.mpr (fun a _ => rfl : ∀ a (h : a ∈ l), (fun a _ => a) a h = a)]
  apply List.pmap_congr_left
  intro a h _ _
  exact U8.ofNatCore_val_eq _

/-! ## RFC 4648 §10 vectors -/

def rfcB64 : List (List Nat × List Nat) :=
  rfcInputs.zip (["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"].map ascii)
def rfcB32 : List (List Nat × List Nat) :=
  rfcInputs.zip (["", "MY======", "MZXQ====", "MZXW6===", "MZXW6YQ=", "MZXW6YTB",
    "MZXW6YTBOI======"].map ascii)
def rfcB32Hex : List (List Nat × List Nat) :=
  rfcInputs.zip (["", "CO======", "CPNG====", "CPNMU===", "CPNMUOG=", "CPNMUOJ1",
    "CPNMUOJ1E8======"].map ascii)
def rfcB16 : List (List Nat × List Nat) :=
  rfcInputs.zip (["", "66", "666F", "666F6F", "666F6F62", "666F6F6261", "666F6F626172"].map ascii)

/-- Model facts checked on each vector: the model encoding is the RFC output, the model decodes
the RFC output back, the decoded length is `decode_len`, and the sizes are small. -/
def rfcVecOk (P : Params) (vecs : List (List Nat × List Nat)) : Bool :=
  vecs.all fun v => P.encode v.1 == v.2 && P.encodedLen v.1.length == v.2.length &&
    P.decode v.2 == .ok v.1 &&
    P.decodeLen v.2.length == .ok (v.2.length / decLen P.bit * encLen P.bit) &&
    v.1.all (· < 256) && decide (v.2.length ≤ 64) && decide (v.1.length ≤ 64)

theorem rfcVecOk_all : rfcVecOk DataEncodingSpec.BASE64 rfcB64 = true ∧
    rfcVecOk DataEncodingSpec.BASE32 rfcB32 = true ∧
    rfcVecOk DataEncodingSpec.BASE32HEX rfcB32Hex = true ∧
    rfcVecOk DataEncodingSpec.HEXUPPER rfcB16 = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem rfcVecOk_mem {P : Params} {vecs : List (List Nat × List Nat)} (h : rfcVecOk P vecs = true)
    {v : List Nat × List Nat} (hv : v ∈ vecs) :
    P.encode v.1 = v.2 ∧ P.encodedLen v.1.length = v.2.length ∧ P.decode v.2 = .ok v.1 ∧
    P.decodeLen v.2.length = .ok (v.2.length / decLen P.bit * encLen P.bit) ∧
    (∀ y ∈ v.1, y < 256) ∧ v.2.length ≤ 64 ∧ v.1.length ≤ 64 := by
  unfold rfcVecOk at h
  rw [List.all_eq_true] at h
  have := h v hv
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := this
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Generic RFC-vector theorem, encode direction (from C-ENC-MUT). -/
theorem rfc_encode_vectors (p : Result Encoding × Params) (hp : p ∈ consts)
    (vecs : List (List Nat × List Nat)) (h : rfcVecOk p.2 vecs = true) : ∃ e, p.1 = ok e ∧
    ∀ v ∈ vecs, ∀ input output : Slice Std.U8, vals input = v.1 → output.length = v.2.length →
      ∃ res, adapted.Encoding.encode_mut_adapted e input output = ok res ∧ vals res = v.2 := by
  obtain ⟨e, he, henc⟩ := encode_mut_consts_all p hp
  refine ⟨e, he, fun v hv input output hin ho => ?_⟩
  obtain ⟨h1, h2, _, _, _, h6, h7⟩ := rfcVecOk_mem h hv
  have hU : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
  have hil : input.length = v.1.length := by rw [← vals_length, hin]
  obtain ⟨res, hres, hv'⟩ := henc input output (by rw [hil]; omega) (by rw [ho, hil, h2])
  exact ⟨res, hres, by rw [hv', hin, h1]⟩

/-- Generic RFC-vector theorem, decode direction, for unpadded ignore-free constants (from
C-DEC-MUT-OK on arbitrary input). -/
theorem rfc_decode_vectors_unpad (p : Result Encoding × Params) (hp : p ∈ consts)
    (hplain : plainUnpadded p.2 = true)
    (vecs : List (List Nat × List Nat)) (h : rfcVecOk p.2 vecs = true) : ∃ e, p.1 = ok e ∧
    ∀ v ∈ vecs, ∀ input output : Slice Std.U8, vals input = v.2 →
      output.length = v.2.length / decLen p.2.bit * encLen p.2.bit →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = v.1.length ∧
          (vals res.2).take n.val = v.1 := by
  obtain ⟨e, he, hdec⟩ := decode_mut_ok_consts p hp hplain
  refine ⟨e, he, fun v hv input output hin ho => ?_⟩
  obtain ⟨_, _, h3, h4, _, h6, _⟩ := rfcVecOk_mem h hv
  have hU : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
  have hil : input.length = v.2.length := by rw [← vals_length, hin]
  obtain ⟨res, hres, n, hn, hnx, _, htake⟩ := hdec input output _ (by rw [hil]; omega)
    (by rw [hil]; exact h4) ho v.1 (by rw [hin]; exact h3)
  exact ⟨res, hres, n, hn, hnx, htake⟩

/-- Generic RFC-vector theorem, decode direction, for padded constants (from the padded round
trip: each RFC output is the model encoding of its input). -/
theorem rfc_decode_vectors_pad (p : Result Encoding × Params) (hp : p ∈ consts)
    (hplain : plainPadded p.2 = true)
    (vecs : List (List Nat × List Nat)) (h : rfcVecOk p.2 vecs = true) : ∃ e, p.1 = ok e ∧
    ∀ v ∈ vecs, ∀ input output : Slice Std.U8, vals input = v.2 →
      output.length = v.2.length / decLen p.2.bit * encLen p.2.bit →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = v.1.length ∧
          (vals res.2).take n.val = v.1 := by
  obtain ⟨e, he, hdec⟩ := decode_roundtrip_pad_consts p hp hplain
  refine ⟨e, he, fun v hv input output hin ho => ?_⟩
  obtain ⟨h1, _, _, _, h5, h6, h7⟩ := rfcVecOk_mem h hv
  have hU : Usize.max ≥ 2 ^ 32 - 1 := by scalar_tac
  have hil : input.length = v.2.length := by rw [← vals_length, hin]
  obtain ⟨x, hx⟩ := rfc_slice_of v.1 h5 (by omega)
  have hxl : x.length = v.1.length := by rw [← vals_length, hx]
  obtain ⟨res, hres, ⟨n, hn, hnx⟩, htake⟩ := hdec x input output (by rw [hin, hx, h1])
    (by rw [ho, hil]) (by rw [hil]; omega)
  exact ⟨res, hres, n, hn, by rw [hnx, hxl], by rw [hnx, htake, hx]⟩

theorem rfc_mem_BASE64 : (data_encoding.BASE64, DataEncodingSpec.BASE64) ∈ consts := by
  unfold consts; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
theorem rfc_mem_BASE32 : (data_encoding.BASE32, DataEncodingSpec.BASE32) ∈ consts := by
  unfold consts; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
theorem rfc_mem_BASE32HEX : (data_encoding.BASE32HEX, DataEncodingSpec.BASE32HEX) ∈ consts := by
  unfold consts; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
theorem rfc_mem_HEXUPPER : (data_encoding.HEXUPPER, DataEncodingSpec.HEXUPPER) ∈ consts := by
  unfold consts; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)
theorem rfc_mem_BASE64URL : (data_encoding.BASE64URL, DataEncodingSpec.BASE64URL) ∈ consts := by
  unfold consts; repeat (first | exact List.Mem.head _ | apply List.Mem.tail)

/-- C-RFC-VECTORS, encode direction (adapted body): RFC 4648 §10 for BASE64, BASE32, BASE32HEX
and HEXUPPER (BASE16). -/
theorem rfc_vectors_encode :
    (∃ e, data_encoding.BASE64 = ok e ∧ ∀ v ∈ rfcB64, ∀ input output : Slice Std.U8,
      vals input = v.1 → output.length = v.2.length →
      ∃ res, adapted.Encoding.encode_mut_adapted e input output = ok res ∧ vals res = v.2) ∧
    (∃ e, data_encoding.BASE32 = ok e ∧ ∀ v ∈ rfcB32, ∀ input output : Slice Std.U8,
      vals input = v.1 → output.length = v.2.length →
      ∃ res, adapted.Encoding.encode_mut_adapted e input output = ok res ∧ vals res = v.2) ∧
    (∃ e, data_encoding.BASE32HEX = ok e ∧ ∀ v ∈ rfcB32Hex, ∀ input output : Slice Std.U8,
      vals input = v.1 → output.length = v.2.length →
      ∃ res, adapted.Encoding.encode_mut_adapted e input output = ok res ∧ vals res = v.2) ∧
    (∃ e, data_encoding.HEXUPPER = ok e ∧ ∀ v ∈ rfcB16, ∀ input output : Slice Std.U8,
      vals input = v.1 → output.length = v.2.length →
      ∃ res, adapted.Encoding.encode_mut_adapted e input output = ok res ∧ vals res = v.2) := by
  obtain ⟨h64, h32, h32h, h16⟩ := rfcVecOk_all
  exact ⟨rfc_encode_vectors _ rfc_mem_BASE64 _ h64, rfc_encode_vectors _ rfc_mem_BASE32 _ h32,
    rfc_encode_vectors _ rfc_mem_BASE32HEX _ h32h, rfc_encode_vectors _ rfc_mem_HEXUPPER _ h16⟩

/-- C-RFC-VECTORS, decode direction (adapted body): every RFC 4648 §10 output decodes, into a
buffer of the documented `decode_len` size, to `Ok |x|` with `x` as the output prefix. -/
theorem rfc_vectors_decode :
    (∃ e, data_encoding.BASE64 = ok e ∧ ∀ v ∈ rfcB64, ∀ input output : Slice Std.U8,
      vals input = v.2 → output.length = v.2.length / 4 * 3 →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = v.1.length ∧
          (vals res.2).take n.val = v.1) ∧
    (∃ e, data_encoding.BASE32 = ok e ∧ ∀ v ∈ rfcB32, ∀ input output : Slice Std.U8,
      vals input = v.2 → output.length = v.2.length / 8 * 5 →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = v.1.length ∧
          (vals res.2).take n.val = v.1) ∧
    (∃ e, data_encoding.BASE32HEX = ok e ∧ ∀ v ∈ rfcB32Hex, ∀ input output : Slice Std.U8,
      vals input = v.2 → output.length = v.2.length / 8 * 5 →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = v.1.length ∧
          (vals res.2).take n.val = v.1) ∧
    (∃ e, data_encoding.HEXUPPER = ok e ∧ ∀ v ∈ rfcB16, ∀ input output : Slice Std.U8,
      vals input = v.2 → output.length = v.2.length / 2 →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = v.1.length ∧
          (vals res.2).take n.val = v.1) := by
  obtain ⟨h64, h32, h32h, h16⟩ := rfcVecOk_all
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact rfc_decode_vectors_pad _ rfc_mem_BASE64 (by decide) _ h64
  · exact rfc_decode_vectors_pad _ rfc_mem_BASE32 (by decide) _ h32
  · exact rfc_decode_vectors_pad _ rfc_mem_BASE32HEX (by decide) _ h32h
  · obtain ⟨e, he, hd⟩ := rfc_decode_vectors_unpad _ rfc_mem_HEXUPPER (by decide) _ h16
    exact ⟨e, he, fun v hv input output hin ho => hd v hv input output hin (by
      rw [ho]; show _ = _ / decLen 4 * encLen 4; simp)⟩

/-! ## C-RFC, decode side -/

/-- C-RFC, decode acceptance (adapted body): for HEXUPPER, BASE32, BASE32HEX, BASE64 and
BASE64URL, `decode_mut` accepts every RFC encoding `s = P.encode x` (into a buffer of the
documented `decode_len` size) and returns `x`. -/
theorem rfc_decode_accepts :
    ∀ p ∈ [(data_encoding.HEXUPPER, DataEncodingSpec.HEXUPPER),
      (data_encoding.BASE32, DataEncodingSpec.BASE32),
      (data_encoding.BASE32HEX, DataEncodingSpec.BASE32HEX),
      (data_encoding.BASE64, DataEncodingSpec.BASE64),
      (data_encoding.BASE64URL, DataEncodingSpec.BASE64URL)], ∃ e, p.1 = ok e ∧
    ∀ x input output : Slice Std.U8, vals input = p.2.encode (vals x) →
      output.length = input.length / decLen p.2.bit * encLen p.2.bit →
      input.length ≤ Usize.max / 8 →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
        (vals res.2).take x.length = vals x := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨e, he, hd⟩ := decode_roundtrip_consts _ rfc_mem_HEXUPPER (by decide)
    refine ⟨e, he, fun x input output hin ho hl => ?_⟩
    have hil : input.length = 2 * x.length := by
      rw [← vals_length, hin]
      show (encode 4 true DataEncodingSpec.symHexUpper none (vals x)).length = _
      rw [encode_none_length 4 (by decide) (by decide) _ _ _ (vals_lt x), vals_length]
      unfold encodedLenBase ceilDiv; omega
    have hox : output.length = x.length := by
      rw [ho, hil]; show 2 * x.length / decLen 4 * encLen 4 = _; simp
    obtain ⟨res, hres, hn, hout⟩ := hd x input output hin hox hl
    exact ⟨res, hres, hn, by rw [hout, ← vals_length, List.take_length]⟩
  · exact decode_roundtrip_pad_consts _ rfc_mem_BASE32 (by decide)
  · exact decode_roundtrip_pad_consts _ rfc_mem_BASE32HEX (by decide)
  · exact decode_roundtrip_pad_consts _ rfc_mem_BASE64 (by decide)
  · exact decode_roundtrip_pad_consts _ rfc_mem_BASE64URL (by decide)

end DataEncodingProofs
