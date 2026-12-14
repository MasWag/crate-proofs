import Proofs.Encode
import Proofs.Decode

open Aeneas Aeneas.Std
open urlencoding

namespace RoundTripProof

/-- The decoder recovers the original bytes from the output of the encoding
loop, provided that the encoded bytes fit in the modeled vector. -/
theorem decode_encode_core (data : Slice U8)
    (hsize : (Codec.encode (data.val.map UScalar.val)).length ≤ Usize.max) :
    ∃ encoded, enc.encode_bytes data = .ok encoded ∧
      ∃ decoded, dec.decode_binary (alloc.vec.Vec.deref encoded.1) = .ok decoded ∧
        match decoded with
        | .Borrowed xs => xs.val.map UScalar.val = data.val.map UScalar.val
        | .Owned xs => xs.val.map UScalar.val = data.val.map UScalar.val := by
  obtain ⟨encoded, hencode, hbytes, _⟩ := EncodeProof.encode_bytes_spec data hsize
  have hbytes : (alloc.vec.Vec.deref encoded.1).val.map UScalar.val =
      Codec.encode (data.val.map UScalar.val) := by simpa [EncodeProof.observe, alloc.vec.Vec.deref, alloc.vec.Vec.val] using hbytes
  obtain ⟨decoded, hdecode, hresult⟩ :=
    UrlencodingVerification.decode_binary_spec (alloc.vec.Vec.deref encoded.1)
  have roundtrip : Codec.decode
      ((alloc.vec.Vec.deref encoded.1).val.map UScalar.val) = data.val.map UScalar.val := by
    rw [hbytes]
    apply Codec.decode_encode
    intro byte hbyte
    obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hbyte
    scalar_tac
  refine ⟨encoded, hencode, decoded, hdecode, ?_⟩
  cases decoded with
  | Borrowed xs =>
    exact hresult.2.2.trans roundtrip
  | Owned xs =>
    exact hresult.2.1.trans roundtrip

end RoundTripProof
