/-
  Shape of padded encoder output, for the padded decode round trip.
-/
import Proofs.DecodeMath

namespace DataEncodingProofs
open DataEncodingSpec

/-- Padded encoding with a nonempty final partial block: the unpadded encoding of the full
blocks, then the final block's symbols, then `decLen b - m` padding characters. -/
theorem pad_split (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat) (p : Nat)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256)
    (hr0 : 0 < x.length - encLen b * (x.length / encLen b)) :
    encode b msb alpha (some p) x =
      encode b msb alpha none (x.take (encLen b * (x.length / encLen b))) ++
        (encodeBlock b msb alpha (x.drop (encLen b * (x.length / encLen b))) ++
          List.replicate (decLen b - ceilDiv (8 * (x.length - encLen b * (x.length / encLen b))) b) p) := by
  have hsz := block_sizes b hb1 hb2
  obtain ⟨_, _, hL, hr, hen⟩ := unpadded_bits b hb1 hb2 x.length
  set n := x.length / encLen b with hn
  set r := x.length - encLen b * n with hrd
  set m := ceilDiv (8 * r) b with hm
  have hA : (x.take (encLen b * n)).length = encLen b * n := by simp; omega
  have hsplitx : encode b msb alpha none x =
      encode b msb alpha none (x.take (encLen b * n)) ++ encodeBlock b msb alpha (x.drop (encLen b * n)) := by
    conv_lhs => rw [← List.take_append_drop (encLen b * n) x]
    rw [encode_append_mul b hb1 hb2 msb alpha none n _ _ hA,
      encode_none_short b hb1 hb2 msb alpha (x.drop (encLen b * n)) (by rw [List.length_drop]; omega)]
  rw [encode_some_eq b hb1 hb2 msb alpha p x hx, hsplitx, List.append_assoc]
  congr 3
  have hpad : encodedLenPad b x.length = decLen b * n + decLen b := by
    unfold encodedLenPad
    have h1 : ceilDiv x.length (encLen b) = n + 1 := by
      unfold ceilDiv
      apply Nat.div_eq_of_lt_le
      · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n]; omega
      · rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm n]; omega
    rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_comm n]
  unfold encodedLenBase at hL ⊢
  rw [hpad, hL]; omega

theorem pad_split_zero (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat) (p : Nat)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256)
    (hr0 : x.length - encLen b * (x.length / encLen b) = 0) :
    encode b msb alpha (some p) x = encode b msb alpha none x := by
  have hsz := block_sizes b hb1 hb2
  obtain ⟨_, _, hL, hr, hen⟩ := unpadded_bits b hb1 hb2 x.length
  rw [encode_some_eq b hb1 hb2 msb alpha p x hx]
  set n := x.length / encLen b with hn
  have hx' : x.length = encLen b * n := by omega
  have hpad : encodedLenPad b x.length = encodedLenBase b x.length := by
    rw [hL, hr0]
    have h0 : ceilDiv (8 * 0) b = 0 := by unfold ceilDiv; exact Nat.div_eq_of_lt (by omega)
    rw [h0]
    unfold encodedLenPad
    rw [hx', ceilDiv_mul _ _ (by omega), Nat.mul_comm]; simp
  rw [hpad, Nat.sub_self]; simp

end DataEncodingProofs
