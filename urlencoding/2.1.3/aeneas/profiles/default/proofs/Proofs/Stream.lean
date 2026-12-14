import StreamCore
import Specs.Codec

open Aeneas Aeneas.Std
open urlencoding

namespace StreamProof

private theorem specResult {α : Type} {r : Result α} {p : α → Prop}
    (h : r ⦃ x => p x ⦄) : ∃ x, r = .ok x ∧ p x := by
  cases r using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [WP.spec_ok] using h⟩
  | vis e k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem stream_byte_safe_spec (b : U8) :
    stream.stream_byte_safe b = .ok (Codec.safe b.val) := by
  simp only [stream.stream_byte_safe, Codec.safe]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  scalar_tac

/-- A safe run ends at the first unsafe byte or at the end of the slice. -/
theorem safe_run_spec (data : Slice U8) :
    ∃ stop, stream.safe_run data = .ok stop ∧
      stop.val ≤ data.val.length ∧
      (∀ i, ∀ _hi : i < stop.val, ∀ h : i < data.val.length,
        Codec.safe (data.val[i]'h).val = true) ∧
      (∀ h : stop.val < data.val.length,
        Codec.safe (data.val[stop.val]'h).val = false) := by
  apply specResult
  unfold stream.safe_run stream.safe_run_loop
  apply loop.spec_decr_nat (measure := fun index => data.val.length - index.val)
    (inv := fun index =>
      index.val ≤ data.val.length ∧
      ∀ i, ∀ _hi : i < index.val, ∀ h : i < data.val.length,
        Codec.safe (data.val[i]'h).val = true)
  · intro index ⟨hbound, hprefix⟩
    unfold stream.safe_run_loop.body
    by_cases hin : index.val < data.val.length
    · have htest : index < data.len := by scalar_tac
      obtain ⟨byte, hread, hbyte⟩ := specResult (Slice.index_usize_spec data index hin)
      simp only [ite_eq_left htest, hread, bind_ok, stream_byte_safe_spec]
      cases hs : Codec.safe byte.val
      · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
        refine ⟨hbound, hprefix, ?_⟩
        intro h
        rw [hbyte] at hs
        exact hs
      · have hmax : index.val + 1 ≤ Usize.max := by have := data.length_ineq; omega
        obtain ⟨next, hnext, hnextVal⟩ :=
          specResult (Usize.add_spec (x := index) (y := 1#usize) (by simpa using hmax))
        have hnextVal : next.val = index.val + 1 := by simpa using hnextVal
        simp only [ite_true, hnext, bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i hi h
        by_cases hp : i < index.val
        · exact hprefix i hp h
        · have heq : i = index.val := by omega
          subst i
          rw [hbyte] at hs
          exact hs
    · have htest : ¬ index < data.len := by scalar_tac
      simp only [ite_eq_right htest, WP.spec_ok]
      exact ⟨hbound, hprefix, fun h => False.elim (hin h)⟩
  · simp

theorem escape_digit_spec (b : U8) (hb : b.val < 16) :
    ∃ d, stream.escape_digit b = .ok d ∧ d.val = Codec.hex b.val := by
  by_cases h9 : b ≤ 9#u8
  · have h9v : b.val ≤ 9 := by scalar_tac
    obtain ⟨d, hd, hval⟩ :=
      specResult (U8.add_spec (x := 48#u8) (y := b) (by scalar_tac))
    exact ⟨d, by simpa [stream.escape_digit, h9] using hd,
      by simpa [Codec.hex, h9v] using hval⟩
  · have h9v : ¬ b.val ≤ 9 := by scalar_tac
    obtain ⟨x, hx, hxv⟩ := specResult (U8.sub_spec (x := 65#u8) (y := 10#u8) (by decide))
    have hx' : x.val = 55 := by simpa using hxv
    obtain ⟨d, hd, hdv⟩ := specResult (U8.add_spec (x := x) (y := b) (by scalar_tac))
    exact ⟨d, by simp [stream.escape_digit, h9, hx, hd, bind_ok],
      by simpa [Codec.hex, h9v, hx'] using hdv⟩

/-- The actual triplet computed by the streaming encoder uses uppercase hex. -/
theorem escape_spec (byte : U8) :
    ∃ triplet, stream.escape byte = .ok triplet ∧
      triplet.val.map UScalar.val = [37, Codec.hex (byte.val / 16), Codec.hex (byte.val % 16)] := by
  obtain ⟨hi, hdiv, hdivVal⟩ := specResult (U8.div_spec byte (y := 16#u8) (by decide))
  obtain ⟨lo, hrem, hremVal⟩ := specResult (U8.rem_spec byte (y := 16#u8) (by decide))
  have hdivVal : hi.val = byte.val / 16 := by simpa using hdivVal
  have hremVal : lo.val = byte.val % 16 := by simpa using hremVal
  have byteBound : byte.val < 256 := by scalar_tac
  obtain ⟨a, ha, hav⟩ := escape_digit_spec hi (by omega)
  obtain ⟨b, hb, hbv⟩ := escape_digit_spec lo (by omega)
  exact ⟨Array.make 3#usize [37#u8, a, b], by simp [stream.escape, hdiv, ha, hrem, hb, bind_ok],
    by simp [Array.make, hav, hbv, hdivVal, hremVal]⟩

/-- The release shift and mask select the same nibbles as division and remainder. -/
theorem release_nibbles (byte : UInt8) :
    (byte >>> 4).toNat = byte.toNat / 16 ∧
      (byte &&& 15).toNat = byte.toNat % 16 := by
  constructor
  · rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  · rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod byte.toNat 4

/-- One streaming iteration emits the maximal literal prefix and, if present,
the escape of its first unsafe byte. The remaining input is strictly shorter
in the branch that continues. -/
theorem stream_step_spec (data : Slice U8) :
    let bytes := data.val.map UScalar.val
    ∃ stop, stream.safe_run data = .ok stop ∧ stop.val ≤ data.val.length ∧
      (stop.val = data.val.length → Codec.encode bytes = bytes) ∧
      ∀ h : stop.val < data.val.length,
      ∃ triplet, stream.escape (data.val[stop.val]'h) = .ok triplet ∧
        Codec.encode bytes = bytes.take stop.val ++ triplet.val.map UScalar.val ++
          Codec.encode (bytes.drop (stop.val + 1)) ∧
        (bytes.drop (stop.val + 1)).length < bytes.length := by
  dsimp
  obtain ⟨stop, hscan, hbound, hsafe, hstop⟩ := safe_run_spec data
  let bytes := data.val.map UScalar.val
  have len : bytes.length = data.val.length := by simp [bytes]
  have borrow : Codec.encodeBorrow (bytes.take stop.val) = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi' : i < stop.val := by simp [List.length_take] at hi; omega
    rw [List.getElem_take, List.getElem_map]
    exact hsafe i hi' (by omega)
  have encodePrefix := Codec.encode_of_borrow _ borrow
  refine ⟨stop, hscan, hbound, ?_, ?_⟩
  · intro he
    have prefixAll : bytes.take stop.val = bytes := List.take_of_length_le (by omega)
    simpa only [prefixAll] using encodePrefix
  · intro h
    obtain ⟨triplet, hescape, htriplet⟩ := escape_spec (data.val[stop.val]'h)
    refine ⟨triplet, hescape, ?_, by simp [List.length_drop]; omega⟩
    have inBytes : stop.val < bytes.length := by omega
    have dropEq := List.drop_eq_getElem_cons inBytes
    have splitEq := List.take_append_drop stop.val bytes
    change Codec.encode bytes = bytes.take stop.val ++ _ ++ Codec.encode (bytes.drop (stop.val + 1))
    have encodeSplit : Codec.encode bytes =
        Codec.encode (bytes.take stop.val) ++ Codec.encode (bytes.drop stop.val) := by
      simpa only [Codec.encode, List.flatMap_append] using congrArg Codec.encode splitEq.symm
    rw [encodeSplit, encodePrefix, dropEq]
    change _ ++ (Codec.encodeByte _ ++ Codec.encode (bytes.drop (stop.val + 1))) = _
    rw [List.getElem_map, Codec.encodeByte, ite_eq_right (by simp [hstop h]), htriplet]
    simp only [List.append_assoc]

end StreamProof
