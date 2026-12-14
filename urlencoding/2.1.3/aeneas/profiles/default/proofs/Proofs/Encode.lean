import EncCore
import Specs.Codec

open Aeneas Aeneas.Std
open urlencoding

namespace EncodeProof

private theorem specResult {α : Type} {r : Result α} {p : α → Prop}
    (h : r ⦃ x => p x ⦄) : ∃ x, r = .ok x ∧ p x := by
  cases r using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [WP.spec_ok] using h⟩
  | vis e k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem is_safe_spec (b : U8) : enc.is_safe b = .ok (Codec.safe b.val) := by
  simp only [enc.is_safe, Codec.safe]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  scalar_tac

theorem to_hex_digit_spec (b : U8) (hb : b.val < 16) :
    ∃ d, enc.to_hex_digit b = .ok d ∧ d.val = Codec.hex b.val := by
  have h0 : 0#u8 ≤ b := by scalar_tac
  have h255 : b ≤ 255#u8 := by scalar_tac
  by_cases h9 : b ≤ 9#u8
  · have h9v : b.val ≤ 9 := by scalar_tac
    obtain ⟨d, hd, hval⟩ :=
      specResult (U8.add_spec (x := 48#u8) (y := b) (by scalar_tac))
    exact ⟨d, by simpa [enc.to_hex_digit, h0, h9, h255, massert, bind_ok] using hd,
      by simpa [Codec.hex, h9v] using hval⟩
  · have h10 : 10#u8 ≤ b := by scalar_tac
    have h9v : ¬ b.val ≤ 9 := by scalar_tac
    obtain ⟨x, hx, hxv⟩ := specResult (U8.sub_spec (x := 65#u8) (y := 10#u8) (by decide))
    have hx' : x.val = 55 := by simpa using hxv
    obtain ⟨d, hd, hdv⟩ := specResult (U8.add_spec (x := x) (y := b) (by scalar_tac))
    exact ⟨d, by simp [enc.to_hex_digit, h0, h9, h10, h255, massert, hx, hd, bind_ok],
      by simpa [Codec.hex, h9v, hx'] using hdv⟩

private theorem encode_append (xs ys : List Nat) :
    Codec.encode (xs ++ ys) = Codec.encode xs ++ Codec.encode ys := by
  simp [Codec.encode, List.flatMap_append]

private theorem take_bound (xs : List Nat) (n : Nat) :
    (Codec.encode (xs.take n)).length ≤ (Codec.encode xs).length := by
  have h := congrArg (fun l : List Nat => (Codec.encode l).length) (List.take_append_drop n xs)
  rw [encode_append, List.length_append] at h
  omega

def observe (xs : List U8) : List Nat := xs.map (fun b => b.val)

/-- The adapted loop computes every encoded byte and the exact borrow decision
for any input whose encoded bytes fit in the modeled output vector. -/
theorem encode_bytes_spec (data : Slice U8)
    (hmax : (Codec.encode (observe data.val)).length ≤ Usize.max) :
    ∃ out, enc.encode_bytes data = .ok out ∧
      observe out.1.val = Codec.encode (observe data.val) ∧
      out.2 = Codec.encodeBorrow (observe data.val) := by
  let input := observe data.val
  have hlen : input.length = data.val.length := by simp [input, observe]
  apply specResult
  unfold enc.encode_bytes enc.encode_bytes_loop
  apply loop.spec_decr_nat (measure := fun state => data.val.length - state.2.2.val)
    (inv := fun (escaped, unchanged, index) =>
      index.val ≤ data.val.length ∧
      observe escaped.val = Codec.encode (input.take index.val) ∧
      unchanged = Codec.encodeBorrow (input.take index.val))
  · rintro ⟨escaped, unchanged, index⟩ ⟨indexBound, hcontent, hborrow⟩
    unfold enc.encode_bytes_loop.body
    by_cases hin : index.val < data.val.length
    · have test : index < data.len := by scalar_tac
      obtain ⟨byte, hread, hbyte⟩ := specResult (Slice.index_usize_spec data index hin)
      have hprefix : input.take (index.val + 1) = input.take index.val ++ [byte.val] := by
        change (data.val.map fun b => b.val).take (index.val + 1) = _
        rw [← List.map_take, List.take_succ_eq_append_getElem hin, ← hbyte]
        simp [input, observe]
      have hindexMax : index.val + 1 ≤ Usize.max := by have := data.length_ineq; omega
      obtain ⟨next, hnext, hnextVal⟩ := specResult (Usize.add_spec (x := index) (y := 1#usize) (by simpa using hindexMax))
      have hnextVal : next.val = index.val + 1 := by simpa using hnextVal
      have hnextBound : (Codec.encode (input.take (index.val + 1))).length ≤ Usize.max :=
        (take_bound input (index.val + 1)).trans hmax
      have hlenEscaped : (Codec.encode (input.take index.val)).length = escaped.val.length := by
        rw [← hcontent]; simp [observe]
      rw [hprefix, encode_append, List.length_append, hlenEscaped] at hnextBound
      have stepBound : next.val ≤ data.val.length := by omega
      have decreasing : data.val.length - next.val < data.val.length - index.val := by omega
      simp only [ite_eq_left test, hread, bind_ok, is_safe_spec]
      cases hs : Codec.safe byte.val with
      | true =>
        have room : escaped.val.length < Usize.max := by
          simpa [Codec.encode, Codec.encodeByte, hs] using hnextBound
        obtain ⟨v, hv, hvVal⟩ := specResult (alloc.vec.Vec.push_spec escaped byte room)
        simp only [ite_true, hv, bind_ok, hnext]
        change Result.ok (ControlFlow.cont (v, unchanged, next)) ⦃ _ ⦄
        rw [WP.spec_ok]
        refine ⟨⟨stepBound, ?_, ?_⟩, decreasing⟩
        · simpa [hnextVal, hprefix, Codec.encodeByte, hs, observe, hvVal, Codec.encode]
            using congrArg (· ++ [byte.val]) hcontent
        · simp [hnextVal, hprefix, hborrow, Codec.encodeBorrow, hs]
      | false =>
        have room : escaped.val.length + 3 ≤ Usize.max := by
          simpa [Codec.encode, Codec.encodeByte, hs] using hnextBound
        obtain ⟨p, hp, hpv⟩ := specResult (alloc.vec.Vec.push_spec escaped 37#u8 (by omega))
        obtain ⟨hi, hdiv, hdivVal⟩ := specResult (U8.div_spec byte (y := 16#u8) (by decide))
        obtain ⟨lo, hrem, hremVal⟩ := specResult (U8.rem_spec byte (y := 16#u8) (by decide))
        have hdivVal : hi.val = byte.val / 16 := by simpa using hdivVal
        have hremVal : lo.val = byte.val % 16 := by simpa using hremVal
        have byteBound : byte.val < 256 := by scalar_tac
        obtain ⟨a, ha, hav⟩ := to_hex_digit_spec hi (by omega)
        obtain ⟨b, hb, hbv⟩ := to_hex_digit_spec lo (by omega)
        have lp : p.val.length = escaped.val.length + 1 := by simp [hpv]
        obtain ⟨q, hq, hqv⟩ := specResult (alloc.vec.Vec.push_spec p a (by omega))
        have lq : q.val.length = escaped.val.length + 2 := by simp [hqv, lp, Nat.add_assoc]
        obtain ⟨v, hv, hvv⟩ := specResult (alloc.vec.Vec.push_spec q b (by omega))
        simp only [Bool.false_eq_true, ↓reduceIte, hp, hdiv, ha, hq, hrem, hb, hv,
                   bind_ok, hnext]
        change Result.ok (ControlFlow.cont (v, false, next)) ⦃ _ ⦄
        rw [WP.spec_ok]
        refine ⟨⟨stepBound, ?_, ?_⟩, decreasing⟩
        · simpa [hnextVal, hprefix, observe, hvv, hqv, hpv, hav, hbv, hdivVal, hremVal,
                Codec.encode, Codec.encodeByte, hs, List.append_assoc]
            using congrArg (· ++ [37, Codec.hex (byte.val / 16), Codec.hex (byte.val % 16)]) hcontent
        · simp [hnextVal, hprefix, Codec.encodeBorrow, hs]
    · have test : ¬ index < data.len := by scalar_tac
      simp only [ite_eq_right test, WP.spec_ok]
      have atEnd : input.take index.val = input := List.take_of_length_le (by omega)
      exact ⟨by simpa [atEnd] using hcontent, by simpa [atEnd] using hborrow⟩
  · simp [alloc.vec.Vec.new, Codec.encode, Codec.encodeBorrow, observe]

theorem encoded_new_spec {α : Type} (input : α) :
    enc.Encoded.new input = .ok input := rfl

theorem encoded_str_spec (input : Str) :
    enc.EncodedSharedAStr.str input = .ok input := rfl

private theorem borrow_identity (xs : List Nat) (h : Codec.encodeBorrow xs = true) :
    Codec.encode xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (Codec.safe x && Codec.encodeBorrow xs) = true at h
    obtain ⟨hsafe, hrest⟩ := Bool.and_eq_true_iff.mp h
    change Codec.encodeByte x ++ Codec.encode xs = x :: xs
    simp [Codec.encodeByte, hsafe, ih hrest]

/-- The Rust byte loop always produces ASCII. When it selects borrowing, the
original bytes equal the encoded output and are therefore ASCII as well. -/
theorem encode_bytes_ascii (data : Slice U8) (out : alloc.vec.Vec U8 × Bool)
    (hmax : (Codec.encode (observe data.val)).length ≤ Usize.max)
    (hresult : enc.encode_bytes data = .ok out) :
    (∀ b ∈ out.1.val, b.val < 128) ∧
      (out.2 = true → out.1.val = data.val ∧ ∀ b ∈ data.val, b.val < 128) := by
  obtain ⟨expected, heq, hbytes, hborrow⟩ := encode_bytes_spec data hmax
  have same : expected = out := Result.ok_injective (heq.symm.trans hresult)
  subst expected
  have hascii : ∀ b ∈ observe out.1.val, b < 128 := by
    rw [hbytes]
    apply Codec.encode_ascii
    intro b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    scalar_tac
  have asciiOut : ∀ b ∈ out.1.val, b.val < 128 :=
    fun b hb => hascii _ (List.mem_map_of_mem hb)
  refine ⟨asciiOut, fun borrowed => ?_⟩
  have hinput := borrow_identity _ (hborrow.symm.trans borrowed)
  have hsame : out.1.val = data.val := by
    have injective : Function.Injective (fun b : U8 => b.val) := by
      intro a b eq
      scalar_tac
    exact List.map_injective_iff.mpr injective (hbytes.trans hinput)
  exact ⟨hsame, hsame ▸ asciiOut⟩

end EncodeProof
