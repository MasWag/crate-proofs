import DecCore
import Specs.Codec

open Aeneas Aeneas.Std

namespace UrlencodingVerification

private theorem specResult {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ x => p x ⦄) : ∃ x, m = Result.ok x ∧ p x := by
  cases m using Result.cases with
  | ret x => rw [WP.spec_ok] at h; exact ⟨x, rfl, h⟩
  | vis effect continuation => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

private theorem hex_digit (d : Std.U8) :
    ∃ o, urlencoding.dec.from_hex_digit d = .ok o ∧
      o.map UScalar.val = Codec.unhex d.val ∧
      ∀ v ∈ o, v.val ≤ 15 := by
  have e48 : (d < 48#u8) ↔ d.val < 48 := by scalar_tac
  have e57 : (d ≤ 57#u8) ↔ d.val ≤ 57 := by scalar_tac
  have e65 : (d < 65#u8) ↔ d.val < 65 := by scalar_tac
  have e70 : (d ≤ 70#u8) ↔ d.val ≤ 70 := by scalar_tac
  have e97 : (d < 97#u8) ↔ d.val < 97 := by scalar_tac
  have e102 : (d ≤ 102#u8) ↔ d.val ≤ 102 := by scalar_tac
  have unhexNone (h₁ : ¬(48 ≤ d.val ∧ d.val ≤ 57))
      (h₂ : ¬(65 ≤ d.val ∧ d.val ≤ 70)) (h₃ : ¬(97 ≤ d.val ∧ d.val ≤ 102)) :
      (none : Option Nat) = Codec.unhex d.val := by
    simp [Codec.unhex, h₁, h₂, h₃]
  unfold urlencoding.dec.from_hex_digit
  simp only [e48, e57, e65, e70, e97, e102]
  split
  · exact ⟨none, rfl, unhexNone (by omega) (by omega) (by omega), by simp⟩
  · split
    · obtain ⟨v, hv, hvv⟩ := specResult (U8.sub_spec (x := d) (y := 48#u8) (by simp; omega))
      refine ⟨some v, by simp [hv], ?_, by simp at hvv ⊢; omega⟩
      simp only [Option.map_some, Codec.unhex, ite_eq_left (show 48 ≤ d.val ∧ d.val ≤ 57 by omega)]
      simp_all
    · split
      · exact ⟨none, rfl, unhexNone (by omega) (by omega) (by omega), by simp⟩
      · split
        · obtain ⟨v, hv, hvv⟩ := specResult (U8.sub_spec (x := d) (y := 55#u8) (by simp; omega))
          refine ⟨some v, ?_, ?_, by simp at hvv ⊢; omega⟩
          · change (do let y ← Result.ok 55#u8; let x ← d - y; Result.ok (some x)) = _
            simp [hv]
          · simp [Codec.unhex, show ¬(48 ≤ d.val ∧ d.val ≤ 57) by omega,
              show 65 ≤ d.val ∧ d.val ≤ 70 by omega, hvv]
        · split
          · exact ⟨none, rfl, unhexNone (by omega) (by omega) (by omega), by simp⟩
          · split
            · obtain ⟨v, hv, hvv⟩ := specResult (U8.sub_spec (x := d) (y := 87#u8) (by simp; omega))
              refine ⟨some v, ?_, ?_, by simp at hvv ⊢; omega⟩
              · change (do let y ← Result.ok 87#u8; let x ← d - y; Result.ok (some x)) = _
                simp [hv]
              · simp [Codec.unhex, show ¬(48 ≤ d.val ∧ d.val ≤ 57) by omega,
                  show ¬(65 ≤ d.val ∧ d.val ≤ 70) by omega,
                  show 97 ≤ d.val ∧ d.val ≤ 102 by omega, hvv]
            · exact ⟨none, rfl, unhexNone (by omega) (by omega) (by omega), by simp⟩

private abbrev bytes (data : Slice Std.U8) := data.val.map UScalar.val

private theorem remaining_cons (data : Slice Std.U8) (i : Std.Usize)
    (h : i.val < data.val.length) (b : Std.U8) (hb : b = data.val[i.val]) :
    (bytes data).drop i.val = b.val :: (bytes data).drop (i.val + 1) := by
  rw [← List.map_drop, List.drop_eq_getElem_cons h, ← hb]
  simp

private theorem decode_short (x : Nat) (xs : List Nat) (h : xs.length < 2) :
    Codec.decode (x :: xs) = x :: Codec.decode xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    cases ys with
    | nil => rfl
    | cons z zs => simp at h

private theorem decode_step_spec (data : Slice Std.U8) (i : Std.Usize)
    (h : i.val < data.val.length) :
    ∃ b next, urlencoding.dec.decode_step data i = .ok (b, next) ∧
      i.val < next.val ∧ next.val ≤ data.val.length ∧
      Codec.decode ((bytes data).drop i.val) =
        b.val :: Codec.decode ((bytes data).drop next.val) := by
  have limit := data.length_ineq
  obtain ⟨b, hb, hbv⟩ := specResult (Slice.index_usize_spec data i h)
  obtain ⟨j, hj, hjv⟩ := specResult (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
  simp only [UScalar.ofNatCore_val_eq] at hjv
  have hj' : j.val = i.val + 1 := by simpa using hjv
  have eq0 := remaining_cons data i h b hbv
  have finish : Codec.decode ((bytes data).drop i.val) = b.val :: Codec.decode ((bytes data).drop j.val) →
      ∀ r, r = Result.ok (b, j) →
        ∃ b next, r = Result.ok (b, next) ∧ i.val < next.val ∧ next.val ≤ data.val.length ∧
          Codec.decode ((bytes data).drop i.val) = b.val :: Codec.decode ((bytes data).drop next.val) := by
    intro hd r hr
    exact ⟨b, j, hr, by omega, by omega, hd⟩
  unfold urlencoding.dec.decode_step
  simp only [hb, Std.bind_ok]
  by_cases pct : b = 37#u8
  · have pctv : b.val = 37 := by simp [pct]
    have hsle : i.val ≤ (Slice.len data).val := by simpa using Nat.le_of_lt h
    obtain ⟨n, hn, hnv⟩ := specResult (Usize.sub_spec (x := Slice.len data) (y := i) hsle)
    have hn' : n.val = data.val.length - i.val := by simpa using hnv.1
    simp only [ite_eq_left pct, hn, Std.bind_ok]
    by_cases enough : 3 ≤ n.val
    · have test : 3#usize ≤ n := by scalar_tac
      have hjlt : j.val < data.val.length := by omega
      obtain ⟨a, ha, hav⟩ := specResult (Slice.index_usize_spec data j hjlt)
      have eq1 := remaining_cons data j hjlt a hav
      have hj2 : j.val + 1 = i.val + 2 := by omega
      obtain ⟨k, hk, hkv⟩ := specResult (Usize.add_spec (x := i) (y := 2#usize) (by simp; omega))
      have hk' : k.val = i.val + 2 := by simpa using hkv
      have hklt : k.val < data.val.length := by omega
      obtain ⟨c, hc, hcv⟩ := specResult (Slice.index_usize_spec data k hklt)
      have eq2 := remaining_cons data k hklt c hcv
      obtain ⟨high, hh, hhv, hhbound⟩ := hex_digit a
      obtain ⟨low, hl, hlv, hlbound⟩ := hex_digit c
      simp only [ite_eq_left test, hj, Std.bind_ok, ha, hh]
      have form : (bytes data).drop i.val = 37 :: a.val :: c.val :: (bytes data).drop (k.val + 1) := by
        rw [eq0, pctv, ← hj', eq1, hj2, ← hk', eq2]
      have tailForm : (bytes data).drop j.val = a.val :: c.val :: (bytes data).drop (k.val + 1) := by
        rw [eq1, hj2, ← hk', eq2]
      have decoded := Codec.decode_pct a.val c.val ((bytes data).drop (k.val + 1))
      rw [← hhv, ← hlv] at decoded
      cases high with
      | none =>
        apply finish _ _ rfl
        rw [form, tailForm, pctv]
        exact decoded
      | some high =>
        simp only [hk, Std.bind_ok, hc, hl]
        cases low with
        | none =>
          apply finish _ _ rfl
          rw [form, tailForm, pctv]
          exact decoded
        | some low =>
          have hhi := hhbound high (by simp)
          have hlo := hlbound low (by simp)
          obtain ⟨v, hv, hvv⟩ := specResult (U8.mul_spec (x := high) (y := 16#u8) (by
            simp [U8.max, U8.numBits]
            omega))
          simp at hvv
          obtain ⟨w, hw, hwv⟩ := specResult (U8.add_spec (x := v) (y := low) (by
            simp [U8.max, U8.numBits]
            omega))
          obtain ⟨next, hnext, hnextv⟩ :=
            specResult (Usize.add_spec (x := i) (y := 3#usize) (by simp; omega))
          have hnext' : next.val = i.val + 3 := by simpa using hnextv
          have endEq : k.val + 1 = next.val := by omega
          refine ⟨w, next, by simp [hv, hw, hnext], by omega, by omega, ?_⟩
          rw [form, decoded, endEq]
          simp [hwv, hvv, Nat.mul_comm]
    · have test : ¬3#usize ≤ n := by scalar_tac
      simp only [ite_eq_right test, hj, Std.bind_ok]
      apply finish _ _ rfl
      rw [eq0, ← hj']
      apply decode_short
      simp only [List.length_drop, List.length_map]
      omega
  · have pctv : b.val ≠ 37 := by
      intro e
      apply pct
      apply UScalar.eq_of_val_eq
      simpa using e
    simp only [ite_eq_right pct, hj, Std.bind_ok]
    apply finish _ _ rfl
    rw [eq0, ← hj']
    exact Codec.decode_cons _ _ pctv

private theorem decodeOwnedWP (data : Slice Std.U8) :
    urlencoding.dec.decode_owned data ⦃ out =>
      out.val.map UScalar.val = Codec.decode (bytes data) ∧
      out.val.length ≤ data.val.length ⦄ := by
  have limit := data.length_ineq
  unfold urlencoding.dec.decode_owned urlencoding.dec.decode_owned_loop
  apply loop.spec_decr_nat (measure := fun st => data.val.length - st.2.val)
    (inv := fun (out, i) =>
      i.val ≤ data.val.length ∧ out.val.length ≤ i.val ∧
      out.val.map UScalar.val ++ Codec.decode ((bytes data).drop i.val) =
        Codec.decode (bytes data))
  · rintro ⟨out, i⟩ ⟨bound, room, assembled⟩
    unfold urlencoding.dec.decode_owned_loop.body
    by_cases inside : i.val < data.val.length
    · have test : i < Slice.len data := by scalar_tac
      obtain ⟨byte, next, hs, advanced, nextBound, decoded⟩ := decode_step_spec data i inside
      simp only [ite_eq_left test, hs, Std.bind_ok]
      change WP.spec
        (out.push byte >>= fun out1 => Result.ok (ControlFlow.cont (out1, next))) _
      apply WP.spec_bind (alloc.vec.Vec.push_spec out byte (by omega))
      intro out' contents
      rw [WP.spec_ok]
      dsimp only
      refine ⟨⟨nextBound, ?_, ?_⟩, by omega⟩
      · simp [contents]; omega
      · rw [contents, List.map_append, List.append_assoc]
        simpa [← decoded] using assembled
    · have test : ¬i < Slice.len data := by scalar_tac
      have dropped : (bytes data).drop i.val = [] :=
        List.drop_eq_nil_iff.mpr (by simp only [List.length_map]; omega)
      simp only [ite_eq_right test, WP.spec_ok]
      exact ⟨by simpa [dropped, Codec.decode] using assembled, by omega⟩
  · simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]

private theorem needsDecodingWP (data : Slice Std.U8) :
    urlencoding.dec.needs_decoding data ⦃ b => b = (bytes data).contains 37 ⦄ := by
  have limit := data.length_ineq
  unfold urlencoding.dec.needs_decoding urlencoding.dec.needs_decoding_loop
  apply loop.spec_decr_nat (measure := fun i => data.val.length - i.val)
    (inv := fun i => i.val ≤ data.val.length ∧
      ((bytes data).drop i.val).contains 37 = (bytes data).contains 37)
  · intro i ⟨bound, remaining⟩
    unfold urlencoding.dec.needs_decoding_loop.body
    by_cases inside : i.val < data.val.length
    · have test : i < Slice.len data := by scalar_tac
      obtain ⟨b, hb, hbv⟩ := specResult (Slice.index_usize_spec data i inside)
      have eq0 := remaining_cons data i inside b hbv
      simp only [ite_eq_left test, hb, Std.bind_ok]
      by_cases pct : b = 37#u8
      · simp only [ite_eq_left pct, WP.spec_ok]
        have v : b.val = 37 := by simp [pct]
        simp only [eq0, v, List.contains_cons, beq_self_eq_true, Bool.true_or] at remaining
        exact remaining
      · have v : b.val ≠ 37 := by
          intro e
          apply pct
          apply UScalar.eq_of_val_eq
          simpa using e
        obtain ⟨j, hj, hjv⟩ := specResult (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
        have hj' : j.val = i.val + 1 := by simpa using hjv
        simp only [ite_eq_right pct, hj, Std.bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [eq0] at remaining
        simpa [hj', List.contains_cons, v, Ne.symm v] using remaining
    · have test : ¬i < Slice.len data := by scalar_tac
      have dropped : (bytes data).drop i.val = [] :=
        List.drop_eq_nil_iff.mpr (by simp only [List.length_map]; omega)
      simp only [ite_eq_right test, WP.spec_ok]
      simpa [dropped] using remaining
  · simp

private theorem decode_no_percent (xs : List Nat) (h : xs.contains 37 = false) :
    Codec.decode xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hn : b ≠ 37 := by
      rintro rfl
      simp at h
    rw [Codec.decode_cons _ _ hn, ih (by simpa [List.contains_cons, hn, Ne.symm hn] using h)]

/-- Total binary decoding, including malformed escapes, and the exact Cow choice.
The owned output has at most the input length. -/
theorem decode_binary_spec (data : Slice Std.U8) :
    ∃ out, urlencoding.dec.decode_binary data = .ok out ∧
      match out with
      | .Borrowed original =>
        original = data ∧ Codec.decodeBorrow (bytes data) = true ∧
          bytes original = Codec.decode (bytes data)
      | .Owned contents =>
        Codec.decodeBorrow (bytes data) = false ∧
          contents.val.map UScalar.val = Codec.decode (bytes data) ∧
          contents.val.length ≤ data.val.length := by
  obtain ⟨b, hb, hspec⟩ := specResult (needsDecodingWP data)
  cases b with
  | false =>
    refine ⟨.Borrowed data, by simp [urlencoding.dec.decode_binary, hb], rfl, ?_, ?_⟩
    · rw [Codec.decodeBorrow, ← hspec]; rfl
    · exact (decode_no_percent _ hspec.symm).symm
  | true =>
    obtain ⟨out, hout, hcontents, hlen⟩ := specResult (decodeOwnedWP data)
    exact ⟨.Owned out, by simp [urlencoding.dec.decode_binary, hb, hout],
      by rw [Codec.decodeBorrow, ← hspec]; rfl, hcontents, hlen⟩

end UrlencodingVerification
