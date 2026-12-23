import OidCore

open Aeneas Aeneas.Std Result ControlFlow const_oid

namespace OidProof

private theorem total_success {m : Result α} {post : α → Prop}
    (h : WP.spec m post) : ∃ x, m = .ok x ∧ post x := by
  cases m using Result.cases <;> simp_all

/-- The stored byte count widens to a machine index without loss. -/
theorem buffer_len_spec {size : Usize} (b : buffer.Buffer size) :
    ∃ n, b.len = .ok n ∧ n.val = b.length.val := by
  unfold buffer.Buffer.len
  refine ⟨UScalar.cast .Usize b.length, rfl, ?_⟩
  scalar_tac

private theorem eq_loop_spec {size : Usize} (length : U8)
    (left right : Array U8 size) (fits : length.val ≤ size.val) :
    buffer.Buffer.eq_loop length left right 0#usize ⦃ r =>
      r = true ↔ left.val.take length.val = right.val.take length.val ⦄ := by
  unfold buffer.Buffer.eq_loop
  apply loop.spec_decr_nat
    (measure := fun i => length.val - i.val)
    (inv := fun i => ∀ j : Nat, j < i.val → left.val[j]? = right.val[j]?)
  · intro i hprefix
    unfold buffer.Buffer.eq_loop.body
    obtain ⟨limit, hlimit, hlimitVal⟩ :=
      buffer_len_spec (⟨length, left⟩ : buffer.Buffer size)
    simp only [hlimit, bind_ok]
    by_cases hin : i < limit
    · have hlt : i.val < length.val := by scalar_tac
      have hl : i.val < left.val.length := by rw [Array.length_eq]; omega
      have hr : i.val < right.val.length := by rw [Array.length_eq]; omega
      have hl' : i.val < left.length := hl
      have hr' : i.val < right.length := hr
      obtain ⟨x, hx, rfl⟩ := total_success (Array.index_usize_spec left i hl')
      obtain ⟨y, hy, rfl⟩ := total_success (Array.index_usize_spec right i hr')
      simp only [hin, ite_true, hx, hy, bind_ok]
      by_cases heq : left.val[i.val] = right.val[i.val]
      · have hmax : i.val + (1#usize).val ≤ Usize.max := by scalar_tac
        obtain ⟨next, hnext, hnextVal⟩ := total_success (Usize.add_spec hmax)
        simp [heq, hnext, WP.spec_ok]
        change next.val = i.val + 1 at hnextVal
        constructor
        · intro j hj
          by_cases hj' : j < i.val
          · exact hprefix j hj'
          · have : j = i.val := by omega
            subst j
            simp [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr, heq]
        · omega
      · rw [show (left.val[i.val] != right.val[i.val]) = true by simpa using heq]
        simp only [ite_true, WP.spec_ok, Bool.false_eq_true, false_iff]
        intro hlist
        have hh := congrArg (fun xs : List U8 => xs[i.val]?) hlist
        simp [hlt, List.getElem?_eq_getElem hl,
          List.getElem?_eq_getElem hr, heq] at hh
    · have hge : length.val ≤ i.val := by scalar_tac
      simp only [hin, ite_false, WP.spec_ok, true_iff]
      apply List.ext_getElem?
      intro j
      by_cases hj : j < length.val
      · simp [hj, hprefix j (by omega)]
      · simp [hj]
  · intro j hj
    change j < 0 at hj
    omega

/-- The inherent comparison checks equality of the occupied byte sequences. -/
theorem buffer_eq_spec {size : Usize} (left right : buffer.Buffer size)
    (leftFits : left.length.val ≤ size.val) (rightFits : right.length.val ≤ size.val) :
    ∃ b, buffer.Buffer.eq left right = .ok b ∧
      (b = true ↔ left.bytes.val.take left.length.val = right.bytes.val.take right.length.val) := by
  unfold buffer.Buffer.eq
  by_cases h : left.length = right.length
  · simpa [h] using total_success (eq_loop_spec left.length left.bytes right.bytes leftFits)
  · refine ⟨false, ?_, ?_⟩
    · simp [h]
    · simp only [Bool.false_eq_true, false_iff]
      intro hlist
      apply h
      apply UScalar.eq_of_val_eq
      have hh := congrArg List.length hlist
      simpa [List.length_take, Array.length_eq, Nat.min_eq_left leftFits,
        Nat.min_eq_left rightFits] using hh

/-- Borrow exactly the occupied region of the buffer. -/
theorem buffer_as_bytes_spec {size : Usize} (b : buffer.Buffer size)
    (fits : b.length.val ≤ size.val) :
    ∃ s, b.as_bytes = .ok s ∧ s.val = b.bytes.val.take b.length.val := by
  let slice := Array.to_slice b.bytes
  let idx : Usize := UScalar.cast .Usize b.length
  have hidx : idx.val = b.length.val := by
    dsimp only [idx]
    scalar_tac
  have hbound : idx.val ≤ slice.length := by
    simpa [slice, hidx] using fits
  obtain ⟨pair, hp, hpost⟩ := total_success (core.slice.Slice.split_at.spec slice idx hbound)
  rcases pair with ⟨head, tail⟩
  simp only [WP.uncurry'_pair] at hpost
  refine ⟨head, ?_, ?_⟩
  · simp [buffer.Buffer.as_bytes, lift, bind_ok, slice, idx, hp]
  · rw [← hidx]
    simpa [slice] using hpost.2.2.1

/-- Borrow exactly the stored BER/DER value octets. -/
theorem oid_as_bytes_spec {size : Usize} (oid : ObjectIdentifier size)
    (fits : oid.ber.length.val ≤ size.val) :
    ∃ s, oid.as_bytes = .ok s ∧ s.val = oid.ber.bytes.val.take oid.ber.length.val :=
  buffer_as_bytes_spec oid.ber fits

private theorem starts_loop_spec {a b : Usize}
    (left : ObjectIdentifier a) (right : ObjectIdentifier b) (l r : Slice U8) (len : Usize)
    (hl : left.as_bytes = .ok l) (hr : right.as_bytes = .ok r)
    (hrlen : len.val = r.val.length) (fits : r.val.length ≤ l.val.length) :
    ObjectIdentifier.starts_with_loop left right len 0#usize true ⦃ out =>
      out = true ↔ l.val.take r.val.length = r.val ⦄ := by
  unfold ObjectIdentifier.starts_with_loop
  apply loop.spec_decr_nat
    (measure := fun x : Usize × Bool => 2 * (len.val - x.1.val) + if x.2 then 1 else 0)
    (inv := fun x : Usize × Bool =>
      if x.2 then ∀ j : Nat, j < x.1.val → l.val[j]? = r.val[j]?
      else l.val.take r.val.length ≠ r.val)
  · rintro ⟨i, flag⟩ hinv
    cases flag with
    | false =>
      simpa [ObjectIdentifier.starts_with_loop.body, WP.spec_ok] using hinv
    | true =>
      simp only [ite_true] at hinv
      unfold ObjectIdentifier.starts_with_loop.body
      by_cases hi : i < len
      · have hival : i.val < len.val := by scalar_tac
        have il : i.val < l.val.length := by omega
        have ir : i.val < r.val.length := by omega
        obtain ⟨lv, hli, rfl⟩ := total_success (Slice.index_usize_spec l i il)
        obtain ⟨rv, hri, rfl⟩ := total_success (Slice.index_usize_spec r i ir)
        simp only [hi, ite_true, hl, hr, bind_ok, hli, hri]
        by_cases same : l.val[i.val] = r.val[i.val]
        · have hmax : i.val + 1 ≤ Usize.max := by scalar_tac
          have hadd := Usize.checked_add_bv_spec i 1#usize
          cases hnext : Usize.checked_add i 1#usize with
          | none =>
            simp only [hnext] at hadd
            change Usize.max < i.val + 1 at hadd
            omega
          | some next =>
            simp only [hnext] at hadd
            have hnextVal : next.val = i.val + 1 := hadd.2.1
            simp [same, lift, WP.spec_ok]
            constructor
            · intro j hj
              by_cases hp : j < i.val
              · exact hinv j hp
              · have : j = i.val := by omega
                subst j
                simp [List.getElem?_eq_getElem il, List.getElem?_eq_getElem ir, same]
            · omega
        · simp [same, WP.spec_ok]
          intro hlist
          have hread := congrArg (fun xs : List U8 => xs[i.val]?) hlist
          simp [ir, List.getElem?_eq_getElem il, same] at hread
      · have hi' : len.val ≤ i.val := by scalar_tac
        simp only [hi, ite_false, WP.spec_ok, true_iff]
        apply List.ext_getElem?
        intro j
        by_cases hj : j < r.val.length
        · simp [hj, hinv j (by omega)]
        · simp [hj]
  · simp

/-- An OID starts with another exactly when its occupied bytes have that prefix. -/
theorem oid_starts_with_spec {a b : Usize}
    (left : ObjectIdentifier a) (right : ObjectIdentifier b)
    (leftFits : left.ber.length.val ≤ a.val) (rightFits : right.ber.length.val ≤ b.val) :
    ∃ out, left.starts_with right = .ok out ∧
      (out = true ↔ ∃ suffix,
        left.ber.bytes.val.take left.ber.length.val =
          right.ber.bytes.val.take right.ber.length.val ++ suffix) := by
  obtain ⟨l, hl, hlval⟩ := oid_as_bytes_spec left leftFits
  obtain ⟨r, hr, hrval⟩ := oid_as_bytes_spec right rightFits
  rw [← hlval, ← hrval]
  unfold ObjectIdentifier.starts_with
  simp only [hl, hr, bind_ok]
  have hllen : (Slice.len l).val = l.val.length := by simp [Slice.len]
  have hrlen : (Slice.len r).val = r.val.length := by simp [Slice.len]
  by_cases hlt : Slice.len l < Slice.len r
  · have hshort : l.val.length < r.val.length := by scalar_tac
    refine ⟨false, by simp [hlt], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨suffix, heq⟩
    have hlen := congrArg List.length heq
    simp only [List.length_append] at hlen
    omega
  · have hfit : r.val.length ≤ l.val.length := by scalar_tac
    obtain ⟨out, hout, hiff⟩ := total_success
      (starts_loop_spec left right l r (Slice.len r) hl hr hrlen hfit)
    refine ⟨out, by simp [hlt, hout], hiff.trans ?_⟩
    constructor
    · intro ht
      exact ⟨l.val.drop r.val.length, by rw [← ht, List.length_take,
        Nat.min_eq_left hfit, List.take_append_drop]⟩
    · rintro ⟨suffix, heq⟩
      simp [heq]

end OidProof
