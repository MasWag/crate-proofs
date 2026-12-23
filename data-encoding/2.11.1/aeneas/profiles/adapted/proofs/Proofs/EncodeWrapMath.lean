/-
  Adapted profile: list facts for wrapped encoding. The specification's `wrap` cuts the
  encoded text into lines of `width` symbols and appends the separator after each line;
  here it is related to the line-by-line structure computed by `encode_wrap_mut_a`.
-/
import EncodeMath
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace DataEncodingProofs
open DataEncodingSpec

/-- `wrap` without its disabling condition. -/
def wrapL (w : Nat) (sep S : List Nat) : List Nat := (chunks w S).flatMap (· ++ sep)

theorem wrap_eq_wrapL {w : Nat} {sep : List Nat} (S : List Nat) (hw : 0 < w) (hs : sep ≠ []) :
    wrap w sep S = wrapL w sep S := by
  unfold wrap wrapL
  rw [if_neg]
  rintro (h | h)
  · omega
  · exact hs h

theorem wrapL_nil (w : Nat) (sep : List Nat) : wrapL w sep [] = [] := rfl

theorem wrapL_append (w : Nat) (hw : 1 ≤ w) (sep S1 S2 : List Nat) (n : Nat)
    (h : S1.length = w * n) :
    wrapL w sep (S1 ++ S2) = wrapL w sep S1 ++ wrapL w sep S2 := by
  unfold wrapL; rw [chunks_append_mul w hw n S1 S2 h, List.flatMap_append]

theorem wrapL_single (w : Nat) (sep S : List Nat) (h1 : S ≠ []) (h2 : S.length ≤ w) :
    wrapL w sep S = S ++ sep := by
  unfold wrapL; rw [chunks_single w S h1 h2]; simp

theorem ew_decLen_pos (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) : 1 ≤ decLen b := by
  interval_cases b <;> decide

theorem encode_length (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (pad : Option Nat) (L : List Nat) (hx : ∀ x ∈ L, x < 256) :
    (encode b msb alpha pad L).length = encodedLenUnwrapped b pad.isSome L.length := by
  cases pad with
  | none => rw [encode_none_length b hb1 hb2 msb alpha L hx]; simp [encodedLenUnwrapped]
  | some p => rw [(encode_some_length b hb1 hb2 msb alpha p L hx).2]; simp [encodedLenUnwrapped]

/-- Encoding `i` full lines of `k` blocks. -/
theorem encode_lines_length (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (k i : Nat) (A : List Nat) (hA : A.length = k * encLen b * i) (hx : ∀ x ∈ A, x < 256) :
    (encode b msb alpha none A).length = decLen b * k * i := by
  rw [encode_none_length b hb1 hb2 msb alpha A hx, hA]
  unfold encodedLenBase
  have hs := (block_sizes b hb1 hb2).1
  rw [show 8 * (k * encLen b * i) = b * (decLen b * k * i) by
    calc 8 * (k * encLen b * i) = (8 * encLen b) * (k * i) := by ring
    _ = (b * decLen b) * (k * i) := by rw [hs]
    _ = b * (decLen b * k * i) := by ring]
  exact ceilDiv_mul _ _ hb1

theorem encode_lines_pad (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (pad : Option Nat) (k i : Nat) (A : List Nat) (hA : A.length = k * encLen b * i)
    (hx : ∀ x ∈ A, x < 256) :
    encode b msb alpha pad A = encode b msb alpha none A := by
  cases pad with
  | none => rfl
  | some p => exact encode_some_full b hb1 hb2 msb alpha p (k * i) A (by rw [hA]; ring) hx

/-- One more full line. -/
theorem wrapL_encode_step (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (k : Nat) (hk : 1 ≤ k) (sep L : List Nat) (hx : ∀ x ∈ L, x < 256) (i : Nat)
    (h : k * encLen b * (i + 1) ≤ L.length) :
    wrapL (decLen b * k) sep (encode b msb alpha none (L.take (k * encLen b * (i + 1)))) =
      wrapL (decLen b * k) sep (encode b msb alpha none (L.take (k * encLen b * i))) ++
        (encode b msb alpha none ((L.drop (k * encLen b * i)).take (k * encLen b)) ++ sep) := by
  have hdl := ew_decLen_pos b hb1 hb2
  have hsplit : k * encLen b * (i + 1) = k * encLen b * i + k * encLen b := by ring
  have hA : (L.take (k * encLen b * i)).length = k * encLen b * i := by simp; omega
  have hB : ((L.drop (k * encLen b * i)).take (k * encLen b)).length = k * encLen b * 1 := by
    simp; omega
  have hxA : ∀ x ∈ L.take (k * encLen b * i), x < 256 :=
    fun x hx' => hx x (List.mem_of_mem_take hx')
  have hxB : ∀ x ∈ (L.drop (k * encLen b * i)).take (k * encLen b), x < 256 :=
    fun x hx' => hx x (List.mem_of_mem_drop (List.mem_of_mem_take hx'))
  have hkd : 1 ≤ decLen b * k := Nat.mul_pos (by omega) (by omega)
  rw [hsplit, List.take_add,
    encode_append_mul b hb1 hb2 msb alpha none (k * i) _ _ (by rw [hA]; ring),
    wrapL_append (decLen b * k) hkd sep _ _ i
      (by rw [encode_lines_length b hb1 hb2 msb alpha k i _ hA hxA])]
  congr 1
  have hl := encode_lines_length b hb1 hb2 msb alpha k 1 _ hB hxB
  apply wrapL_single
  · intro h0; rw [h0] at hl; simp at hl; omega
  · rw [hl]; simp

/-- Line lengths of a final partial line. -/
theorem lenUnwrapped_line (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (pad : Bool) (k r : Nat)
    (hr0 : 0 < r) (hr : r ≤ k * encLen b) :
    0 < encodedLenUnwrapped b pad r ∧ encodedLenUnwrapped b pad r ≤ decLen b * k := by
  have hsz := block_sizes b hb1 hb2
  have hdl := ew_decLen_pos b hb1 hb2
  unfold encodedLenUnwrapped encodedLenPad encodedLenBase ceilDiv
  split
  · have h1 : 1 ≤ (r + encLen b - 1) / encLen b :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have h2 : (r + encLen b - 1) / encLen b ≤ k := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have : Nat.succ k * encLen b = k * encLen b + encLen b := by rw [Nat.succ_mul]
      omega
    constructor
    · exact Nat.mul_pos (by omega) (by omega)
    · rw [Nat.mul_comm (decLen b)]; exact Nat.mul_le_mul_right _ h2
  · have h1 : 1 ≤ (8 * r + b - 1) / b := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have h2 : (8 * r + b - 1) / b ≤ decLen b * k := by
      apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have h8 : 8 * r ≤ b * (decLen b * k) := by
        calc 8 * r ≤ 8 * (k * encLen b) := Nat.mul_le_mul_left _ hr
        _ = (8 * encLen b) * k := by ring
        _ = b * (decLen b * k) := by rw [hsz.1]; ring
      have : Nat.succ (decLen b * k) * b = b * (decLen b * k) + b := by rw [Nat.succ_mul]; ring
      omega
    exact ⟨by omega, h2⟩

theorem lenUnwrapped_zero (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (pad : Bool) :
    encodedLenUnwrapped b pad 0 = 0 := by
  have hsz := block_sizes b hb1 hb2
  unfold encodedLenUnwrapped encodedLenPad encodedLenBase ceilDiv
  split
  · rw [Nat.div_eq_of_lt (by omega)]; simp
  · rw [Nat.div_eq_of_lt (by omega)]

theorem lenUnwrapped_split (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (pad : Bool) (k n L : Nat)
    (hn : k * encLen b * n ≤ L) :
    encodedLenUnwrapped b pad L =
      decLen b * k * n + encodedLenUnwrapped b pad (L - k * encLen b * n) := by
  have hsz := block_sizes b hb1 hb2
  unfold encodedLenUnwrapped encodedLenPad encodedLenBase
  split
  · rw [show L = (L - k * encLen b * n) + encLen b * (k * n) by
      rw [show encLen b * (k * n) = k * encLen b * n by ring]; omega]
    rw [ceilDiv_add_mul _ _ _ (by omega),
      show L - k * encLen b * n + encLen b * (k * n) - k * encLen b * n = L - k * encLen b * n by
        rw [show encLen b * (k * n) = k * encLen b * n by ring]; omega]
    ring
  · have h8 : 8 * L = 8 * (L - k * encLen b * n) + b * (decLen b * k * n) := by
      have : b * (decLen b * k * n) = (8 * encLen b) * (k * n) := by rw [hsz.1]; ring
      rw [this, show 8 * encLen b * (k * n) = 8 * (k * encLen b * n) by ring]; omega
    rw [h8, ceilDiv_add_mul _ _ _ hb1]; ring

theorem ceilDiv_lines (w n q : Nat) (hw : 1 ≤ w) (hq : q ≤ w) :
    ceilDiv (w * n + q) w = n + (if q = 0 then 0 else 1) := by
  rw [Nat.add_comm, ceilDiv_add_mul _ _ _ hw]
  split
  · rename_i h; subst h; unfold ceilDiv; rw [Nat.div_eq_of_lt (by omega)]; omega
  · unfold ceilDiv
    have : (q + w - 1) / w = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [this]; omega

/-- The specification's wrapped encoding, split into the full lines and the final line. -/
theorem wrap_encode_eq (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (pad : Option Nat) (k : Nat) (hk : 1 ≤ k) (sep : List Nat) (hsep : sep ≠ []) (L : List Nat)
    (hx : ∀ x ∈ L, x < 256) (n : Nat) (hn : k * encLen b * n ≤ L.length)
    (hr : L.length - k * encLen b * n < k * encLen b) :
    wrap (decLen b * k) sep (encode b msb alpha pad L) =
      wrapL (decLen b * k) sep (encode b msb alpha none (L.take (k * encLen b * n))) ++
      (if k * encLen b * n < L.length then
        encode b msb alpha pad (L.drop (k * encLen b * n)) ++ sep else []) := by
  have hdl := ew_decLen_pos b hb1 hb2
  have hkd : 1 ≤ decLen b * k := Nat.mul_pos (by omega) (by omega)
  have hA : (L.take (k * encLen b * n)).length = k * encLen b * n := by simp; omega
  have hxA : ∀ x ∈ L.take (k * encLen b * n), x < 256 :=
    fun x hx' => hx x (List.mem_of_mem_take hx')
  have hxB : ∀ x ∈ L.drop (k * encLen b * n), x < 256 :=
    fun x hx' => hx x (List.mem_of_mem_drop hx')
  rw [wrap_eq_wrapL _ (by omega) hsep]
  conv_lhs => rw [← List.take_append_drop (k * encLen b * n) L]
  rw [encode_append_mul b hb1 hb2 msb alpha pad (k * n) _ _ (by rw [hA]; ring),
    encode_lines_pad b hb1 hb2 msb alpha pad k n _ hA hxA,
    wrapL_append (decLen b * k) hkd sep _ _ n
      (by rw [encode_lines_length b hb1 hb2 msb alpha k n _ hA hxA])]
  congr 1
  split
  · rename_i hlt
    have hl := encode_length b hb1 hb2 msb alpha pad _ hxB
    have hline := lenUnwrapped_line b hb1 hb2 pad.isSome k (L.drop (k * encLen b * n)).length
      (by simp; omega) (by simp; omega)
    apply wrapL_single
    · intro h0; rw [h0] at hl; simp only [List.length_nil] at hl; omega
    · rw [hl]; exact hline.2
  · rename_i hge
    have : L.drop (k * encLen b * n) = [] := List.drop_eq_nil_of_le (by omega)
    rw [this, encode_nil, wrapL_nil]

end DataEncodingProofs
