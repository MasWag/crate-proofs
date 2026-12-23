/-
  Adapted profile: list facts for decoding a wrapped padded encoding with ignored
  characters. Positions in the wrapped text `wrapL w sep S` and the block structure of the
  padded encoding `S = encode b msb alpha (some p) x`.
-/
import Aeneas
import Proofs.EncodeWrapMath

namespace DataEncodingProofs
open DataEncodingSpec

theorem take_setSlice_le {α : Type} (s s' : List α) (i m : Nat) (h1 : i + m ≤ s.length)
    (h2 : m ≤ s'.length) :
    (s.setSlice! i s').take (i + m) = s.take i ++ s'.take m := by
  unfold List.setSlice!
  have hti : (List.take i s).length = i := by simp; omega
  rw [List.append_assoc, List.take_append, hti, Nat.add_sub_cancel_left,
    List.take_of_length_le (by omega), List.take_append]
  have hn : m ≤ (List.take (min s'.length (s.length - i)) s').length := by simp; omega
  rw [List.take_take, Nat.sub_eq_zero_of_le hn, List.take_zero, List.append_nil,
    Nat.min_eq_left (show m ≤ min s'.length (s.length - i) by omega)]

theorem ceilDiv_zero_left (w : Nat) (hw : 1 ≤ w) : ceilDiv 0 w = 0 := by
  unfold ceilDiv; exact Nat.div_eq_of_lt (by omega)

theorem mul_lt_of_lt_ceilDiv (n e J : Nat) (he : 1 ≤ e) (h : J < ceilDiv n e) : J * e < n := by
  unfold ceilDiv at h
  have := (Nat.le_div_iff_mul_le (by omega : 0 < e)).mp (show J + 1 ≤ _ from h)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem ceilDiv_le_of_le_mul (n e J : Nat) (he : 1 ≤ e) (h : n ≤ J * e) : ceilDiv n e ≤ J := by
  unfold ceilDiv
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul]; omega

theorem wrapL_length (w : Nat) (hw : 1 ≤ w) (sep : List Nat) :
    ∀ (n : Nat) (T : List Nat), T.length ≤ n →
    (wrapL w sep T).length = T.length + sep.length * ceilDiv T.length w := by
  intro n
  induction n with
  | zero =>
    intro T hT
    have : T = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [wrapL_nil, ceilDiv_zero_left w hw]
  | succ n ih =>
    intro T hT
    by_cases h0 : T = []
    · subst h0; simp [wrapL_nil, ceilDiv_zero_left w hw]
    have hpos : 0 < T.length := List.length_pos_iff.mpr h0
    by_cases hlt : T.length ≤ w
    · rw [wrapL_single w sep T h0 hlt, List.length_append]
      have : ceilDiv T.length w = 1 := by
        unfold ceilDiv; exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this]; ring
    · have htl : (T.take w).length = w * 1 := by simp; omega
      have hne : T.take w ≠ [] := by
        intro h; rw [h] at htl; simp at htl; omega
      conv_lhs => rw [← List.take_append_drop w T]
      rw [wrapL_append w hw sep _ _ 1 htl, wrapL_single w sep _ hne (by rw [htl]; omega),
        List.length_append, List.length_append, ih _ (by simp; omega), htl]
      have hc : ceilDiv T.length w = ceilDiv (T.drop w).length w + 1 := by
        rw [List.length_drop, show T.length = (T.length - w) + w * 1 by omega,
          ceilDiv_add_mul _ _ _ hw]
        congr 2; omega
      rw [hc, List.length_drop]
      have : T.length = w + (T.length - w) := by omega
      rw [Nat.mul_add, Nat.mul_one]; omega

/-- The first line of a nonempty text, its separator, and the remaining lines. -/
theorem wrapL_line (w : Nat) (hw : 1 ≤ w) (sep U : List Nat) (hUne : U ≠ []) :
    wrapL w sep U = U.take w ++ sep ++ wrapL w sep (U.drop w) := by
  by_cases hshort : U.length ≤ w
  · rw [wrapL_single w sep U hUne hshort, List.take_of_length_le hshort,
      List.drop_eq_nil_of_le hshort, wrapL_nil, List.append_nil]
  · have htl : (U.take w).length = w * 1 := by simp; omega
    have hne : U.take w ≠ [] := by intro h; rw [h] at htl; simp at htl; omega
    conv_lhs => rw [← List.take_append_drop w U]
    rw [wrapL_append w hw sep _ _ 1 htl, wrapL_single w sep _ hne (by rw [htl]; omega),
      List.append_assoc]

theorem wrapL_take_head (w : Nat) (hw : 1 ≤ w) (sep U : List Nat) (d : Nat) (hd : d ≤ w)
    (hdU : d ≤ U.length) (hUne : U ≠ []) :
    (wrapL w sep U).take d = U.take d := by
  rw [wrapL_line w hw sep U hUne, List.append_assoc, List.take_append_of_le_length
    (by simp; omega), List.take_take, Nat.min_eq_left hd]

/-- The wrapped text after position `o` of line `li` (before the separator of that line). -/
theorem wrapL_drop_line (w : Nat) (hw : 1 ≤ w) (sep S : List Nat) (li o : Nat)
    (h1 : li * w ≤ o) (h2 : o ≤ (li + 1) * w) (h3 : li * w < S.length) (h4 : o ≤ S.length) :
    (wrapL w sep S).drop (o + sep.length * li) =
      (S.drop o).take ((li + 1) * w - o) ++ sep ++ wrapL w sep (S.drop ((li + 1) * w)) := by
  have hsw : (li + 1) * w = li * w + w := by rw [Nat.succ_mul]
  have hA : (S.take (li * w)).length = w * li := by
    rw [List.length_take, Nat.min_eq_left (by omega), Nat.mul_comm]
  conv_lhs => rw [← List.take_append_drop (li * w) S]
  rw [wrapL_append w hw sep _ _ li hA]
  have hAl : (wrapL w sep (S.take (li * w))).length = li * w + sep.length * li := by
    rw [wrapL_length w hw sep _ _ le_rfl, hA, show w * li = 0 + w * li by omega,
      ceilDiv_add_mul _ _ _ hw, ceilDiv_zero_left w hw]
    ring
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hAl,
    show o + sep.length * li - (li * w + sep.length * li) = o - li * w by omega]
  -- the line `li` and the rest
  set U := S.drop (li * w) with hU
  have hUl : U.length = S.length - li * w := by simp [hU]
  have hUne : U ≠ [] := by intro h; rw [h] at hUl; simp at hUl; omega
  have hwrapU := wrapL_line w hw sep U hUne
  have hdl : o - li * w ≤ (U.take w).length := by simp; omega
  rw [hwrapU, List.append_assoc, List.drop_append,
    Nat.sub_eq_zero_of_le hdl, List.drop_zero, ← List.append_assoc]
  congr 2
  · rw [hU, List.drop_take, List.drop_drop, show li * w + (o - li * w) = o by omega,
      show w - (o - li * w) = (li + 1) * w - o by omega]
  · rw [hU, List.drop_drop, hsw]

/-! ## Block structure of a padded encoding -/

theorem mem_encode (b : Nat) (msb : Bool) (alpha : List Nat) (pad : Option Nat) (x : List Nat)
    (c : Nat) (h : c ∈ encode b msb alpha pad x) : c ∈ alpha ∨ c = 0 ∨ pad = some c := by
  unfold encode at h
  simp only [List.mem_flatMap] at h
  obtain ⟨blk, _, h⟩ := h
  have hgetD : ∀ n, alpha.getD n 0 ∈ alpha ∨ alpha.getD n 0 = 0 := by
    intro n; rw [List.getD_eq_getElem?_getD]
    cases hh : alpha[n]? with
    | none => right; rfl
    | some v => left; exact List.mem_of_getElem? hh
  have hblk : ∀ c ∈ encodeBlock b msb alpha blk, c ∈ alpha ∨ c = 0 := by
    intro c hc
    unfold encodeBlock at hc
    simp only [List.mem_map] at hc
    obtain ⟨g, _, rfl⟩ := hc
    exact hgetD _
  cases pad with
  | none => rcases hblk c h with h | h <;> simp_all
  | some p =>
    simp only [List.mem_append, List.mem_replicate] at h
    rcases h with h | ⟨_, rfl⟩
    · rcases hblk c h with h | h <;> simp_all
    · simp

/-- Splitting a padded encoding after `i` full blocks. -/
theorem encode_some_split (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (p : Nat) (i : Nat) (A B : List Nat) (hA : A.length = encLen b * i) (hx : ∀ y ∈ A, y < 256) :
    encode b msb alpha (some p) (A ++ B) = encode b msb alpha none A ++ encode b msb alpha (some p) B ∧
      (encode b msb alpha none A).length = decLen b * i := by
  refine ⟨?_, ?_⟩
  · rw [encode_append_mul b hb1 hb2 msb alpha (some p) i A B hA,
      encode_some_full b hb1 hb2 msb alpha p i A hA hx]
  · have := encode_lines_length b hb1 hb2 msb alpha 1 i A (by rw [hA]; ring) hx
    rw [this]; ring

theorem encS_length (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (p : Nat) (x : List Nat) (hx : ∀ y ∈ x, y < 256) :
    (encode b msb alpha (some p) x).length = ceilDiv x.length (encLen b) * decLen b := by
  rw [(encode_some_length b hb1 hb2 msb alpha p x hx).2]; rfl

theorem encS_drop_le (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (p : Nat) (x : List Nat) (hx : ∀ y ∈ x, y < 256) (J : Nat) (hJ : J * encLen b ≤ x.length) :
    (encode b msb alpha (some p) x).drop (J * decLen b) =
      encode b msb alpha (some p) (x.drop (J * encLen b)) := by
  have hA : (x.take (J * encLen b)).length = encLen b * J := by
    rw [List.length_take, Nat.min_eq_left hJ, Nat.mul_comm]
  have hsp := encode_some_split b hb1 hb2 msb alpha p J _ (x.drop (J * encLen b)) hA
    (fun y hy => hx y (List.mem_of_mem_take hy))
  rw [List.take_append_drop] at hsp
  rw [hsp.1, List.drop_left' (by rw [hsp.2, Nat.mul_comm])]

theorem encS_drop (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (p : Nat) (x : List Nat) (hx : ∀ y ∈ x, y < 256) (J : Nat)
    (hJ : J ≤ ceilDiv x.length (encLen b)) :
    (encode b msb alpha (some p) x).drop (J * decLen b) =
      encode b msb alpha (some p) (x.drop (J * encLen b)) := by
  have hel := (block_sizes b hb1 hb2).2.1
  by_cases h : J * encLen b ≤ x.length
  · exact encS_drop_le b hb1 hb2 msb alpha p x hx J h
  · have hc := ceilDiv_le_of_le_mul x.length (encLen b) J hel (by omega)
    have hJe : J = ceilDiv x.length (encLen b) := by omega
    rw [List.drop_eq_nil_of_le (by omega : x.length ≤ J * encLen b), encode_nil,
      List.drop_eq_nil_of_le (by rw [encS_length b hb1 hb2 msb alpha p x hx, hJe])]

/-- Full blocks of the padded encoding are unpadded. -/
theorem encS_take_full (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (p : Nat) (x : List Nat) (hx : ∀ y ∈ x, y < 256) (J m : Nat)
    (h : (J + m) * encLen b ≤ x.length) :
    ((encode b msb alpha (some p) x).drop (J * decLen b)).take (m * decLen b) =
      encode b msb alpha none ((x.drop (J * encLen b)).take (m * encLen b)) := by
  rw [encS_drop_le b hb1 hb2 msb alpha p x hx J (by rw [Nat.add_mul] at h; omega)]
  obtain ⟨x', hx'def⟩ : ∃ x', x.drop (J * encLen b) = x' := ⟨_, rfl⟩
  rw [hx'def]
  have hx'l : x'.length = x.length - J * encLen b := by rw [← hx'def, List.length_drop]
  have hx' : ∀ y ∈ x', y < 256 := fun y hy => hx y (List.mem_of_mem_drop (hx'def ▸ hy))
  have hA : (x'.take (m * encLen b)).length = encLen b * m := by
    rw [List.length_take, Nat.min_eq_left (by rw [hx'l]; rw [Nat.add_mul] at h; omega),
      Nat.mul_comm]
  have hsp := encode_some_split b hb1 hb2 msb alpha p m _ (x'.drop (m * encLen b)) hA
    (fun y hy => hx' y (List.mem_of_mem_take hy))
  rw [List.take_append_drop] at hsp
  rw [hsp.1, List.take_left' (by rw [hsp.2, Nat.mul_comm])]

/-- One block of the padded encoding. -/
theorem encS_block (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (p : Nat) (x : List Nat) (hx : ∀ y ∈ x, y < 256) (J : Nat)
    (hJ : J < ceilDiv x.length (encLen b)) :
    ((encode b msb alpha (some p) x).drop (J * decLen b)).take (decLen b) =
      encode b msb alpha (some p) ((x.drop (J * encLen b)).take (encLen b)) := by
  have hel := (block_sizes b hb1 hb2).2.1
  have hJl := mul_lt_of_lt_ceilDiv x.length (encLen b) J hel hJ
  by_cases hfull : (J + 1) * encLen b ≤ x.length
  · have := encS_take_full b hb1 hb2 msb alpha p x hx J 1 hfull
    rw [Nat.one_mul, Nat.one_mul] at this
    rw [this]
    have hA : ((x.drop (J * encLen b)).take (encLen b)).length = encLen b * 1 := by
      rw [List.length_take, List.length_drop,
        Nat.min_eq_left (by rw [Nat.add_mul, Nat.one_mul] at hfull; omega), Nat.mul_one]
    exact (encode_some_full b hb1 hb2 msb alpha p 1 _ hA
      (fun y hy => hx y (List.mem_of_mem_drop (List.mem_of_mem_take hy)))).symm
  · have hf2 : x.length < J * encLen b + encLen b := by
      rw [Nat.add_mul, Nat.one_mul] at hfull; omega
    rw [encS_drop_le b hb1 hb2 msb alpha p x hx J (by omega)]
    have hshort : (x.drop (J * encLen b)).length ≤ encLen b := by
      rw [List.length_drop]; omega
    rw [List.take_of_length_le hshort, List.take_of_length_le]
    rw [encS_length b hb1 hb2 msb alpha p _ (fun y hy => hx y (List.mem_of_mem_drop hy))]
    have : ceilDiv (x.drop (J * encLen b)).length (encLen b) = 1 := by
      unfold ceilDiv; rw [List.length_drop]; apply Nat.div_eq_of_lt_le
      · rw [Nat.one_mul]; omega
      · omega
    rw [this, Nat.one_mul]

end DataEncodingProofs
