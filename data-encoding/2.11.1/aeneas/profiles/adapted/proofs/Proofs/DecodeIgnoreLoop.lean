/-
  Adapted profile: the outer loop of `decode_wrap_mut_a` (`has_ignore = true`) on a wrapped
  padded encoding, and the resulting round trip, relative to `PadDecodeOk` and
  `PadDecodeStop` (properties of `decode_pad_mut_a`).
-/
import Proofs.DecodeIgnore
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

theorem wi_getElem!_of_drop {l A B : List Nat} {i : Nat} (h : l.drop i = A ++ B) {j : Nat}
    (hj : j < B.length) : l[i + A.length + j]! = B[j]! := by
  have : (l.drop i)[A.length + j]? = B[j]? := by
    rw [h, List.getElem?_append_right (by omega)]; simp
  rw [List.getElem?_drop, ← Nat.add_assoc] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, this]

theorem wi_vals_slice (input s : Slice Std.U8) (a b : Nat) (h : s.val = input.val.slice a b) :
    vals s = ((vals input).drop a).take (b - a) := by
  unfold vals; rw [h]; simp [List.slice, List.map_take, List.map_drop]

theorem wi_vals_drop (input s : Slice Std.U8) (a : Nat) (h : s.val = input.val.drop a) :
    vals s = (vals input).drop a := by
  unfold vals; rw [h]; simp [List.map_drop]

theorem wi_vals_back (out s : Slice Std.U8) (back : Slice Std.U8 → Slice Std.U8) (a : Nat)
    (h : ∀ s2, back s2 = out.setSlice! a s2.val) (s2 : Slice Std.U8) :
    vals (back s2) = (vals out).setSlice! a (vals s2) := by
  unfold vals; rw [h]; simp [List.map_setSlice!]

theorem wi_vals_back' (out s : Slice Std.U8) (back : Slice Std.U8 → Slice Std.U8) (a : Nat)
    (h : ∀ s2, (back s2).val = out.val.setSlice! a s2.val) (s2 : Slice Std.U8) :
    vals (back s2) = (vals out).setSlice! a (vals s2) := by
  unfold vals; rw [h]; simp [List.map_setSlice!]

theorem wi_take_min (x : List Nat) (a : Nat) : x.take (min a x.length) = x.take a := by
  rcases Nat.le_total a x.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_length, List.take_of_length_le h]

/-- Loop invariant of `decode_wrap_mut_a` on `wrapL w sep (encode … (some p) x)`: `J` blocks
consumed, `li` separators passed. -/
def WiInv (dl el w seplen NB xlen : Nat) (J li : Nat) (ip op : Nat) : Prop :=
  J ≤ NB ∧ li * w ≤ J * dl ∧ J * dl ≤ li * w + w ∧ (li * w < J * dl ∨ J = 0) ∧
  ip = J * dl + seplen * li ∧ op = min (J * el) xlen

theorem decode_wrap_mut_loop_spec (bit : Std.Usize) (msb ctb : Bool)
    (vt : Std.Array Std.U8 256#usize) (alpha : List Nat) (p : Nat) (hb1 : 1 ≤ bit.val)
    (hb2 : bit.val ≤ 6) (hOk : PadDecodeOk bit msb ctb vt alpha p)
    (hStop : PadDecodeStop bit msb ctb vt alpha)
    (k : Nat) (hk : 1 ≤ k) (sep : List Nat) (hsep0 : sep ≠ [])
    (hsepl : sep.length < decLen bit.val) (hsepI : ∀ c ∈ sep, wiIgn vt c)
    (x : List Nat) (hx : ∀ z ∈ x, z < 256)
    (hSI : ∀ c ∈ encode bit.val msb alpha (some p) x, ¬ wiIgn vt c)
    (input output : Slice Std.U8)
    (hin : vals input = wrapL (decLen bit.val * k) sep (encode bit.val msb alpha (some p) x))
    (ho : output.length = input.length / decLen bit.val * encLen bit.val)
    (hl : input.length ≤ Usize.max / 8) :
    ∀ (out : Slice Std.U8) (ip op : Std.Usize) (J li : Nat),
    WiInv (decLen bit.val) (encLen bit.val) (decLen bit.val * k) sep.length
      (ceilDiv x.length (encLen bit.val)) x.length J li ip.val op.val →
    out.length = output.length → (vals out).take op.val = x.take op.val →
    adapted.decode_wrap_mut_a_loop bit msb ctb vt true input out ip op ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = x ⦄ := by
  intro out ip op J li hinv hol hpre
  have hsz := block_sizes bit.val hb1 hb2
  have hdl1 := ew_decLen_pos bit.val hb1 hb2
  have hel1 := hsz.2.1
  have hU : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hOmax : output.length ≤ Usize.max := by scalar_tac
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  -- names for the recurring quantities
  obtain ⟨S, hS⟩ : ∃ S, encode bit.val msb alpha (some p) x = S := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ NB, ceilDiv x.length (encLen bit.val) = NB := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, decLen bit.val * k = w := ⟨_, rfl⟩
  rw [hS, hw] at hin; rw [hS] at hSI; rw [hNB, hw] at hinv
  have hw1 : decLen bit.val ≤ w := by rw [← hw]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hSl : S.length = NB * decLen bit.val := by
    rw [← hS, ← hNB]; exact encS_length bit.val hb1 hb2 msb alpha p x hx
  have hN : input.length = S.length + sep.length * ceilDiv S.length w := by
    rw [← vals_length, hin]; exact wrapL_length w (by omega) sep _ _ le_rfl
  have hSN : S.length ≤ input.length := by rw [hN]; omega
  have hNBx : ∀ t, t < NB → t * encLen bit.val < x.length := fun t ht =>
    mul_lt_of_lt_ceilDiv x.length (encLen bit.val) t hel1 (by rw [hNB]; exact ht)
  have hNBO : NB ≤ input.length / decLen bit.val :=
    (Nat.le_div_iff_mul_le (by omega)).2 (by rw [← hSl]; exact hSN)
  have holen : NB * encLen bit.val ≤ output.length := by
    rw [ho]; exact Nat.mul_le_mul_right _ hNBO
  unfold adapted.decode_wrap_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Slice Std.U8 × Std.Usize × Std.Usize) => input.length - q.2.1.val)
    (inv := fun q => ∃ J li, WiInv (decLen bit.val) (encLen bit.val) w sep.length NB x.length
      J li q.2.1.val q.2.2.val ∧ q.1.length = output.length ∧
      (vals q.1).take q.2.2.val = x.take q.2.2.val)
  · rintro ⟨out', ip', op'⟩ ⟨J, li, ⟨hJ, hl1, hl2, hl3, hip, hop⟩, hol', hpre'⟩
    simp only at hJ hl1 hl2 hl3 hip hop hol' hpre'
    unfold adapted.decode_wrap_mut_a_loop.body
    dsimp only
    by_cases hNB0 : NB = 0
    · -- empty input
      have hx0 : x.length = 0 := by
        rcases Nat.eq_zero_or_pos x.length with h | h
        · exact h
        · have : 1 ≤ ceilDiv x.length (encLen bit.val) := by
            unfold ceilDiv; exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
          omega
      have hS0 : S.length = 0 := by rw [hSl, hNB0, Nat.zero_mul]
      have hN0 : input.length = 0 := by rw [hN, hS0, ceilDiv_zero_left w (by omega)]; simp
      have hJ0 : J = 0 := by omega
      have hli0 : li * w = 0 := by rw [hJ0, Nat.zero_mul] at hl1; omega
      have hip0 : ip'.val = 0 := by
        rw [hip, hJ0]; rcases Nat.mul_eq_zero.mp hli0 with h | h
        · rw [h]; simp
        · omega
      have hnlt : ¬ ip' < Slice.len input := by
        intro h; have := (UScalar.lt_equiv ip' (Slice.len input)).mp h
        rw [hilv] at this; omega
      rw [if_neg hnlt]
      apply WP.spec_bind (skip_ignore_spec vt input ip' 0 (by omega) (by omega)
        (fun j h1 h2 => by omega) (fun h => by omega))
      intro i3 hi3
      have : i3 = Slice.len input := UScalar.eq_of_val_eq (by rw [hi3, hilv, hN0])
      rw [if_pos this]
      simp only [WP.spec_ok]
      have hl0 : x = [] := List.eq_nil_of_length_eq_zero hx0
      refine ⟨⟨op', rfl, ?_⟩, ?_⟩
      · rw [hop, hJ0, hx0]; simp
      · rw [hl0]; simp
    have hNB1 : 1 ≤ NB := by omega
    have hJS : J * decLen bit.val ≤ S.length := by rw [hSl]; exact Nat.mul_le_mul_right _ hJ
    have hliS : li * w < S.length := by
      rcases hl3 with h | h
      · omega
      · subst h
        have : li * w ≤ 0 := by rw [Nat.zero_mul] at hl1; exact hl1
        have : 0 < NB * decLen bit.val := Nat.mul_pos (by omega) (by omega)
        omega
    have hsucc : (li + 1) * w = li * w + w := by rw [Nat.succ_mul]
    have hR := wrapL_drop_line w (by omega) sep S li (J * decLen bit.val) hl1 (by omega) hliS hJS
    rw [← hin, ← hip] at hR
    have hRl := congrArg List.length hR
    simp only [List.length_drop, List.length_append, vals_length] at hRl
    have hsep1 : 1 ≤ sep.length := List.length_pos_iff.mpr hsep0
    have hiplt : ip'.val < input.length := by omega
    have hlt : ip' < Slice.len input := (UScalar.lt_equiv ip' (Slice.len input)).mpr
      (by rw [hilv]; exact hiplt)
    rw [if_pos hlt]
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = input.length - ip'.val := by rw [hi4, hilv]
    step with (decode_wrap_len_a_spec bit true i4 hb1 hb2 (by rw [hi4v]; omega)) as ⟨i5, i6, h56⟩
    simp only [ite_true] at h56
    obtain ⟨hi5, hi6⟩ := h56
    have hi5le : i5.val ≤ i4.val := by rw [hi5]; exact Nat.div_mul_le_self _ _
    step as ⟨i7, hi7⟩
    have hi7le : i7.val ≤ input.length := by omega
    step as ⟨s, hsv, hsl⟩
    have hsl' : s.length = i5.val := by rw [hsl, hi7]; omega
    have hvs : vals s = ((vals input).drop ip'.val).take i5.val := by
      rw [wi_vals_slice input s ip'.val i7.val hsv, hi7]; congr 1; omega
    -- output window bound
    have hop'le : op'.val ≤ J * encLen bit.val := by rw [hop]; exact Nat.min_le_left _ _
    have hwin : op'.val + i6.val ≤ output.length := by
      rw [hi6, hi4v, ho]
      have h1 : J * decLen bit.val ≤ ip'.val := by rw [hip]; omega
      have h2 : J + (input.length - ip'.val) / decLen bit.val ≤ input.length / decLen bit.val := by
        apply (Nat.le_div_iff_mul_le (by omega)).2
        rw [Nat.add_mul]
        have := Nat.div_mul_le_self (input.length - ip'.val) (decLen bit.val)
        omega
      have h3 := Nat.mul_le_mul_right (encLen bit.val) h2
      rw [Nat.add_mul] at h3
      omega
    step as ⟨i8, hi8⟩
    step as ⟨s1, back, hs1v, hs1l, hback⟩
    have hs1l' : s1.length = i6.val := by rw [hs1l, hi8]; omega
    have hwinS : s1.length = s.length / decLen bit.val * encLen bit.val := by
      rw [hs1l', hsl', hi6, hi5, Nat.mul_div_cancel _ (by omega)]
    by_cases hlast : S.length ≤ (li + 1) * w
    · ---------------- last line: the padded decoder succeeds on the rest
      rw [List.take_of_length_le (by rw [List.length_drop]; omega), List.drop_eq_nil_of_le hlast,
        wrapL_nil, List.append_nil] at hR
      have hRl2 := congrArg List.length hR
      simp only [List.length_drop, List.length_append, vals_length] at hRl2
      have hrest : (S.drop (J * decLen bit.val)).length = (NB - J) * decLen bit.val := by
        rw [List.length_drop, hSl, Nat.sub_mul]
      have hsub : (NB - J) * decLen bit.val = NB * decLen bit.val - J * decLen bit.val :=
        Nat.sub_mul _ _ _
      have hi5v : i5.val = (NB - J) * decLen bit.val := by
        rw [hi5, hi4v]
        have : input.length - ip'.val = decLen bit.val * (NB - J) + sep.length := by
          rw [Nat.mul_comm, Nat.sub_mul]; rw [hSl] at hRl2; omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsepl, Nat.add_zero, Nat.mul_comm]
      have hvs' : vals s = encode bit.val msb alpha (some p) (x.drop (J * encLen bit.val)) := by
        rw [hvs, hR, List.take_left' (by rw [hrest, hi5v]), ← hS]
        exact encS_drop bit.val hb1 hb2 msb alpha p x hx J (by rw [hNB]; exact hJ)
      have hy : ∀ z ∈ x.drop (J * encLen bit.val), z < 256 :=
        fun z hz => hx z (List.mem_of_mem_drop hz)
      step with (hOk _ hy s s1 hvs' hwinS (by rw [hsl']; omega)) as ⟨r, s2, n, hr, hn, hpre2⟩
      rw [hr]
      split
      case h_2 => rename_i hb; cases hb
      rename_i hc; cases hc
      have hnv : n.val = x.length - J * encLen bit.val := by rw [hn, List.length_drop]
      have hxNB : x.length ≤ NB * encLen bit.val := by
        rw [← hNB]; unfold ceilDiv
        have h2 := Nat.lt_div_mul_add (a := x.length + encLen bit.val - 1)
          (show 0 < encLen bit.val by omega)
        omega
      have hopn : op'.val + n.val = x.length := by
        rw [hop, hnv]; rcases Nat.le_total (J * encLen bit.val) x.length with h | h
        · rw [Nat.min_eq_left h]; omega
        · rw [Nat.min_eq_right h]; omega
      have hxo : op'.val + n.val ≤ Usize.max := by omega
      step as ⟨i10, hi10⟩
      apply WP.spec_bind (skip_ignore_spec vt input i7 input.length (by omega) le_rfl
        (by
          intro j hj1 hj2
          have hjs : j - i7.val < sep.length := by omega
          have := wi_getElem!_of_drop hR hjs
          rw [hrest, ← hi5v, show ip'.val + i5.val + (j - i7.val) = j by omega] at this
          rw [this]
          exact hsepI _ (by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjs]; simp))
        (fun h => by omega))
      intro i11 hi11
      have : i11 = Slice.len input := UScalar.eq_of_val_eq (by rw [hi11, hilv])
      rw [if_pos this]
      simp only [WP.spec_ok]
      refine ⟨⟨i10, rfl, by rw [hi10, hopn]⟩, ?_⟩
      have hn2 : n.val ≤ (vals s2).length := by
        have := congrArg List.length hpre2; rw [List.length_take] at this; rw [hn]; omega
      rw [wi_vals_back out' s back op'.val hback s2, ← hopn,
        take_setSlice_le _ _ _ _ (by rw [vals_length, hol']; omega) hn2, hpre', hn, hpre2]
      rw [hop]
      rcases Nat.le_total (J * encLen bit.val) x.length with h | h
      · rw [Nat.min_eq_left h, List.take_append_drop]
      · rw [Nat.min_eq_right h, List.take_length, List.drop_eq_nil_of_le h, List.append_nil]
    · ---------------- not the last line
      have hlast' : (li + 1) * w < S.length := by omega
      obtain ⟨W, hWdef⟩ : ∃ W, wrapL w sep (S.drop ((li + 1) * w)) = W := ⟨_, rfl⟩
      rw [hWdef, List.append_assoc] at hR
      obtain ⟨J', hJ'⟩ : ∃ J', (li + 1) * k = J' := ⟨_, rfl⟩
      have hJ'w : J' * decLen bit.val = (li + 1) * w := by rw [← hJ', ← hw]; ring
      have hJ'NB : J' < NB := by
        by_contra hc
        have : NB * decLen bit.val ≤ J' * decLen bit.val := Nat.mul_le_mul_right _ (by omega)
        omega
      have hJJ' : J ≤ J' := by
        by_contra hc
        have : J' * decLen bit.val < J * decLen bit.val :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        omega
      have hJlt : J < NB := by omega
      obtain ⟨m, hm⟩ : ∃ m, J' - J = m := ⟨_, rfl⟩
      have hJm : J + m = J' := by omega
      have hell : (li + 1) * w - J * decLen bit.val = m * decLen bit.val := by
        rw [← hm, Nat.sub_mul, hJ'w]
      have hW'l : decLen bit.val ≤ (S.drop ((li + 1) * w)).length := by
        rw [List.length_drop, hSl, ← hJ'w, ← Nat.sub_mul]
        exact Nat.le_mul_of_pos_left _ (by omega)
      have hW'l2 : decLen bit.val ≤ S.length - (li + 1) * w := by
        rw [List.length_drop] at hW'l; exact hW'l
      have hW'ne : S.drop ((li + 1) * w) ≠ [] := by
        intro h; rw [h] at hW'l; simp at hW'l; omega
      have hWl : decLen bit.val ≤ W.length := by
        rw [← hWdef, wrapL_length w (by omega) sep _ _ le_rfl]; omega
      have hyfull : (J + m) * encLen bit.val ≤ x.length := by
        have := hNBx J' hJ'NB; rw [hJm]; omega
      have hseg := encS_take_full bit.val hb1 hb2 msb alpha p x hx J m hyfull
      rw [hS, ← hell] at hseg
      rw [hseg] at hR
      obtain ⟨y, hydef⟩ : ∃ y, (x.drop (J * encLen bit.val)).take (m * encLen bit.val) = y :=
        ⟨_, rfl⟩
      rw [hydef] at hR
      have hyl : y.length = m * encLen bit.val := by
        rw [← hydef, List.length_take, List.length_drop]
        rw [Nat.add_mul] at hyfull; omega
      have hy : ∀ z ∈ y, z < 256 := by
        rw [← hydef]; exact fun z hz => hx z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
      have hEy : (encode bit.val msb alpha none y).length = m * decLen bit.val := by
        have := encode_lines_length bit.val hb1 hb2 msb alpha 1 m y (by rw [hyl]; ring) hy
        rw [this]; ring
      have hRl3 := congrArg List.length hR
      simp only [List.length_drop, List.length_append, vals_length, hEy] at hRl3
      -- the window read by the padded decoder
      have hrem : input.length - ip'.val = m * decLen bit.val + sep.length + W.length := by
        omega
      have hi5lo : m * decLen bit.val + decLen bit.val ≤ i5.val := by
        rw [hi5, hi4v]
        have h1 : (m + 1) ≤ (input.length - ip'.val) / decLen bit.val :=
          (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.add_mul]; omega)
        have := Nat.mul_le_mul_right (decLen bit.val) h1
        rw [Nat.add_mul] at this; omega
      have hi5d : i5.val % decLen bit.val = 0 := by rw [hi5]; exact Nat.mul_mod_left _ _
      obtain ⟨c0, sep', hsepc⟩ : ∃ c0 sep', sep = c0 :: sep' := by
        cases sep with
        | nil => exact absurd rfl hsep0
        | cons a l => exact ⟨a, l, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t, i5.val - m * decLen bit.val = t + 1 :=
        ⟨i5.val - m * decLen bit.val - 1, by omega⟩
      have hvs' : vals s = encode bit.val msb alpha none y ++ c0 :: (sep' ++ W).take t := by
        rw [hvs, hR, List.take_append, hEy, List.take_of_length_le (by omega), ht, hsepc,
          List.cons_append, List.take_succ_cons]
      have hrestl : decLen bit.val ≤ ((sep' ++ W).take t).length + 1 := by
        rw [List.length_take, List.length_append]
        have : sep.length = sep'.length + 1 := by rw [hsepc, List.length_cons]
        omega
      step with (hStop y hy (by rw [hyl]; exact Nat.mul_mod_left _ _) c0 _ s s1
        (hsepI c0 (by rw [hsepc]; simp)) hvs' hrestl
        (by rw [hsl']; exact hi5d) hwinS (by rw [hsl']; omega))
        as ⟨r, s2, part, hr, hread, hwritten, hpre2⟩
      rw [hr]
      split
      case h_1 => rename_i hb; cases hb
      rename_i hc; cases hc
      rw [hEy] at hread; rw [hyl] at hwritten
      have hm1 : ip'.val + part.read.val ≤ Usize.max := by omega
      step as ⟨i9, hi9⟩
      have hopJ : op'.val = J * encLen bit.val := by
        rw [hop]; exact Nat.min_eq_left (by have := hNBx J hJlt; omega)
      have hJ'1 : (J' + 1) * encLen bit.val ≤ output.length := by
        have := Nat.mul_le_mul_right (encLen bit.val) (show J' + 1 ≤ NB by omega); omega
      have hJ'1e : (J' + 1) * encLen bit.val = J' * encLen bit.val + encLen bit.val := by
        rw [Nat.add_mul, Nat.one_mul]
      have hJme : J * encLen bit.val + m * encLen bit.val = J' * encLen bit.val := by
        rw [← Nat.add_mul, hJm]
      have hm2 : op'.val + part.written.val ≤ Usize.max := by omega
      step as ⟨i10, hi10⟩
      have hi9v : i9.val = ip'.val + m * decLen bit.val := by rw [hi9, hread]
      have hi10v : i10.val = J' * encLen bit.val := by rw [hi10, hwritten, hopJ, hJme]
      step as ⟨s3, hs3v, hs3l⟩
      have hvs3 : vals s3 = sep ++ W := by
        rw [wi_vals_drop input s3 _ hs3v, hi9v, ← List.drop_drop, hR, List.drop_left' hEy]
      have hbl1 : (back s2).length = output.length := by
        rw [hback]; simp [Slice.length] at hol' ⊢; exact hol'
      have hi10le : i10.val ≤ (back s2).length := by rw [hbl1, hi10v]; omega
      step as ⟨s4, back1, hs4v, hs4l, hback1⟩
      -- the next block
      have hblk := encS_block bit.val hb1 hb2 msb alpha p x hx J' (by rw [hNB]; exact hJ'NB)
      rw [hS, hJ'w] at hblk
      obtain ⟨y', hy'def⟩ : ∃ y', (x.drop (J' * encLen bit.val)).take (encLen bit.val) = y' :=
        ⟨_, rfl⟩
      rw [hy'def] at hblk
      have hy' : ∀ z ∈ y', z < 256 := by
        rw [← hy'def]; exact fun z hz => hx z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
      have hbl : (encode bit.val msb alpha (some p) y').length = decLen bit.val := by
        rw [← hblk, List.length_take, List.length_drop]; omega
      have hy'l : y'.length = min (encLen bit.val) (x.length - J' * encLen bit.val) := by
        rw [← hy'def, List.length_take, List.length_drop]
      have hT2 : ((vals s3).drop sep.length).take (decLen bit.val) =
          encode bit.val msb alpha (some p) y' := by
        rw [hvs3, List.drop_left' rfl, ← hWdef, wrapL_take_head w (by omega) sep _ _ hw1 hW'l hW'ne,
          hblk]
      have hOl : encLen bit.val ≤ s4.length := by
        rw [hs4l, hbl1, hi10v]; omega
      step with (decode_wrap_block_spec bit msb ctb vt alpha p hb1 hb2 hOk sep hsepI y' hy'
        (fun c hc => hSI c (by
          rw [← hblk] at hc; exact List.mem_of_mem_drop (List.mem_of_mem_take hc)))
        hbl s3 s4 (by rw [hvs3]; exact List.take_left' rfl) hT2 hOl)
        as ⟨r1, s5, i, n, hr1, hiv, hnv, hs5l, hpre5⟩
      rw [hr1]
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      split
      case h_2 => rename_i hb; cases hb
      rename_i hc; cases hc
      have hm3 : i9.val + i.val ≤ Usize.max := by omega
      step as ⟨i13, hi13⟩
      have hnle : n.val ≤ encLen bit.val := by rw [hnv, hy'l]; exact Nat.min_le_left _ _
      have hm4 : i10.val + n.val ≤ Usize.max := by omega
      step as ⟨i14, hi14⟩
      have hJ'x := hNBx J' hJ'NB
      have hop2 : i14.val = min ((J' + 1) * encLen bit.val) x.length := by
        rw [hi14, hi10v, hnv, hy'l, hJ'1e]
        rcases Nat.le_total (J' * encLen bit.val + encLen bit.val) x.length with h | h
        · rw [Nat.min_eq_left h, Nat.min_eq_left (by omega)]
        · rw [Nat.min_eq_right h, Nat.min_eq_right (by omega)]; omega
      have hJ'd : (J' + 1) * decLen bit.val = li * w + w + decLen bit.val := by
        rw [Nat.add_mul, Nat.one_mul, hJ'w, hsucc]
      refine ⟨⟨J' + 1, li + 1, ⟨by omega, ?_, ?_, ?_, ?_, hop2⟩, ?_, ?_⟩, ?_⟩
      · rw [hJ'd, hsucc]; omega
      · rw [hJ'd, hsucc]; omega
      · left; rw [hJ'd, hsucc]; omega
      · rw [hi13, hi9v, hiv, hip, hJ'd, Nat.mul_add, Nat.mul_one]
        have : J * decLen bit.val + m * decLen bit.val = li * w + w := by
          rw [← Nat.add_mul, hJm, hJ'w, hsucc]
        omega
      · have h5 := hback1 s5
        simp only [Slice.length] at hbl1 ⊢
        rw [h5, List.length_setSlice!]; exact hbl1
      · -- prefix of the output
        have e1 := wi_vals_back' (back s2) s4 back1 i10.val hback1 s5
        have e0 := wi_vals_back out' s back op'.val hback s2
        have hn5 : n.val ≤ (vals s5).length := by
          have := congrArg List.length hpre5; rw [List.length_take] at this; rw [hnv]; omega
        have hw2 : m * encLen bit.val ≤ (vals s2).length := by
          have := congrArg List.length hpre2; rw [List.length_take] at this; rw [hyl] at this
          omega
        have hpre2' : (vals s2).take (m * encLen bit.val) = y := by rw [← hyl]; exact hpre2
        have hpre5' : (vals s5).take n.val = y' := by rw [hnv]; exact hpre5
        have L1 : (vals (back s2)).take (J' * encLen bit.val) = x.take (J' * encLen bit.val) := by
          rw [e0, ← hJme, ← hopJ,
            take_setSlice_le _ _ _ _ (by rw [vals_length, hol', hopJ]; omega) hw2,
            hpre', hpre2', ← hydef, hopJ, ← List.take_add]
        have L2 : (vals (back1 s5)).take (J' * encLen bit.val + n.val) =
            x.take (J' * encLen bit.val) ++ y' := by
          rw [e1, hi10v, take_setSlice_le _ _ _ _ (by rw [vals_length, hbl1]; omega) hn5, L1,
            hpre5']
        rw [show i14.val = J' * encLen bit.val + n.val by rw [hi14, hi10v], L2, ← hy'def,
          ← List.take_add, hnv, hy'l]
        rcases Nat.le_total (encLen bit.val) (x.length - J' * encLen bit.val) with h | h
        · rw [Nat.min_eq_left h]
        · rw [Nat.min_eq_right h, show J' * encLen bit.val + (x.length - J' * encLen bit.val) =
            x.length by omega, List.take_length,
            List.take_of_length_le (show x.length ≤ J' * encLen bit.val + encLen bit.val by omega)]
      · rw [hi13, hi9v, hiv]; omega
  · exact ⟨J, li, hinv, hol, hpre⟩

/-- Ignored-character path of `decode_wrap_mut_a` on wrapped padded encoder output, relative
to `PadDecodeOk`/`PadDecodeStop`: it returns `Ok |x|` and writes `x`. -/
theorem decode_wrap_mut_a_ignore_roundtrip (bit : Std.Usize) (msb ctb : Bool)
    (vt : Std.Array Std.U8 256#usize) (alpha : List Nat) (p : Nat) (hb1 : 1 ≤ bit.val)
    (hb2 : bit.val ≤ 6) (hOk : PadDecodeOk bit msb ctb vt alpha p)
    (hStop : PadDecodeStop bit msb ctb vt alpha)
    (k : Nat) (hk : 1 ≤ k) (sep : List Nat) (hsep0 : sep ≠ [])
    (hsepl : sep.length < decLen bit.val) (hsepI : ∀ c ∈ sep, wiIgn vt c)
    (x : List Nat) (hx : ∀ z ∈ x, z < 256)
    (hSI : ∀ c ∈ encode bit.val msb alpha (some p) x, ¬ wiIgn vt c)
    (input output : Slice Std.U8)
    (hin : vals input = wrap (decLen bit.val * k) sep (encode bit.val msb alpha (some p) x))
    (ho : output.length = input.length / decLen bit.val * encLen bit.val)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_wrap_mut_a bit msb ctb vt true true input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧
      (vals res.2).take x.length = x ⦄ := by
  have hdl1 := ew_decLen_pos bit.val hb1 hb2
  have hin' := hin
  rw [wrap_eq_wrapL _ (Nat.mul_pos (by omega) (by omega)) hsep0] at hin'
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  unfold adapted.decode_wrap_mut_a
  simp only [ite_true]
  step with (decode_wrap_len_a_spec bit true input.len hb1 hb2 (by rw [hilv]; exact hl))
    as ⟨i3, i2, h⟩
  simp only [ite_true] at h
  have : Slice.len output = i2 := UScalar.eq_of_val_eq (by
    rw [h.2, hilv]; simp [Slice.len, Slice.length] at ho ⊢; exact ho)
  simp only [this, massert, ite_true, bind_ok]
  apply WP.spec_mono (decode_wrap_mut_loop_spec bit msb ctb vt alpha p hb1 hb2 hOk hStop k hk sep hsep0 hsepl
    hsepI x hx hSI input output hin' ho hl output 0#usize 0#usize 0 0
    ⟨Nat.zero_le _, by simp, by simp, Or.inr rfl, by simp, by simp⟩ rfl (by simp))
  intro res hres; exact hres

end DataEncodingProofs
