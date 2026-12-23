import Proofs.Advance.Basic

/-!
# OSC storage lemmas for `Parser::advance` (adapted profile)

Closing an OSC field (`osc_params`/`osc_num_params` update) preserves `OscRepr`;
`osc_slice_adapted` returns the stored field bytes; `osc_dispatch_adapted` passes the stored
fields to the performer.
-/
open Aeneas Aeneas.Std Aeneas.Std.WP Result anstyle_parse
open AnstyleParseAdaptedSpec
namespace AnstyleParseAdaptedProofs

theorem groupStart_succ (A : List (List Nat)) (j : Nat) (g : List Nat) (hj : A[j]? = some g) :
    groupStart A (j+1) = groupStart A j + g.length := by
  have hjl : j < A.length := by
    rcases Nat.lt_or_ge j A.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hg : A[j] = g := by simpa [List.getElem?_eq_getElem hjl] using hj
  simp [groupStart, List.take_add_one, List.getElem?_eq_getElem hjl, hg]

theorem groupStart_add_le (A : List (List Nat)) (j : Nat) (g : List Nat) (hj : A[j]? = some g) :
    groupStart A j + g.length ≤ totalValues A := by
  rw [← groupStart_succ A j g hj]
  have := List.sum_take_add_sum_drop (List.map List.length A) (j+1)
  simp only [groupStart, totalValues, List.map_take]
  omega

theorem totalValues_eq_flatten (A : List (List Nat)) : totalValues A = A.flatten.length := by
  simp [totalValues, List.length_flatten]

theorem flatten_slice (A : List (List Nat)) (cur : List Nat) (j : Nat) (f : List Nat)
    (hj : A[j]? = some f) :
    ((A.flatten ++ cur).drop (groupStart A j)).take f.length = f := by
  have hjl : j < A.length := by
    rcases Nat.lt_or_ge j A.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at hj
  have hg : A[j] = f := by simpa [List.getElem?_eq_getElem hjl] using hj
  have hA : A = A.take j ++ f :: A.drop (j+1) := by
    conv => lhs; rw [← List.take_append_drop j A]
    rw [List.drop_eq_getElem_cons hjl, hg]
  have hgs : groupStart A j = (A.take j).flatten.length := by
    simp [groupStart, List.length_flatten]
  have hfl : A.flatten = (A.take j).flatten ++ (f ++ (A.drop (j+1)).flatten) := by
    conv => lhs; rw [hA]
    simp
  rw [hgs, hfl]
  simp

section
variable {C P K : Type} (acc : CharAccumulator C) (perf : Perform P)

theorem oscrepr_close (p : Parser C) (fields : List (List Nat)) (cur : List Nat)
    (h : OscRepr p fields cur) (hroom : fields.length < 16)
    (a : Array (Std.Usize × Std.Usize) 16#usize) (i bg idx : Std.Usize)
    (hbg : bg.val = totalValues fields) (hidx : idx.val = p.osc_raw.val.length)
    (ha : a.val = p.osc_params.val.set fields.length (bg, idx)) (hi : i.val = fields.length + 1) :
    OscRepr { p with osc_params := a, osc_num_params := i } (fields ++ [cur]) [] := by
  obtain ⟨hn, h16, hraw, hpar⟩ := h
  have hlen : p.osc_params.val.length = 16 := by simp
  refine ⟨by simp [hi], by simp; omega, by simp [hraw], ?_⟩
  intro j f hj
  simp only [ha]
  rcases Nat.lt_or_ge j fields.length with hlt | hge
  · have hj' : fields[j]? = some f := by rw [List.getElem?_append_left hlt] at hj; exact hj
    rw [List.getElem?_set_ne (by omega), groupStart_append_left _ _ _ (Nat.le_of_lt hlt)]
    exact hpar j f hj'
  · rw [List.getElem?_append_right hge] at hj
    have hj0 : j - fields.length = 0 := by
      by_contra h0
      rw [List.getElem?_eq_none (by simp; omega)] at hj
      cases hj
    have hjeq : j = fields.length := by omega
    subst hjeq
    simp only [hj0, List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    rw [List.getElem?_set_self (by omega), groupStart_append_left _ _ _ (Nat.le_refl _),
      groupStart_length]
    have : p.osc_raw.val.length = totalValues fields + cur.length := by
      have := congrArg List.length hraw
      simp at this
      simp [totalValues]; omega
    simp [hbg, hidx, this]

theorem osc_begin (p : Parser C) (fields : List (List Nat)) (cur : List Nat)
    (h : OscRepr p fields cur) (hpos : 0 < fields.length) :
    ∃ e, p.osc_params.val[fields.length - 1]? = some e ∧ e.2.val = totalValues fields := by
  obtain ⟨hn, h16, hraw, hpar⟩ := h
  obtain ⟨f, hf⟩ : ∃ f, fields[fields.length - 1]? = some f :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have := hpar _ f hf
  obtain ⟨e, he, hev⟩ := Option.map_eq_some_iff.mp this
  refine ⟨e, he, ?_⟩
  have h2 := congrArg Prod.snd hev
  simp only at h2
  rw [h2, ← groupStart_succ _ _ _ hf, Nat.sub_add_cancel hpos, groupStart_length]

theorem osc_slice_ok (q : Parser C) (fields : List (List Nat)) (cur : List Nat)
    (h : OscRepr q fields cur) (i : Std.Usize) :
    ∃ s, Parser.osc_slice_adapted acc q i = ok s ∧
      (∀ f, fields[i.val]? = some f → bytesOf s = f) := by
  obtain ⟨hn, h16, hraw, hpar⟩ := h
  unfold Parser.osc_slice_adapted
  by_cases hi : i < q.osc_num_params
  · have hi' : i.val < fields.length := by scalar_tac
    obtain ⟨f, hf⟩ : ∃ f, fields[i.val]? = some f := ⟨_, List.getElem?_eq_getElem hi'⟩
    obtain ⟨e, he, hev⟩ := Option.map_eq_some_iff.mp (hpar _ f hf)
    simp only [hi, if_true, Array.index_usize, Array.getElem?_Usize_eq, he, bind_ok, bind_tc_ok]
    obtain ⟨e1, e2⟩ := e
    simp only [Prod.mk.injEq] at hev
    have hle := groupStart_add_le fields i.val f hf
    have hrl : q.osc_raw.val.length = totalValues fields + cur.length := by
      have := congrArg List.length hraw
      simp at this
      simp [totalValues]; omega
    obtain ⟨s, hs, hsv, -⟩ := ok_of_spec (alloc.vec.Vec.index_Range_spec q.osc_raw
      { start := e1, «end» := e2 } (by simp; omega) (by simp; omega))
    refine ⟨s, hs, fun f' hf' => ?_⟩
    rw [hf] at hf'; cases hf'
    simp only [bytesOf, hsv, List.slice]
    rw [hev.1, hev.2, Nat.add_sub_cancel_left, List.map_take, List.map_drop, hraw]
    exact flatten_slice fields cur i.val f hf
  · have hi' : fields.length ≤ i.val := by scalar_tac
    simp only [hi, if_false]
    refine ⟨_, rfl, fun f hf => ?_⟩
    simp [List.getElem?_eq_none hi'] at hf

theorem osc_dispatch_eq (q : Parser C) (fields : List (List Nat)) (cur : List Nat)
    (h : OscRepr q fields cur) :
    ∃ fs : Slice (Slice Std.U8), fs.val.map bytesOf = fields ∧ ∀ (x : P) (b : Std.U8),
      Parser.osc_dispatch_adapted acc perf q x b = perf.osc_dispatch x fs (decide (b = 7#u8)) := by
  obtain ⟨s0, hs0, hp0⟩ := osc_slice_ok acc q fields cur h 0#usize
  obtain ⟨s1, hs1, hp1⟩ := osc_slice_ok acc q fields cur h 1#usize
  obtain ⟨s2, hs2, hp2⟩ := osc_slice_ok acc q fields cur h 2#usize
  obtain ⟨s3, hs3, hp3⟩ := osc_slice_ok acc q fields cur h 3#usize
  obtain ⟨s4, hs4, hp4⟩ := osc_slice_ok acc q fields cur h 4#usize
  obtain ⟨s5, hs5, hp5⟩ := osc_slice_ok acc q fields cur h 5#usize
  obtain ⟨s6, hs6, hp6⟩ := osc_slice_ok acc q fields cur h 6#usize
  obtain ⟨s7, hs7, hp7⟩ := osc_slice_ok acc q fields cur h 7#usize
  obtain ⟨s8, hs8, hp8⟩ := osc_slice_ok acc q fields cur h 8#usize
  obtain ⟨s9, hs9, hp9⟩ := osc_slice_ok acc q fields cur h 9#usize
  obtain ⟨s10, hs10, hp10⟩ := osc_slice_ok acc q fields cur h 10#usize
  obtain ⟨s11, hs11, hp11⟩ := osc_slice_ok acc q fields cur h 11#usize
  obtain ⟨s12, hs12, hp12⟩ := osc_slice_ok acc q fields cur h 12#usize
  obtain ⟨s13, hs13, hp13⟩ := osc_slice_ok acc q fields cur h 13#usize
  obtain ⟨s14, hs14, hp14⟩ := osc_slice_ok acc q fields cur h 14#usize
  obtain ⟨s15, hs15, hp15⟩ := osc_slice_ok acc q fields cur h 15#usize
  have hn := h.1
  have h16 := h.2.1
  refine ⟨?fs, ?_, fun x b => ?eq⟩
  case eq =>
    unfold Parser.osc_dispatch_adapted
    simp only [hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15, bind_ok, bind_tc_ok]
    simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index]
    rw [if_pos (by simp [Array.to_slice, Array.make]; omega)]
    simp only [bind_ok, bind_tc_ok]
    rfl
  simp only [Array.to_slice, Array.make, Slice.from_val, List.slice, List.drop_zero, Nat.sub_zero, hn]
  apply List.ext_getElem
  · simp; omega
  intro j hj1 hj2
  simp only [List.getElem_map, List.getElem_take]
  have hf : fields[j]? = some fields[j] := List.getElem?_eq_getElem hj2
  have hj16 : j < 16 := by omega
  generalize fields[j] = f at hf ⊢
  match j, hj16, hf with
  | 0, _, hf => exact hp0 _ (by simpa using hf)
  | 1, _, hf => exact hp1 _ (by simpa using hf)
  | 2, _, hf => exact hp2 _ (by simpa using hf)
  | 3, _, hf => exact hp3 _ (by simpa using hf)
  | 4, _, hf => exact hp4 _ (by simpa using hf)
  | 5, _, hf => exact hp5 _ (by simpa using hf)
  | 6, _, hf => exact hp6 _ (by simpa using hf)
  | 7, _, hf => exact hp7 _ (by simpa using hf)
  | 8, _, hf => exact hp8 _ (by simpa using hf)
  | 9, _, hf => exact hp9 _ (by simpa using hf)
  | 10, _, hf => exact hp10 _ (by simpa using hf)
  | 11, _, hf => exact hp11 _ (by simpa using hf)
  | 12, _, hf => exact hp12 _ (by simpa using hf)
  | 13, _, hf => exact hp13 _ (by simpa using hf)
  | 14, _, hf => exact hp14 _ (by simpa using hf)
  | 15, _, hf => exact hp15 _ (by simpa using hf)
  | n+16, h, _ => exact absurd h (by omega)

end
end AnstyleParseAdaptedProofs
