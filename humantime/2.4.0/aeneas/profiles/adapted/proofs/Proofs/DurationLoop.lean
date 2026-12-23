import Proofs.DurationEval

/-! Duration parser, main loop: `parse_adapted_loop`, `parse_adapted` and
`parse_duration_adapted` against the model's `durationObs` (release mode). -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

theorem skipWs_length (l : Chars) : (skipWs l).length ≤ l.length := by
  induction l with
  | nil => simp [skipWs]
  | cons hd tl ih =>
    obtain ⟨c, o⟩ := hd
    simp only [skipWs]; split <;> simp <;> omega

theorem dropWhile_tail_of_unit (r3 : Chars) (hu : ∀ c p r, r3 = (c, p) :: r → isUnitC c = true) :
    r3.dropWhile (fun x => isUnitC x.1) = r3.tail.dropWhile (fun x => isUnitC x.1) := by
  match r3, hu with
  | [], _ => rfl
  | (c, p) :: r, hu => simp [List.dropWhile, hu c p r rfl]

theorem drop_le_of_append (l X : List Nat) (st q : Nat) (hst : st ≤ l.length) (hq : q ≤ l.length)
    (h : l.drop st = X ++ l.drop q) : st ≤ q := by
  have := congrArg List.length h
  simp at this; omega

/-- Loop state invariant: the release state `(n, pos, out)` is the model's tokenizer
after the first digit `n` of a span, with the running total `acc`. -/
def LoopInv (s : Slice U8) (R : Option (Res DErr Nat)) (st : U64 × Usize × duration.DurationAdapted) :
    Prop :=
  ∃ r fuel acc, At s st.2.1.val r ∧ r.length ≤ fuel ∧ OutRel st.2.2 acc ∧
    R = combine (bytes s) acc (relBody s.length fuel st.1.val r)

/-- Continuing after a span evaluated to `acc'`, with the next span's first digit read. -/
theorem inv_next (s : Slice U8) (R : Option (Res DErr Nat)) (acc' fuel : Nat) (d2 : duration.DurationAdapted)
    (ss : Nat) (L : Chars) (c o : Nat) (r6 : Chars) (dd : U64) (p3 : Usize)
    (hR : R = combine (bytes s) acc' (tokenize RM s.length fuel false ss L))
    (hsk : skipWs L = (c, o) :: r6) (hdg : isDigitC c = true) (hdd : dd.val = c - 48)
    (hA : At s p3.val r6) (hlen : L.length ≤ fuel) (hout : OutRel d2 acc') :
    LoopInv s R (dd, p3, d2) := by
  have h1 := skipWs_length L
  rw [hsk] at h1; simp at h1
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  refine ⟨r6, f, acc', hA, by omega, hout, ?_⟩
  rw [hR, tokenize_digit _ _ _ _ _ _ _ _ _ hsk hdg, tokBody_release, hdd]

theorem loop_body_out (s : Slice U8) (R : Option (Res DErr Nat)) (n : U64) (pos : Usize)
    (out : duration.DurationAdapted) (hinv : LoopInv s R (n, pos, out)) :
    Out (duration.parse_adapted_loop.body s n pos out)
      (loopPost (fun y => ∃ v, R = some v ∧ RelD y v) (LoopInv s R) (fun st => rem s st.2.1.val)
        (n, pos, out))
      (R = none) := by
  obtain ⟨r, fuel, acc, hA, hfuel, hout, hR⟩ := hinv
  simp only at hA hout hR
  unfold duration.parse_adapted_loop.body
  apply Out_bind (Out_of_spec (scan_number_spec s pos n r hA)); intro rn hrn
  unfold relBody at hR
  cases hsn : scanNumberM s.length n.val r with
  | err e =>
    rw [hsn] at hrn hR; obtain ⟨e', rfl, he'⟩ := hrn
    simp only [branch_err, Std.bind_ok, from_residual_err]
    exact Out_ok ⟨_, by rw [hR, combine_nil_some], by simp [RelD, he']⟩
  | ok o =>
    rw [hsn] at hrn hR
    obtain ⟨nv, fr, st, p, rfl, hnv, hfr, hst, hAst, hAp⟩ := hrn
    simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
    obtain ⟨hlr3, hu3⟩ := scanNumberM_stop _ _ _ _ hsn
    have hafter := dropWhile_tail_of_unit o.r3 hu3
    obtain ⟨q, hAq, hdrop, hU⟩ := unit_word s o.r3 st.val hAst
    have hlaf : (o.r3.dropWhile (fun x => isUnitC x.1)).length ≤ o.r3.length :=
      (List.dropWhile_suffix _).length_le
    have hst_le : st.val ≤ s.length := hAst.1
    apply Out_bind (Out_of_spec (scan_unit_spec s p o.r3.tail hAp)); intro ru hru
    rw [← hafter] at hru
    simp only at hR
    rw [← hnv, ← hst] at hR
    generalize hw : List.map (fun x => x.1) (List.takeWhile (fun x => isUnitC x.1) o.r3) = w at hR hdrop hU
    cases haf : o.r3.dropWhile (fun x => isUnitC x.1) with
    | nil =>
      rw [haf] at hru hR hAq hlaf
      obtain ⟨e, p2, rfl, he, hAp2⟩ := hru
      simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
      have hq := At_len_nil hAq
      rw [← he] at hR
      rw [combine_cons] at hR
      have hse : st.val ≤ e.val := by rw [he]; exact hst_le
      apply Out_bind' (parse_unit_out s nv fr st e out acc w o.frac hout hfr hse (by omega)
        (by rw [he, ← hq]; exact hdrop) hU) (fun hF => by rw [hR, hF])
      intro r2 ⟨v, hv, hrel⟩
      rw [hv] at hR
      cases r2 with
      | Err e2 =>
        simp only [RelD] at hrel; subst hrel
        simp only [branch_err, Std.bind_ok, from_residual_err]
        exact Out_ok ⟨_, hR, rfl⟩
      | Ok d2 =>
        obtain ⟨hdn, rfl⟩ := hrel
        simp only [branch_ok, Std.bind_ok]
        apply Out_bind (Out_of_spec (first_char_spec s p2 [] hAp2)); intro rf hrf
        simp only [skipWs] at hrf
        obtain ⟨p3, rfl, -⟩ := hrf
        simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
        exact Out_ok ⟨_, by rw [hR]; simp [combine_nil_none], hdn, rfl⟩
    | cons hd r5 =>
      obtain ⟨c5, o5⟩ := hd
      rw [haf] at hru hR hAq hlaf
      have hq : o5 = q := by have := At_off hAq; simpa [offAt] using this
      subst hq
      simp only [List.length_cons] at hlaf
      by_cases hd5 : isDigitC c5 = true
      · simp only [RelUnit, hd5, ↓reduceIte] at hru hR
        obtain ⟨e, p2, dd, rfl, he, hdd, hAp2⟩ := hru
        simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
        cases ht : tokenize RM s.length fuel false o5 ((c5, o5) :: r5) with
        | mk sps te =>
          rw [ht] at hR
          simp only at hR
          rw [← he, combine_cons] at hR
          have hse : st.val ≤ e.val := by
            rw [he]; exact drop_le_of_append _ _ _ _ (by simpa using hst_le) (by simpa using hAq.1) hdrop
          apply Out_bind' (parse_unit_out s nv fr st e out acc w o.frac hout hfr hse
            (by rw [he]; exact hAq.1) (by rw [he]; exact hdrop) hU) (fun hF => by rw [hR, hF])
          intro r2 ⟨v, hv, hrel⟩
          rw [hv] at hR
          cases r2 with
          | Err e2 =>
            simp only [RelD] at hrel; subst hrel
            simp only [branch_err, Std.bind_ok, from_residual_err]
            exact Out_ok ⟨_, hR, rfl⟩
          | Ok d2 =>
            obtain ⟨hdn, rfl⟩ := hrel
            simp only [branch_ok, Std.bind_ok]
            apply Out_ok
            refine ⟨?_, ?_⟩
            · apply inv_next s R _ fuel d2 o5 ((c5, o5) :: r5) c5 o5 r5 dd p2
              · rw [hR, ← ht]
              · exact skipWs_cons_of_not_ws (isWS_of_digit hd5)
              · exact hd5
              · exact hdd
              · exact hAp2
              · simp; omega
              · exact ⟨hdn, rfl⟩
            · simp only; rw [rem_of_At hAp2, rem_of_At hA]; omega
      · by_cases hw5 : isWS c5 = true
        · simp only [RelUnit, hd5, hw5, Bool.false_eq_true, ↓reduceIte] at hru hR
          obtain ⟨e, p2, rfl, he, hAp2⟩ := hru
          simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
          cases ht : tokenize RM s.length fuel false (offAt s.length r5) r5 with
          | mk sps te =>
            rw [ht] at hR
            simp only at hR
            rw [← he, combine_cons] at hR
            have hse : st.val ≤ e.val := by
              rw [he]; exact drop_le_of_append _ _ _ _ (by simpa using hst_le) (by simpa using hAq.1) hdrop
            apply Out_bind' (parse_unit_out s nv fr st e out acc w o.frac hout hfr hse
              (by rw [he]; exact hAq.1) (by rw [he]; exact hdrop) hU) (fun hF => by rw [hR, hF])
            intro r2 ⟨v, hv, hrel⟩
            rw [hv] at hR
            cases r2 with
            | Err e2 =>
              simp only [RelD] at hrel; subst hrel
              simp only [branch_err, Std.bind_ok, from_residual_err]
              exact Out_ok ⟨_, hR, rfl⟩
            | Ok d2 =>
              obtain ⟨hdn, rfl⟩ := hrel
              simp only [branch_ok, Std.bind_ok]
              rw [← ht] at hR
              apply Out_bind (Out_of_spec (first_char_spec s p2 r5 hAp2)); intro rf hrf
              cases hsk : skipWs r5 with
              | nil =>
                rw [hsk] at hrf; simp only at hrf
                obtain ⟨p3, rfl, -⟩ := hrf
                simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
                exact Out_ok ⟨_, by rw [hR, tokenize_empty _ _ _ _ _ hsk]; simp [combine_nil_none], hdn, rfl⟩
              | cons hd6 r6 =>
                obtain ⟨c6, o6⟩ := hd6
                rw [hsk] at hrf
                by_cases hd6 : isDigitC c6 = true
                · simp only [hd6, ↓reduceIte] at hrf
                  obtain ⟨dd, p3, rfl, hdd, hAp3⟩ := hrf
                  simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
                  apply Out_ok
                  refine ⟨?_, ?_⟩
                  · exact inv_next s R _ fuel d2 _ r5 c6 o6 r6 dd p3 hR hsk hd6 hdd hAp3
                      (by simp at hlaf; omega) ⟨hdn, rfl⟩
                  · simp only
                    have h1 := skipWs_length r5
                    rw [hsk] at h1; simp at h1
                    rw [rem_of_At hAp3, rem_of_At hA]; omega
                · simp only [hd6, Bool.false_eq_true, ↓reduceIte] at hrf
                  subst hrf
                  simp only [branch_err, Std.bind_ok, from_residual_err]
                  apply Out_ok
                  have h1 := skipWs_length r5
                  rw [hsk] at h1; simp at h1
                  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
                  refine ⟨_, ?_, rfl⟩
                  rw [hR, tokenize_nonDigit _ _ _ _ _ _ _ _ hsk (by simpa using hd6), At_off hAp2]
                  simp [combine_nil_some, RelD, absErr]
        · simp only [RelUnit, hd5, hw5, Bool.false_eq_true, ↓reduceIte] at hru hR
          obtain ⟨e, rfl, he⟩ := hru
          simp only [branch_err, Std.bind_ok, from_residual_err]
          exact Out_ok ⟨_, by rw [hR, combine_nil_some], by simp [RelD, absErr, he]⟩

theorem parse_loop_out (s : Slice U8) (R : Option (Res DErr Nat)) (n : U64) (pos : Usize)
    (out : duration.DurationAdapted) (h : LoopInv s R (n, pos, out)) :
    Out (duration.parse_adapted_loop s n pos out) (fun y => ∃ v, R = some v ∧ RelD y v) (R = none) := by
  unfold duration.parse_adapted_loop
  refine loop_out _ (fun st => rem s st.2.1.val) (LoopInv s R) _ _ ?_ (n, pos, out) h
  rintro ⟨n1, p1, o1⟩ hinv
  exact loop_body_out s R n1 p1 o1 hinv

theorem tokenize_first_empty (len fuel ss : Nat) (cs : Chars) (h : skipWs cs = []) :
    tokenize RM len (fuel + 1) true ss cs = ([], some .empty) := by
  rw [tokenize, h]; simp

theorem parse_adapted_out (s : Slice U8) (cs : Chars) (hA : At s 0 cs) :
    Out (duration.parse_adapted s)
      (fun y => ∃ v, combine (bytes s) 0 (tokenize RM s.length (cs.length + 1) true 0 cs) = some v ∧
        RelD y v)
      (combine (bytes s) 0 (tokenize RM s.length (cs.length + 1) true 0 cs) = none) := by
  unfold duration.parse_adapted
  apply Out_bind (Out_of_spec (first_char_spec s 0#usize cs (by simpa using hA))); intro rf hrf
  cases hsk : skipWs cs with
  | nil =>
    rw [hsk] at hrf; obtain ⟨p, rfl, -⟩ := hrf
    simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
    exact Out_ok ⟨.err .empty, by rw [tokenize_first_empty _ _ _ _ hsk, combine_nil_some], rfl⟩
  | cons hd rest =>
    obtain ⟨c, o⟩ := hd
    rw [hsk] at hrf
    by_cases hd : isDigitC c = true
    · simp only [hd, ↓reduceIte] at hrf
      obtain ⟨d, p, rfl, hdv, hAp⟩ := hrf
      simp only [branch_ok, Std.bind_ok, uncurry_apply_pair]
      apply parse_loop_out
      have h1 := skipWs_length cs
      rw [hsk] at h1; simp at h1
      refine ⟨rest, cs.length, 0, hAp, by omega, ⟨by simp [NS], by simp⟩, ?_⟩
      rw [tokenize_digit _ _ _ _ _ _ _ _ _ hsk hd, tokBody_release, hdv]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrf
      subst hrf
      simp only [branch_err, Std.bind_ok, from_residual_err]
      exact Out_ok ⟨_, by rw [tokenize_nonDigit _ _ _ _ _ _ _ _ hsk (by simpa using hd),
        combine_nil_some], by simp [RelD, absErr]⟩

/-- **D5 (behaviour record), outcome form.** On valid UTF-8, the adapted parser
returns exactly the observed model's result, or panics exactly when the model
says `none`. -/
theorem parse_duration_out (s : Slice U8) (hv : ValidUtf8 (bytes s)) :
    Out (duration.parse_duration_adapted s)
      (fun y => ∃ v, durationObs (bytes s) = some v ∧ RelD y v)
      (durationObs (bytes s) = none) := by
  obtain ⟨cs, hA, hdec⟩ := At_start hv
  rw [durationObs_eq]
  unfold duration.parse_duration_adapted
  by_cases h48 : bytes s = [48]
  · have hl : s.len = 1#usize := by
      have := congrArg List.length h48; simp at this
      apply UScalar.eq_imp; simp [Slice.len, Slice.length] at this ⊢; exact this
    have h0 : (0 : Nat) < s.length := by
      have := congrArg List.length h48; simp [Slice.length] at this ⊢; omega
    simp only [hl, ↓reduceIte]
    apply Out_bind (Out_of_spec (Slice.index_usize_spec s 0#usize (by simpa using h0))); intro x hx
    have hx48 : x = 48#u8 := by
      apply UScalar.eq_imp
      have := congrArg (·[0]?) h48
      simp [bytes] at this
      rw [hx]; simp; rw [List.getElem?_eq_getElem (by simpa [Slice.length] using h0)] at this
      simpa using this
    simp only [hx48, ↓reduceIte, h48]
    exact Out_ok ⟨_, rfl, by simp [NS], by simp⟩
  · simp only [h48, ↓reduceIte, hdec]
    by_cases hl : s.len = 1#usize
    · simp only [hl, ↓reduceIte]
      have h0 : (0 : Nat) < s.length := by
        have := congrArg UScalar.val hl; simp [Slice.len] at this; simp [Slice.length]; omega
      apply Out_bind (Out_of_spec (Slice.index_usize_spec s 0#usize (by simpa using h0))); intro x hx
      have hx48 : ¬ x = 48#u8 := by
        intro he; apply h48
        have hl1 : s.val.length = 1 := by have := congrArg UScalar.val hl; simpa [Slice.len] using this
        obtain ⟨b, hb⟩ : ∃ b, s.val = [b] := by
          match hs : s.val, hl1 with
          | [b], _ => exact ⟨b, rfl⟩
        simp [hb] at hx
        simp [bytes, hb, ← hx, he]
      simp only [hx48, ↓reduceIte, bytes_length]
      exact parse_adapted_out s cs hA
    · simp only [hl, ↓reduceIte, bytes_length]
      exact parse_adapted_out s cs hA

end HumantimeProofs
