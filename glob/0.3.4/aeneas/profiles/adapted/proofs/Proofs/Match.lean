import Proofs.Parse

/-! Code-point matcher model `mfM`/`scanM` (release algorithm with its
`EntirePatternDoesntMatch` pruning) and the refinement
`matches_from_adapted`/`star_scan_adapted` = `mfM`/`scanM` (`matches_refine`).
Relating `mfM` to the independent `GlobSpec.Matches` is a separate step. -/

open Aeneas Aeneas.Std Aeneas.Std.WP
open glob

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace GlobProofs

mutual
/-- Release `matches_from` on model tokens/code points (with the release's
`EntirePatternDoesntMatch` pruning). -/
def mfM (o : MatchOptions) : List MTok → Bool → List Nat → MatchResult
  | [], _, file => if file = [] then .Match else .SubPatternDoesntMatch
  | t :: rest, fs, file =>
    if isStarM t then
      match mfM o rest fs file with
      | .SubPatternDoesntMatch => scanM o (decide (t = .anyRec)) rest fs file
      | m => m
    else match file with
      | [] => .EntirePatternDoesntMatch
      | c :: file' => if acceptsM t c fs o then mfM o rest (decide (c = 47)) file' else .SubPatternDoesntMatch
termination_by toks _ file => (file.length, toks.length, 1)

/-- The scan loop of a `*`/`**` token (`isRec` for `**`) over the remaining input. -/
def scanM (o : MatchOptions) (isRec : Bool) (rest : List MTok) : Bool → List Nat → MatchResult
  | fs, [] => mfM o rest fs []
  | fs, c :: file' =>
    if fs && o.require_literal_leading_dot && decide (c = 46) then .SubPatternDoesntMatch
    else if isRec && !(decide (c = 47)) then scanM o isRec rest (decide (c = 47)) file'
    else if !isRec && o.require_literal_separator && decide (c = 47) then .SubPatternDoesntMatch
    else match mfM o rest (decide (c = 47)) file' with
      | .SubPatternDoesntMatch => scanM o isRec rest (decide (c = 47)) file'
      | m => m
termination_by _ file => (file.length, rest.length + 1, 0)
end

/-! ## Helper specs -/

theorem is_star_spec (t : adapted.PatternTokenAdapted) :
    adapted.is_star_adapted t ⦃ b => b = isStarM (tokOf t) ⦄ := by
  unfold adapted.is_star_adapted; cases t <;> simp [tokOf, isStarM]

def isSubM : MatchResult → Bool
  | .SubPatternDoesntMatch => true
  | _ => false

theorem is_sub_spec (m : MatchResult) :
    adapted.is_sub_pattern_doesnt_match_adapted m ⦃ b => b = isSubM m ⦄ := by
  unfold adapted.is_sub_pattern_doesnt_match_adapted; cases m <;> simp [isSubM]

@[simp] theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

set_option maxHeartbeats 4000000 in
theorem token_accepts_spec (t : adapted.PatternTokenAdapted) (c : U32) (fs : Bool) (o : MatchOptions)
    (h : isStarM (tokOf t) = false) :
    adapted.token_accepts_adapted t c fs o ⦃ b => b = acceptsM (tokOf t) c.val fs o ⦄ := by
  unfold adapted.token_accepts_adapted
  have hdot : ∀ c : U32, (c = adapted.DOT) ↔ (c.val = 46) := by
    intro c; simp only [adapted.DOT]; constructor <;> intro e <;> scalar_tac
  apply spec_bind (is_separator_spec c); intro b hb
  obtain ⟨cs, rls, rld⟩ := o
  cases t <;> simp only [isStarM, tokOf, reduceCtorEq] at h <;>
    cases rls <;> cases rld <;> cases fs <;> cases hbv : b <;>
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok] <;>
    first
    | (apply (spec_ok _).mpr; simp_all [acceptsM, blockedM, tokOf]; done)
    | (apply spec_mono (chars_eq_spec _ _ _); intro r hr; simp_all [acceptsM, tokOf]; done)
    | (apply spec_mono (in_char_specifiers_spec _ _ _); intro r hr; simp_all [acceptsM, blockedM, tokOf]; done)
    | (apply spec_bind (in_char_specifiers_spec _ _ _); intro r hr; apply (spec_ok _).mpr;
       simp_all [acceptsM, blockedM, tokOf]; done)
    | (split <;> first
        | (apply (spec_ok _).mpr; simp_all [acceptsM, blockedM, tokOf]; done)
        | (apply spec_mono (in_char_specifiers_spec _ _ _); intro r hr; simp_all [acceptsM, blockedM, tokOf]; done)
        | (apply spec_bind (in_char_specifiers_spec _ _ _); intro r hr; apply (spec_ok _).mpr;
           simp_all [acceptsM, blockedM, tokOf]; done))

theorem toks_drop_cons (T : Slice adapted.PatternTokenAdapted) (i : Nat) (h : i < T.length) :
    toksOf (T.val.drop i) = tokOf (T.val[i]'(by scalar_tac)) :: toksOf (T.val.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons (by scalar_tac)]; simp only [toksOf, List.map_cons]

theorem cps_drop_cons (F : Slice U32) (k : Nat) (h : k < F.length) :
    (cps F).drop k = (F.val[k]'(by scalar_tac)).val :: (cps F).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; scalar_tac)]; simp [cps]

theorem mfM_nil (o : MatchOptions) (fs : Bool) (file : List Nat) :
    mfM o [] fs file = if file = [] then .Match else .SubPatternDoesntMatch := by
  rw [mfM]

theorem mfM_cons (o : MatchOptions) (t : MTok) (rest : List MTok) (fs : Bool) (file : List Nat) :
    mfM o (t :: rest) fs file =
      if isStarM t then
        (match mfM o rest fs file with
        | .SubPatternDoesntMatch => scanM o (decide (t = .anyRec)) rest fs file
        | m => m)
      else match file with
        | [] => .EntirePatternDoesntMatch
        | c :: file' => if acceptsM t c fs o then mfM o rest (decide (c = 47)) file' else .SubPatternDoesntMatch := by
  conv => lhs; unfold mfM

theorem scanM_nil (o : MatchOptions) (isRec : Bool) (rest : List MTok) (fs : Bool) :
    scanM o isRec rest fs [] = mfM o rest fs [] := by
  rw [scanM]

theorem scanM_cons (o : MatchOptions) (isRec : Bool) (rest : List MTok) (fs : Bool) (c : Nat) (file' : List Nat) :
    scanM o isRec rest fs (c :: file') =
      if fs && o.require_literal_leading_dot && decide (c = 46) then .SubPatternDoesntMatch
      else if isRec && !(decide (c = 47)) then scanM o isRec rest (decide (c = 47)) file'
      else if !isRec && o.require_literal_separator && decide (c = 47) then .SubPatternDoesntMatch
      else match mfM o rest (decide (c = 47)) file' with
        | .SubPatternDoesntMatch => scanM o isRec rest (decide (c = 47)) file'
        | m => m := by
  rw [scanM]

def MFClaim (T : Slice adapted.PatternTokenAdapted) (F : Slice U32) (o : MatchOptions) (fs : Bool) (fi i : Usize) : Prop :=
  adapted.matches_from_adapted T fs F fi i o ⦃ m => m = mfM o (toksOf (T.val.drop i.val)) fs ((cps F).drop fi.val) ⦄

def SCClaim (T : Slice adapted.PatternTokenAdapted) (F : Slice U32) (o : MatchOptions) (fs : Bool) (fi i : Usize) : Prop :=
  ∀ h : i.val < T.length,
  adapted.star_scan_adapted T fs F fi i o ⦃ m => m = scanM o (decide (tokOf (T.val[i.val]'(by scalar_tac)) = .anyRec))
    (toksOf (T.val.drop (i.val + 1))) fs ((cps F).drop fi.val) ⦄

theorem try_spec (T : Slice adapted.PatternTokenAdapted) (F : Slice U32) (o : MatchOptions) (b : Bool) (fi i : Usize)
    (hfi : fi.val < F.length) (hi : i.val < T.length)
    (hmf : ∀ fi' i' : Usize, fi'.val = fi.val + 1 → i'.val = i.val + 1 → MFClaim T F o b fi' i')
    (hsc : ∀ fi' : Usize, fi'.val = fi.val + 1 → SCClaim T F o b fi' i) :
    (do
      let i3 ← fi + 1#usize
      let i4 ← i + 1#usize
      let mr ← adapted.matches_from_adapted T b F i3 i4 o
      let b2 ← adapted.is_sub_pattern_doesnt_match_adapted mr
      if b2 then adapted.star_scan_adapted T b F i3 i o else Result.ok mr)
    ⦃ m => m = (match mfM o (toksOf (T.val.drop (i.val + 1))) b ((cps F).drop (fi.val + 1)) with
        | .SubPatternDoesntMatch => scanM o (decide (tokOf (T.val[i.val]'(by scalar_tac)) = .anyRec))
            (toksOf (T.val.drop (i.val + 1))) b ((cps F).drop (fi.val + 1))
        | m => m) ⦄ := by
  apply spec_bind (Usize.add_spec (by scalar_tac)); intro i3 hi3
  apply spec_bind (Usize.add_spec (by scalar_tac)); intro i4 hi4
  apply spec_bind (hmf i3 i4 (by rw [hi3, lit1]) (by rw [hi4, lit1])); intro mr hmr
  apply spec_bind (is_sub_spec mr); intro b2 hb2
  rw [lit1] at hi3 hi4
  rw [hi4, hi3] at hmr
  rw [← hmr]
  cases mr <;> simp only [isSubM] at hb2 <;> subst hb2 <;> simp only [↓reduceIte, Bool.false_eq_true]
  · apply (spec_ok _).mpr; rfl
  · apply spec_mono (hsc i3 hi3 hi); intro m hm; rw [hm, hi3]
  · apply (spec_ok _).mpr; rfl

theorem dot_iff (c : U32) : c = adapted.DOT ↔ c.val = 46 := by
  simp only [adapted.DOT]; constructor <;> intro e <;> scalar_tac

set_option maxHeartbeats 8000000 in
theorem matches_refine (T : Slice adapted.PatternTokenAdapted) (F : Slice U32) (o : MatchOptions) :
    ∀ n r, (∀ fs (fi i : Usize), F.length - fi.val = n → T.length - i.val = r → fi.val ≤ F.length →
        i.val ≤ T.length → MFClaim T F o fs fi i) ∧
      (∀ fs (fi i : Usize), F.length - fi.val = n → T.length - (i.val + 1) = r → fi.val ≤ F.length →
        SCClaim T F o fs fi i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ihr =>
  have MF : ∀ fs (fi i : Usize), F.length - fi.val = n → T.length - i.val = r → fi.val ≤ F.length →
      i.val ≤ T.length → MFClaim T F o fs fi i := by
    intro fs fi i hn hr hfi hi
    unfold MFClaim
    rw [adapted.matches_from_adapted]
    by_cases hend : i ≥ Slice.len T
    · rw [if_pos hend]
      have hd : T.val.drop i.val = [] := List.drop_eq_nil_of_le (by scalar_tac)
      rw [hd]
      simp only [toksOf, List.map_nil, mfM_nil]
      by_cases hf : fi ≥ Slice.len F
      · rw [if_pos hf]; apply (spec_ok _).mpr
        have : (cps F).drop fi.val = [] := List.drop_eq_nil_of_le (by simp; scalar_tac)
        simp [this]
      · rw [if_neg hf]; apply (spec_ok _).mpr
        have : (cps F).drop fi.val ≠ [] := by simp; scalar_tac
        simp [this]
    · rw [if_neg hend]
      have hil : i.val < T.length := by scalar_tac
      apply spec_bind (Slice.index_usize_spec T i hil); intro pta hpta
      apply spec_bind (is_star_spec pta); intro b hb
      rw [toks_drop_cons T i.val hil, mfM_cons, ← hpta]
      by_cases hs : b
      · rw [if_pos hs]
        have hs' : isStarM (tokOf pta) = true := by rw [← hb]; exact hs
        rw [if_pos hs']
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i2 hi2
        rw [lit1] at hi2
        apply spec_bind ((ihr (r - 1) (by omega)).1 fs fi i2 hn (by omega) hfi (by omega)); intro mr hmr
        rw [hi2] at hmr
        apply spec_bind (is_sub_spec mr); intro b1 hb1
        rw [← hmr]
        cases mr <;> simp only [isSubM] at hb1 <;> subst hb1 <;> simp only [↓reduceIte, Bool.false_eq_true]
        · apply (spec_ok _).mpr; rfl
        · apply spec_mono ((ihr (r - 1) (by omega)).2 fs fi i hn (by omega) hfi hil); intro m hm
          rw [hm, hpta]
        · apply (spec_ok _).mpr; rfl
      · rw [if_neg hs]
        have hs' : isStarM (tokOf pta) = false := by rw [← hb]; simpa using hs
        rw [if_neg (show ¬ (isStarM (tokOf pta) = true) by simp [hs'])]
        by_cases hf : fi ≥ Slice.len F
        · rw [if_pos hf]; apply (spec_ok _).mpr
          have : (cps F).drop fi.val = [] := List.drop_eq_nil_of_le (by simp; scalar_tac)
          simp [this]
        · rw [if_neg hf]
          have hfl : fi.val < F.length := by scalar_tac
          rw [cps_drop_cons F fi.val hfl]
          apply spec_bind (Slice.index_usize_spec F fi hfl); intro c hc
          rw [← hc]
          apply spec_bind (is_separator_spec c); intro bs hbs
          apply spec_bind (token_accepts_spec pta c fs o hs'); intro ba hba
          simp only
          rw [← hba]
          by_cases ha : ba
          · rw [if_pos ha, if_pos ha]
            apply spec_bind (Usize.add_spec (by scalar_tac)); intro i4 hi4
            apply spec_bind (Usize.add_spec (by scalar_tac)); intro i5 hi5
            rw [lit1] at hi4 hi5
            apply spec_mono ((ihn (n - 1) (by omega) (T.length - i5.val)).1 bs i4 i5 (by omega) rfl (by omega) (by omega))
            intro m hm
            rw [hm, hi4, hi5, hbs]
          · rw [if_neg ha, if_neg ha]
            apply (spec_ok _).mpr; rfl
  refine ⟨MF, ?_⟩
  intro fs fi i hn hr hfi
  unfold SCClaim
  intro hil
  rw [adapted.star_scan_adapted]
  by_cases hf : fi ≥ Slice.len F
  · rw [if_pos hf]
    have : (cps F).drop fi.val = [] := List.drop_eq_nil_of_le (by simp; scalar_tac)
    rw [this, scanM_nil]
    apply spec_bind (Usize.add_spec (by scalar_tac)); intro i2 hi2
    rw [lit1] at hi2
    apply spec_mono (MF fs fi i2 hn (by omega) hfi (by omega)); intro m hm
    rw [hm, hi2, this]
  · rw [if_neg hf]
    have hfl : fi.val < F.length := by scalar_tac
    rw [cps_drop_cons F fi.val hfl, scanM_cons]
    apply spec_bind (Slice.index_usize_spec F fi hfl); intro c hc
    rw [← hc]
    have hTRY : ∀ b : Bool,
        (do
          let i3 ← fi + 1#usize
          let i4 ← i + 1#usize
          let mr ← adapted.matches_from_adapted T b F i3 i4 o
          let b2 ← adapted.is_sub_pattern_doesnt_match_adapted mr
          if b2 then adapted.star_scan_adapted T b F i3 i o else Result.ok mr)
        ⦃ m => m = (match mfM o (toksOf (T.val.drop (i.val + 1))) b ((cps F).drop (fi.val + 1)) with
            | .SubPatternDoesntMatch => scanM o (decide (tokOf (T.val[i.val]'(by scalar_tac)) = .anyRec))
                (toksOf (T.val.drop (i.val + 1))) b ((cps F).drop (fi.val + 1))
            | m => m) ⦄ := by
      intro b
      apply try_spec T F o b fi i hfl hil
      · intro fi' i' h1 h2
        exact (ihn (n - 1) (by omega) (T.length - i'.val)).1 b fi' i' (by omega) rfl (by omega) (by omega)
      · intro fi' h1
        exact (ihn (n - 1) (by omega) (T.length - (i.val + 1))).2 b fi' i (by omega) rfl (by omega)
    have hSC : ∀ b : Bool, (do
          let i3 ← fi + 1#usize
          adapted.star_scan_adapted T b F i3 i o)
        ⦃ m => m = scanM o (decide (tokOf (T.val[i.val]'(by scalar_tac)) = .anyRec))
                (toksOf (T.val.drop (i.val + 1))) b ((cps F).drop (fi.val + 1)) ⦄ := by
      intro b
      apply spec_bind (Usize.add_spec (by scalar_tac)); intro i3 hi3
      rw [lit1] at hi3
      apply spec_mono ((ihn (n - 1) (by omega) (T.length - (i.val + 1))).2 b i3 i (by omega) rfl (by omega) hil); intro m hm
      rw [hm, hi3]
    generalize hR : decide (tokOf (T.val[i.val]'(by scalar_tac)) = .anyRec) = R at hTRY hSC ⊢
    have h46 : decide (c.val = 46) = decide (c = adapted.DOT) := by simp [dot_iff]
    rw [h46]
    -- the separator flag the code computes
    have hBLOCK :
        (do
          let b ← adapted.is_separator_adapted c
          let pta ← Slice.index_usize T i
          let b1 ← adapted.is_any_recursive_sequence_adapted pta
          if b1 then
            if b then
              if b1 then do
                let i3 ← fi + 1#usize
                let i4 ← i + 1#usize
                let mr ← adapted.matches_from_adapted T b F i3 i4 o
                let b2 ← adapted.is_sub_pattern_doesnt_match_adapted mr
                if b2 then adapted.star_scan_adapted T b F i3 i o else Result.ok mr
              else if o.require_literal_separator then
                if b then Result.ok MatchResult.SubPatternDoesntMatch else do
                  let i3 ← fi + 1#usize
                  let i4 ← i + 1#usize
                  let mr ← adapted.matches_from_adapted T b F i3 i4 o
                  let b2 ← adapted.is_sub_pattern_doesnt_match_adapted mr
                  if b2 then adapted.star_scan_adapted T b F i3 i o else Result.ok mr
              else do
                let i3 ← fi + 1#usize
                let i4 ← i + 1#usize
                let mr ← adapted.matches_from_adapted T b F i3 i4 o
                let b2 ← adapted.is_sub_pattern_doesnt_match_adapted mr
                if b2 then adapted.star_scan_adapted T b F i3 i o else Result.ok mr
            else do
              let i3 ← fi + 1#usize
              adapted.star_scan_adapted T b F i3 i o
          else
            if b1 then do
              let i3 ← fi + 1#usize
              let i4 ← i + 1#usize
              let mr ← adapted.matches_from_adapted T b F i3 i4 o
              let b2 ← adapted.is_sub_pattern_doesnt_match_adapted mr
              if b2 then adapted.star_scan_adapted T b F i3 i o else Result.ok mr
            else if o.require_literal_separator then
              if b then Result.ok MatchResult.SubPatternDoesntMatch else do
                let i3 ← fi + 1#usize
                let i4 ← i + 1#usize
                let mr ← adapted.matches_from_adapted T b F i3 i4 o
                let b2 ← adapted.is_sub_pattern_doesnt_match_adapted mr
                if b2 then adapted.star_scan_adapted T b F i3 i o else Result.ok mr
            else do
              let i3 ← fi + 1#usize
              let i4 ← i + 1#usize
              let mr ← adapted.matches_from_adapted T b F i3 i4 o
              let b2 ← adapted.is_sub_pattern_doesnt_match_adapted mr
              if b2 then adapted.star_scan_adapted T b F i3 i o else Result.ok mr)
        ⦃ m => m = (if R && !decide (c.val = 47) then
              scanM o R (toksOf (T.val.drop (i.val + 1))) (decide (c.val = 47)) ((cps F).drop (fi.val + 1))
            else if !R && o.require_literal_separator && decide (c.val = 47) then MatchResult.SubPatternDoesntMatch
            else match mfM o (toksOf (T.val.drop (i.val + 1))) (decide (c.val = 47)) ((cps F).drop (fi.val + 1)) with
              | .SubPatternDoesntMatch => scanM o R (toksOf (T.val.drop (i.val + 1))) (decide (c.val = 47)) ((cps F).drop (fi.val + 1))
              | m => m) ⦄ := by
      apply spec_bind (is_separator_spec c); intro b hb
      apply spec_bind (Slice.index_usize_spec T i hil); intro pta hpta
      apply spec_bind (is_any_rec_spec pta); intro b1 hb1
      rw [hpta, hR] at hb1
      rw [hb1, hb]
      cases R <;> cases h47 : decide (c.val = 47) <;> cases hrls : o.require_literal_separator <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.true_and,
          Bool.false_and, Bool.and_true, Bool.and_false, Bool.true_eq_false, Bool.and_self] <;>
        first
        | (apply (spec_ok _).mpr; rfl)
        | exact hTRY _
        | exact hSC _
    cases fs <;> cases hrld : o.require_literal_leading_dot <;> by_cases hdot : c = adapted.DOT <;>
      simp only [hdot, ↓reduceIte, Bool.false_eq_true, decide_true, decide_false, Bool.true_and,
        Bool.false_and, Bool.and_true, Bool.and_false] <;>
      first
      | (apply (spec_ok _).mpr; rfl)
      | exact hBLOCK
      | (rw [hdot] at hBLOCK; exact hBLOCK)

def isMatchM : MatchResult → Bool
  | .Match => true
  | _ => false

theorem matches_with_refine (T : Slice adapted.PatternTokenAdapted) (F : Slice U32) (o : MatchOptions) :
    adapted.matches_with_adapted T F o ⦃ b => b = isMatchM (mfM o (toksOf T.val) true (cps F)) ⦄ := by
  unfold adapted.matches_with_adapted
  have h := (matches_refine T F o F.length T.length).1 true 0#usize 0#usize (by simp) (by simp) (by simp) (by simp)
  unfold MFClaim at h
  apply spec_bind h; intro mr hmr
  simp only [List.drop_zero, usize_lit_val, UScalar.ofNatCore_val_eq] at hmr
  rw [← hmr]
  cases mr <;> simp [isMatchM]

end GlobProofs
