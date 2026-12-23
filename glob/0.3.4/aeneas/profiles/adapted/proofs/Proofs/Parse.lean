import Proofs.Model

/-! The adapted `Pattern::new` body equals the code-point parser model `pmodel`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP
open glob

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace GlobProofs

/-! ## Models of the parser helpers -/

/-- Release `parse_char_specifiers` on code points. -/
def pspecsM : List Nat → List MCS
  | a :: m :: b :: r => if m = 45 then .range a b :: pspecsM r else .single a :: pspecsM (m :: b :: r)
  | a :: r => .single a :: pspecsM r
  | [] => []

/-- First index `≥ k` holding `]`. -/
def firstClose (cs : List Nat) (k : Nat) : Option Nat :=
  if h : k < cs.length then (if cs[k] = 93 then some k else firstClose cs (k + 1)) else none
termination_by cs.length - k

/-- First index `≥ k` not holding `*`. -/
def starEnd (cs : List Nat) (k : Nat) : Nat :=
  if h : k < cs.length then (if cs[k] = 42 then starEnd cs (k + 1) else k) else k
termination_by cs.length - k

theorem starEnd_ge (cs : List Nat) (k : Nat) : k ≤ starEnd cs k := by
  induction k using starEnd.induct cs with
  | case1 k h hs ih => rw [starEnd]; simp [h, hs]; omega
  | case2 k h hs => rw [starEnd]; simp [h, hs]
  | case3 k h => rw [starEnd]; simp [h]

theorem starEnd_gt (cs : List Nat) (k : Nat) (h : k < cs.length) (hs : cs[k] = 42) : k < starEnd cs k := by
  rw [starEnd]; simp [h, hs]; have := starEnd_ge cs (k + 1); omega

theorem starEnd_le (cs : List Nat) (k : Nat) (hk : k ≤ cs.length) : starEnd cs k ≤ cs.length := by
  induction k using starEnd.induct cs with
  | case1 k h hs ih => rw [starEnd]; simp [h, hs]; exact ih (by omega)
  | case2 k h hs => rw [starEnd]; simp [h, hs]; omega
  | case3 k h => rw [starEnd]; simp [h]; omega

theorem firstClose_gt (cs : List Nat) (k j : Nat) (h : firstClose cs k = some j) : k ≤ j ∧ j < cs.length := by
  induction k using firstClose.induct cs with
  | case1 k hk hc => rw [firstClose] at h; simp [hk, hc] at h; omega
  | case2 k hk hc ih => rw [firstClose] at h; simp [hk, hc] at h; have := ih h; omega
  | case3 k hk => rw [firstClose] at h; simp [hk] at h

inductive StarAct where
  | err (pos : Nat) (kind : adapted.ErrorKindAdapted)
  | pushSeq (j : Nat)
  | pushRec (j : Nat)
  | skipRec (j : Nat)

/-- `chars[k]` is `/`. -/
def sepAt (cs : List Nat) (k : Nat) : Bool := decide (cs[k]? = some 47)

/-- `double_star_next_adapted` on code points. -/
def dblStarM (cs : List Nat) (old i : Nat) : Except (Nat × adapted.ErrorKindAdapted) Nat :=
  if i = 2 ∨ sepAt cs (i - 3) then
    if i < cs.length ∧ sepAt cs i then .ok (i + 1)
    else if i = cs.length then .ok i else .error (i, .RecursiveWildcards)
  else .error (old - 1, .RecursiveWildcards)

/-- `recursive_action_adapted` on the model tokens. -/
def recActM (toks : List MTok) (k : Nat) : StarAct :=
  if toks.length > 1 ∧ toks.getLast? = some .anyRec then .skipRec k else .pushRec k

/-- The `'*'` arm (`star_action_adapted`) on code points. -/
def starActionM (cs : List Nat) (i : Nat) (toks : List MTok) : StarAct :=
  let j := starEnd cs i
  if j - i > 2 then .err (i + 2) .Wildcards
  else if j - i = 2 then
    match dblStarM cs i j with
    | .error (p, k) => .err p k
    | .ok n => recActM toks n
  else .pushSeq j

theorem dblStarM_next (cs : List Nat) (old i n : Nat) (h : dblStarM cs old i = .ok n) (hi : i ≤ cs.length) :
    i ≤ n ∧ n ≤ cs.length := by
  unfold dblStarM at h; split_ifs at h <;> simp_all <;> omega

inductive BrAct where
  | invalid
  | except (a b n : Nat)
  | within (a b n : Nat)

/-- The `'['` arm (`bracket_adapted`) on code points. -/
def bracketM (cs : List Nat) (i : Nat) : BrAct :=
  if i + 4 ≤ cs.length ∧ cs[i + 1]? = some 33 then
    match firstClose cs (i + 3) with
    | some k => .except (i + 2) k (k + 1)
    | none => .invalid
  else if i + 3 ≤ cs.length ∧ cs[i + 1]? ≠ some 33 then
    match firstClose cs (i + 2) with
    | some k => .within (i + 1) k (k + 1)
    | none => .invalid
  else .invalid

def StarAct.nextOk (i len : Nat) : StarAct → Prop
  | .err _ _ => True
  | .pushSeq j => i < j ∧ j ≤ len
  | .pushRec j => i < j ∧ j ≤ len
  | .skipRec j => i < j ∧ j ≤ len

theorem starActionM_nextOk (cs : List Nat) (i : Nat) (toks : List MTok) (h : i < cs.length) (hs : cs[i] = 42) :
    (starActionM cs i toks).nextOk i cs.length := by
  have h1 := starEnd_gt cs i h hs
  have h2 := starEnd_le cs i (by omega)
  unfold starActionM
  simp only
  split_ifs with h3 h4
  · trivial
  · split
    · trivial
    · rename_i n hd
      have := dblStarM_next cs i _ n hd h2
      unfold recActM; split_ifs <;> (simp only [StarAct.nextOk]; omega)
  · simp only [StarAct.nextOk]; omega

theorem starActionM_next (cs : List Nat) (i : Nat) (toks : List MTok) (h : i < cs.length) (hs : cs[i] = 42) :
    (∀ j, starActionM cs i toks = .pushSeq j → i < j ∧ j ≤ cs.length) ∧
    (∀ j, starActionM cs i toks = .pushRec j → i < j ∧ j ≤ cs.length) ∧
    (∀ j, starActionM cs i toks = .skipRec j → i < j ∧ j ≤ cs.length) := by
  have := starActionM_nextOk cs i toks h hs
  refine ⟨?_, ?_, ?_⟩ <;> intro j hj <;> rw [hj] at this <;> exact this

theorem bracketM_next (cs : List Nat) (i : Nat) :
    (∀ a b n, bracketM cs i = .except a b n → a = i + 2 ∧ a ≤ b ∧ n = b + 1 ∧ b < cs.length) ∧
    (∀ a b n, bracketM cs i = .within a b n → a = i + 1 ∧ a ≤ b ∧ n = b + 1 ∧ b < cs.length) := by
  unfold bracketM
  refine ⟨?_, ?_⟩ <;> intro a b n hb <;> split_ifs at hb <;> split at hb <;> simp_all <;>
    (rename_i hk; have := firstClose_gt cs _ _ hk; omega)

abbrev PRes := Except (Nat × adapted.ErrorKindAdapted) (List MTok × Bool × Bool)

/-- Release `Pattern::new` loop on code points (state: tokens, `is_recursive`,
`has_metachars`, index). -/
def pmodel (cs : List Nat) (toks : List MTok) (isRec hm : Bool) (i : Nat) : PRes :=
  if h : i < cs.length then
    if cs[i] = 63 then pmodel cs (toks ++ [.anyChar]) isRec true (i + 1)
    else if hs : cs[i] = 42 then
      match ha : starActionM cs i toks with
      | .err p k => .error (p, k)
      | .pushSeq j =>
        have := ((starActionM_next cs i toks h hs).1 j ha).1
        pmodel cs (toks ++ [.anySeq]) isRec true j
      | .pushRec j =>
        have := ((starActionM_next cs i toks h hs).2.1 j ha).1
        pmodel cs (toks ++ [.anyRec]) true true j
      | .skipRec j =>
        have := ((starActionM_next cs i toks h hs).2.2 j ha).1
        pmodel cs toks isRec true j
    else if cs[i] = 91 then
      match hb : bracketM cs i with
      | .invalid => .error (i, .InvalidRange)
      | .except a b n =>
        have := (bracketM_next cs i).1 a b n hb
        pmodel cs (toks ++ [.except (pspecsM ((cs.drop a).take (b - a)))]) isRec true n
      | .within a b n =>
        have := (bracketM_next cs i).2 a b n hb
        pmodel cs (toks ++ [.within (pspecsM ((cs.drop a).take (b - a)))]) isRec true n
    else pmodel cs (toks ++ [.char cs[i]]) isRec hm (i + 1)
  else .ok (toks, isRec, hm)
termination_by cs.length - i

/-! ## Refinement of the helpers -/

@[simp] theorem cps_length (s : Slice U32) : (cps s).length = s.length := by simp [cps]

theorem cps_getElem (s : Slice U32) (k : Nat) (h : k < s.length) :
    (cps s)[k]'(by simp; exact h) = (s.val[k]'(by simpa using h)).val := by simp [cps]

theorem cps_getElem? (s : Slice U32) (k : Nat) (h : k < s.length) :
    (cps s)[k]? = some (s.val[k]'(by simpa using h)).val := by
  rw [List.getElem?_eq_getElem (by simp; exact h), cps_getElem s k h]

theorem firstClose_step (cs : List Nat) (k : Nat) (h : k < cs.length) (hc : cs[k] ≠ 93) :
    firstClose cs k = firstClose cs (k + 1) := by
  rw [firstClose]; simp [h, hc]

@[step] theorem position_close_spec (chars : Slice U32) (f : Usize) :
    adapted.position_close_adapted chars f ⦃ o => o.map (·.val) = (firstClose (cps chars) f.val).map (· - f.val) ⦄ := by
  unfold adapted.position_close_adapted adapted.position_close_adapted_loop
  apply loop.spec_decr_nat (fun k : Usize => chars.length + 1 - k.val)
    (fun k => f.val ≤ k.val ∧ firstClose (cps chars) f.val = firstClose (cps chars) k.val)
  · rintro k ⟨hfk, hinv⟩
    unfold adapted.position_close_adapted_loop.body
    step*
    · rw [hinv, firstClose]
      have hk : k.val < (cps chars).length := by simp; scalar_tac
      have hk' : k.val < chars.val.length := by scalar_tac
      have : (cps chars)[k.val] = 93 := by
        rw [cps_getElem chars k.val (by scalar_tac), ← i1_post, (‹i1 = adapted.RBRACKET› : i1 = adapted.RBRACKET)]; simp [adapted.RBRACKET]
      simp [hk, hk', this, i2_post]
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hinv, firstClose_step _ _ (by simp; scalar_tac), from2_post]
      rw [cps_getElem chars k.val (by scalar_tac)]
      intro h; apply ‹¬ _ = adapted.RBRACKET›; simp [adapted.RBRACKET]; scalar_tac
    · rw [hinv, firstClose]
      have : ¬ k.val < (cps chars).length := by simp; scalar_tac
      rw [dite_eq_right this]; rfl
  · exact ⟨le_refl _, rfl⟩

theorem starEnd_step (cs : List Nat) (k : Nat) (h : k < cs.length) (hc : cs[k] = 42) :
    starEnd cs k = starEnd cs (k + 1) := by
  rw [starEnd]; simp [h, hc]

theorem star_loop_spec (chars : Slice U32) (i : Usize) :
    adapted.star_action_adapted_loop chars i ⦃ j => j.val = starEnd (cps chars) i.val ⦄ := by
  unfold adapted.star_action_adapted_loop
  apply loop.spec_decr_nat (fun k : Usize => chars.length + 1 - k.val)
    (fun k => i.val ≤ k.val ∧ starEnd (cps chars) i.val = starEnd (cps chars) k.val)
  · rintro k ⟨hik, hinv⟩
    unfold adapted.star_action_adapted_loop.body
    step*
    · refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      rw [hinv, starEnd_step _ _ (by simp; scalar_tac), i3_post]
      rw [cps_getElem chars k.val (by scalar_tac), ← i2_post, (‹i2 = adapted.STAR› : i2 = adapted.STAR)]
      simp [adapted.STAR]
    · rw [hinv, starEnd]
      have hk : k.val < (cps chars).length := by simp; scalar_tac
      have : (cps chars)[k.val] ≠ 42 := by
        rw [cps_getElem chars k.val (by scalar_tac)]; intro h; apply ‹¬ _ = adapted.STAR›; simp [adapted.STAR]; scalar_tac
      simp [hk, this]
    · rw [hinv, starEnd]
      have : ¬ k.val < (cps chars).length := by simp; scalar_tac
      rw [dite_eq_right this]
  · exact ⟨le_refl _, rfl⟩

def actOf : adapted.StarActionAdapted → StarAct
  | .Error e => .err e.pos.val e.kind
  | .PushSequence j => .pushSeq j.val
  | .PushRecursive j => .pushRec j.val
  | .SkipRecursive j => .skipRec j.val

def brOf : adapted.BracketAdapted → BrAct
  | .Invalid => .invalid
  | .Except a b n => .except a.val b.val n.val
  | .Within a b n => .within a.val b.val n.val

@[simp] theorem usize_lit_val (n : Nat) (h) : (Usize.ofNat n h).val = n := by simp

theorem cps_getElem?' (s : Slice U32) (k : Nat) : (cps s)[k]? = (s.val[k]?).map (·.val) := by
  simp [cps]

theorem toksOf_getLast? (l : List adapted.PatternTokenAdapted) :
    (toksOf l).getLast? = l.getLast?.map tokOf := by simp [toksOf, List.getLast?_map]

theorem getLast?_eq_getElem' {α} (l : List α) (h : 0 < l.length) : l.getLast? = some (l[l.length - 1]) := by
  rw [List.getLast?_eq_getElem?]; simp [List.getElem?_eq_getElem (by omega : l.length - 1 < l.length)]

@[step] theorem is_any_rec_spec (t : adapted.PatternTokenAdapted) :
    adapted.is_any_recursive_sequence_adapted t ⦃ b => b = decide (tokOf t = .anyRec) ⦄ := by
  unfold adapted.is_any_recursive_sequence_adapted
  cases t <;> simp [tokOf]

theorem sepAt_cps (s : Slice U32) (k : Nat) (h : k < s.length) :
    sepAt (cps s) k = decide ((s.val[k]'(by scalar_tac)).val = 47) := by
  simp [sepAt, cps_getElem? s k h]

theorem sepAt_cps' (s : Slice U32) (k : Nat) :
    sepAt (cps s) k = if h : k < s.length then decide ((s.val[k]'(by scalar_tac)).val = 47) else false := by
  split
  · exact sepAt_cps s k ‹_›
  · have : s.val[k]? = none := List.getElem?_eq_none (by scalar_tac)
    simp [sepAt, cps, this]

def resD : core.result.Result Usize adapted.ErrorAdapted → Except (Nat × adapted.ErrorKindAdapted) Nat
  | .Ok n => .ok n.val
  | .Err e => .error (e.pos.val, e.kind)

def dblTail (cs : List Nat) (i : Nat) : Except (Nat × adapted.ErrorKindAdapted) Nat :=
  if i < cs.length ∧ sepAt cs i then .ok (i + 1)
  else if i = cs.length then .ok i else .error (i, .RecursiveWildcards)

theorem dbl_tail_spec (chars : Slice U32) (i : Usize) (hle : i.val ≤ chars.length) :
    (if i < Slice.len chars then do
        let i2 ← Slice.index_usize chars i
        let b ← adapted.is_separator_adapted i2
        if b then do
          let i3 ← i + 1#usize
          Result.ok (core.result.Result.Ok i3)
        else
          if i = Slice.len chars then Result.ok (core.result.Result.Ok i)
          else Result.ok (core.result.Result.Err ({ pos := i, kind := adapted.ErrorKindAdapted.RecursiveWildcards } : adapted.ErrorAdapted))
      else
        if i = Slice.len chars then Result.ok (core.result.Result.Ok i)
        else Result.ok (core.result.Result.Err ({ pos := i, kind := adapted.ErrorKindAdapted.RecursiveWildcards } : adapted.ErrorAdapted)))
    ⦃ r => resD r = dblTail (cps chars) i.val ⦄ := by
  unfold dblTail
  by_cases hlt : i < Slice.len chars
  · have hl : i.val < chars.length := by scalar_tac
    rw [if_pos hlt]
    apply spec_bind (Slice.index_usize_spec chars i hl); intro c hc
    apply spec_bind (is_separator_spec c); intro b hb
    have hs : sepAt (cps chars) i.val = decide (c.val = 47) := by rw [sepAt_cps _ _ hl, hc]
    by_cases hbt : b
    · rw [if_pos hbt]
      apply spec_bind (Usize.add_spec (by scalar_tac)); intro i3 hi3
      apply (spec_ok _).mpr
      have : c.val = 47 := by simpa [hbt] using hb.symm
      simp [resD, hi3, hl, hs, this]
    · rw [if_neg hbt]
      have h47 : ¬ c.val = 47 := by intro h; apply hbt; simp [hb, h]
      have hne : ¬ i = Slice.len chars := by intro h; rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      rw [if_neg hne]; apply (spec_ok _).mpr
      have : ¬ i.val = chars.val.length := by scalar_tac
      simp [resD, hs, h47, this]
  · rw [if_neg hlt]
    have hl : ¬ i.val < (cps chars).length := by simp; scalar_tac
    by_cases he : i = Slice.len chars
    · rw [if_pos he]; apply (spec_ok _).mpr
      have : i.val = (cps chars).length := by simp; rw [he]; simp [Slice.len_val]
      simp [resD, hl, this]
    · rw [if_neg he]; apply (spec_ok _).mpr
      have : ¬ i.val = chars.val.length := by
        intro h; apply he; scalar_tac
      have hl' : ¬ i.val < chars.val.length := by simpa using hl
      simp [resD, hl', this]

theorem double_star_spec (chars : Slice U32) (old i count : Usize) (hc : count.val = 2)
    (hi : i.val = old.val + 2) (hle : i.val ≤ chars.length) :
    adapted.double_star_next_adapted chars old i count ⦃ r => resD r = dblStarM (cps chars) old.val i.val ⦄ := by
  unfold adapted.double_star_next_adapted
  by_cases h2 : i = 2#usize
  · rw [if_pos h2]
    have hi2 : i.val = 2 := by rw [h2]; rfl
    have hm : dblStarM (cps chars) old.val i.val = dblTail (cps chars) i.val := by
      unfold dblStarM dblTail; simp [hi2]
    rw [hm]
    exact dbl_tail_spec chars i hle
  · rw [if_neg h2]
    have hi2 : i.val ≠ 2 := by intro h; apply h2; scalar_tac
    apply spec_bind (Usize.sub_spec (by scalar_tac)); intro i1 hi1
    apply spec_bind (Usize.sub_spec (by scalar_tac)); intro i2 hi2'
    have hk : i2.val = i.val - 3 := by scalar_tac
    have hkl : i2.val < chars.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec chars i2 hkl); intro c hcv
    apply spec_bind (is_separator_spec c); intro b hb
    have hs : sepAt (cps chars) (i.val - 3) = decide (c.val = 47) := by rw [← hk, sepAt_cps _ _ hkl, hcv]
    by_cases hbt : b
    · rw [if_pos hbt]
      have h47 : c.val = 47 := by simpa [hbt] using hb.symm
      have hm : dblStarM (cps chars) old.val i.val = dblTail (cps chars) i.val := by
        unfold dblStarM dblTail; simp [hs, h47]
      rw [hm]
      exact dbl_tail_spec chars i hle
    · rw [if_neg hbt]
      have h47 : ¬ c.val = 47 := by intro h; apply hbt; simp [hb, h]
      apply spec_bind (Usize.sub_spec (by scalar_tac)); intro i4 hi4
      apply (spec_ok _).mpr
      unfold dblStarM
      simp [hs, h47, hi2, resD, hi4]

theorem recursive_action_spec (tokens : Slice adapted.PatternTokenAdapted) (k : Usize) :
    adapted.recursive_action_adapted tokens k ⦃ a => actOf a = recActM (toksOf tokens.val) k.val ⦄ := by
  unfold adapted.recursive_action_adapted recActM
  have hlen : (toksOf tokens.val).length = tokens.length := by simp [toksOf]
  by_cases h1 : Slice.len tokens > 1#usize
  · rw [if_pos h1]
    have hl : 1 < tokens.length := by scalar_tac
    apply spec_bind (Usize.sub_spec (by scalar_tac)); intro i1 hi1
    have hi1l : i1.val < tokens.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec tokens i1 hi1l); intro pta hpta
    apply spec_bind (is_any_rec_spec pta); intro b hb
    have hlast : (toksOf tokens.val).getLast? = some (tokOf pta) := by
      rw [toksOf_getLast?, getLast?_eq_getElem' _ (by scalar_tac), hpta]
      have : i1.val = tokens.val.length - 1 := by scalar_tac
      simp [this]
    by_cases hb' : b
    · rw [if_pos hb']; apply (spec_ok _).mpr
      have : tokOf pta = .anyRec := by simpa [hb'] using hb.symm
      simp [actOf, hlen, hl, hlast, this]
    · rw [if_neg hb']; apply (spec_ok _).mpr
      have : tokOf pta ≠ .anyRec := by intro h; apply hb'; simp [hb, h]
      simp [actOf, hlen, hl, hlast, this]
  · rw [if_neg h1]; apply (spec_ok _).mpr
    have hl : ¬ 1 < tokens.length := by scalar_tac
    simp [actOf, hlen, hl]

theorem star_action_spec (chars : Slice U32) (i : Usize) (tokens : Slice adapted.PatternTokenAdapted)
    (hi : i.val < chars.length) :
    adapted.star_action_adapted chars i tokens ⦃ a => actOf a = starActionM (cps chars) i.val (toksOf tokens.val) ⦄ := by
  unfold adapted.star_action_adapted
  apply spec_bind (star_loop_spec chars i)
  intro j hj
  have hge := starEnd_ge (cps chars) i.val
  have hle := starEnd_le (cps chars) i.val (by simp; scalar_tac)
  simp only [cps_length] at hle
  rw [← hj] at hge hle
  unfold starActionM
  simp only [← hj]
  apply spec_bind (Usize.sub_spec (by scalar_tac)); intro i2 hi2
  by_cases h3 : i2 > 2#usize
  · rw [if_pos h3]
    apply spec_bind (Usize.add_spec (by scalar_tac)); intro i3 hi3
    apply (spec_ok _).mpr
    have : j.val - i.val > 2 := by scalar_tac
    simp [actOf, this, hi3]
  · rw [if_neg h3]
    have h3' : ¬ j.val - i.val > 2 := by scalar_tac
    by_cases h2 : i2 = 2#usize
    · rw [if_pos h2]
      have h2' : j.val - i.val = 2 := by scalar_tac
      apply spec_bind (double_star_spec chars i j i2 (by scalar_tac) (by scalar_tac) (by scalar_tac))
      intro r hr
      simp only [h3', h2', if_false, if_true]
      cases r with
      | Ok n =>
        simp only [resD] at hr
        rw [← hr]
        exact recursive_action_spec tokens n
      | Err e =>
        simp only [resD] at hr
        rw [← hr]
        apply (spec_ok _).mpr
        simp [actOf]
    · rw [if_neg h2]
      have h2' : ¬ j.val - i.val = 2 := by scalar_tac
      apply (spec_ok _).mpr
      simp [actOf, h3', h2']

theorem lit1 : (1#usize).val = 1 := by simp
theorem lit2 : (2#usize).val = 2 := by simp
theorem lit3 : (3#usize).val = 3 := by simp
theorem lit4 : (4#usize).val = 4 := by simp

theorem firstClose_of_pc (cs : List Nat) (f : Nat) (o : Option Usize)
    (h : o.map (·.val) = (firstClose cs f).map (· - f)) :
    firstClose cs f = o.map (fun r => f + r.val) := by
  cases hf : firstClose cs f with
  | none => rw [hf] at h; cases o <;> simp_all
  | some k =>
    have := (firstClose_gt cs f k hf).1
    rw [hf] at h
    cases o with
    | none => simp at h
    | some r => simp at h ⊢; omega

theorem bracket_spec (chars : Slice U32) (i : Usize) (hi : i.val < chars.length)
    (hmax : chars.length + 4 ≤ Usize.max) :
    adapted.bracket_adapted chars i ⦃ b => brOf b = bracketM (cps chars) i.val ⦄ := by
  unfold adapted.bracket_adapted bracketM
  have hlen : (cps chars).length = chars.length := cps_length chars
  apply spec_bind (Usize.add_spec (by scalar_tac)); intro i1 hi1
  by_cases h4 : i1 ≤ Slice.len chars
  · rw [if_pos h4]
    have h4' : i.val + 4 ≤ chars.length := by scalar_tac
    apply spec_bind (Usize.add_spec (by scalar_tac)); intro i3 hi3
    apply spec_bind (Slice.index_usize_spec chars i3 (by scalar_tac)); intro c hc
    have hcv : (cps chars)[i.val + 1]? = some c.val := by
      rw [cps_getElem? chars (i.val + 1) (by scalar_tac)]; simp [hc, hi3]
    by_cases hb : c = adapted.BANG
    · rw [if_pos hb]
      have hb' : c.val = 33 := by rw [hb]; simp [adapted.BANG]
      apply spec_bind (Usize.add_spec (by scalar_tac)); intro i5 hi5
      apply spec_bind (position_close_spec chars i5); intro o ho
      have hfc := firstClose_of_pc _ _ _ ho
      rw [hi5, lit3] at hfc
      simp only [hlen, h4', hcv, hb', true_and, if_true, hfc]
      cases o with
      | none => apply (spec_ok _).mpr; simp [brOf, hb']
      | some r =>
        simp only
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i7 hi7
        have hk := firstClose_gt (cps chars) _ _ hfc
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i8 hi8
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i9 hi9
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i10 hi10
        apply (spec_ok _).mpr
        simp only [brOf, Option.map_some, true_and, ne_eq, Option.some.injEq, hb', not_false_eq_true, ite_true, if_true]
        congr 1 <;> scalar_tac
    · rw [if_neg hb]
      have hb' : c.val ≠ 33 := by intro h; apply hb; simp [adapted.BANG]; scalar_tac
      apply spec_bind (Usize.add_spec (by scalar_tac)); intro i5 hi5
      have h3 : i5 ≤ Slice.len chars := by scalar_tac
      rw [if_pos h3]
      apply spec_bind (Slice.index_usize_spec chars i3 (by scalar_tac)); intro c2 hc2
      have hcc : c2 = c := by rw [hc, hc2]
      rw [hcc]
      have hne : (c != adapted.BANG) = true := by simp [hb]
      rw [if_pos hne]
      apply spec_bind (Usize.add_spec (by scalar_tac)); intro i8 hi8
      apply spec_bind (position_close_spec chars i8); intro o ho
      have hfc := firstClose_of_pc _ _ _ ho
      rw [hi8, lit2] at hfc
      have hnot : ¬ (i.val + 4 ≤ chars.length ∧ some c.val = some 33) := by simp [hb']
      simp only [hlen, hcv, hnot, if_false]
      have hc3 : i.val + 3 ≤ chars.length ∧ some c.val ≠ some 33 := ⟨by scalar_tac, by simp [hb']⟩
      simp only [hc3, if_true, and_self, hfc]
      cases o with
      | none => apply (spec_ok _).mpr; simp [brOf, hb']
      | some r =>
        simp only
        have hk := firstClose_gt (cps chars) _ _ hfc
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i10 hi10
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i11 hi11
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i12 hi12
        apply (spec_ok _).mpr
        simp only [brOf, Option.map_some, true_and, ne_eq, Option.some.injEq, hb', not_false_eq_true, ite_true, if_true]
        congr 1 <;> scalar_tac
  · rw [if_neg h4]
    have h4' : ¬ i.val + 4 ≤ chars.length := by scalar_tac
    simp only [hlen, h4', false_and, if_false]
    apply spec_bind (Usize.add_spec (by scalar_tac)); intro i3 hi3
    by_cases h3 : i3 ≤ Slice.len chars
    · rw [if_pos h3]
      have h3' : i.val + 3 ≤ chars.length := by scalar_tac
      apply spec_bind (Usize.add_spec (by scalar_tac)); intro i5 hi5
      apply spec_bind (Slice.index_usize_spec chars i5 (by scalar_tac)); intro c hc
      have hcv : (cps chars)[i.val + 1]? = some c.val := by
        rw [cps_getElem? chars (i.val + 1) (by scalar_tac)]; simp [hc, hi5]
      simp only [h3', hcv, true_and]
      by_cases hb : c = adapted.BANG
      · have hb' : c.val = 33 := by rw [hb]; simp [adapted.BANG]
        have hne : ¬ (c != adapted.BANG) = true := by simp [hb]
        rw [if_neg hne]; apply (spec_ok _).mpr
        simp [brOf, hb']
      · have hb' : c.val ≠ 33 := by intro h; apply hb; simp [adapted.BANG]; scalar_tac
        have hne : (c != adapted.BANG) = true := by simp [hb]
        rw [if_pos hne]
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i7 hi7
        apply spec_bind (position_close_spec chars i7); intro o ho
        have hfc := firstClose_of_pc _ _ _ ho
        rw [hi7, lit2] at hfc
        simp only [ne_eq, Option.some.injEq, hb', not_false_eq_true, if_true, hfc]
        cases o with
        | none => apply (spec_ok _).mpr; simp [brOf, hb']
        | some r =>
          simp only
          have hk := firstClose_gt (cps chars) _ _ hfc
          apply spec_bind (Usize.add_spec (by scalar_tac)); intro i9 hi9
          apply spec_bind (Usize.add_spec (by scalar_tac)); intro i10 hi10
          apply spec_bind (Usize.add_spec (by scalar_tac)); intro i11 hi11
          apply (spec_ok _).mpr
          simp only [brOf, Option.map_some, true_and, ne_eq, Option.some.injEq, hb', not_false_eq_true, ite_true, if_true]
          congr 1 <;> scalar_tac
    · rw [if_neg h3]
      have h3' : ¬ i.val + 3 ≤ chars.length := by scalar_tac
      apply (spec_ok _).mpr
      simp [brOf, h3']

theorem pspecsM_drop_range (l : List Nat) (i : Nat) (h : i + 3 ≤ l.length) (hd : l[i + 1] = 45) :
    pspecsM (l.drop i) = .range l[i] l[i + 2] :: pspecsM (l.drop (i + 3)) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega)]
  simp [pspecsM, hd]

theorem pspecsM_drop_single (l : List Nat) (i : Nat) (h : i < l.length) (hd : ¬ (i + 3 ≤ l.length ∧ l[i + 1]? = some 45)) :
    pspecsM (l.drop i) = .single l[i] :: pspecsM (l.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons h]
  by_cases h3 : i + 3 ≤ l.length
  · rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
    have : l[i + 1] ≠ 45 := by intro e; apply hd; simp [h3, List.getElem?_eq_getElem (by omega : i + 1 < l.length), e]
    simp [pspecsM, this]
  · cases hr : l.drop (i + 1) with
    | nil => simp [pspecsM]
    | cons a r =>
      cases r with
      | nil => simp [pspecsM]
      | cons b r2 =>
        have : (l.drop (i + 1)).length = l.length - (i + 1) := by simp
        rw [hr] at this; simp at this; omega

theorem parse_char_specifiers_spec (s : Slice U32) (hmax : s.length + 4 ≤ Usize.max) :
    adapted.parse_char_specifiers_adapted s ⦃ v => v.val.map csOf = pspecsM (cps s) ⦄ := by
  unfold adapted.parse_char_specifiers_adapted adapted.parse_char_specifiers_adapted_loop
  apply loop.spec_decr_nat (fun st : alloc.vec.Vec adapted.CharSpecifierAdapted × Usize => s.length + 1 - st.2.val)
    (fun st => st.2.val ≤ s.length ∧ st.1.val.length ≤ st.2.val ∧
      st.1.val.map csOf ++ pspecsM ((cps s).drop st.2.val) = pspecsM (cps s))
  · rintro ⟨v, i⟩ ⟨hle, hvl, hinv⟩
    simp only at hle hvl hinv
    unfold adapted.parse_char_specifiers_adapted_loop.body
    dsimp only
    by_cases hlt : i < Slice.len s
    · rw [if_pos hlt]
      have hi : i.val < s.length := by scalar_tac
      apply spec_bind (Usize.add_spec (by scalar_tac)); intro i2 hi2
      by_cases h3 : i2 ≤ Slice.len s
      · rw [if_pos h3]
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i4 hi4
        apply spec_bind (Slice.index_usize_spec s i4 (by scalar_tac)); intro d hd
        by_cases hdash : d = adapted.DASH
        · rw [if_pos hdash]
          apply spec_bind (Slice.index_usize_spec s i hi); intro a ha
          apply spec_bind (Usize.add_spec (by scalar_tac)); intro i7 hi7
          apply spec_bind (Slice.index_usize_spec s i7 (by scalar_tac)); intro b hb
          apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v1 hv1
          apply (spec_ok _).mpr
          refine ⟨⟨by scalar_tac, by simp [hv1]; scalar_tac, ?_⟩, by scalar_tac⟩
          rw [← hinv, hv1, pspecsM_drop_range (cps s) i.val (by simp; scalar_tac)]
          · simp [csOf, ha, hb, cps, hi2, hi7]
          · rw [cps_getElem s _ (by scalar_tac)]
            have : i4.val = i.val + 1 := by scalar_tac
            simp only [← this, ← hd, hdash, adapted.DASH]; rfl
        · rw [if_neg hdash]
          apply spec_bind (Slice.index_usize_spec s i hi); intro a ha
          apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v1 hv1
          apply (spec_ok _).mpr
          refine ⟨⟨by scalar_tac, by simp [hv1]; scalar_tac, ?_⟩, by scalar_tac⟩
          rw [← hinv, hv1, pspecsM_drop_single (cps s) i.val (by simp; scalar_tac)]
          · simp [csOf, ha, cps, hi4]
          · rw [cps_getElem? s _ (by scalar_tac)]
            have : i4.val = i.val + 1 := by scalar_tac
            simp only [← this, ← hd, Option.some.injEq, not_and]
            intro _ e; apply hdash; simp [adapted.DASH]; scalar_tac
      · rw [if_neg h3]
        apply spec_bind (Slice.index_usize_spec s i hi); intro a ha
        apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v1 hv1
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i5 hi5
        apply (spec_ok _).mpr
        refine ⟨⟨by scalar_tac, by simp [hv1]; scalar_tac, ?_⟩, by scalar_tac⟩
        rw [← hinv, hv1, pspecsM_drop_single (cps s) i.val (by simp; scalar_tac)]
        · simp [csOf, ha, cps, hi5]
        · simp only [cps_length, not_and]; intro h; exfalso; apply h3; scalar_tac
    · rw [if_neg hlt]
      apply (spec_ok _).mpr
      have : i.val = s.length := by scalar_tac
      rw [← hinv, this]
      simp [cps, pspecsM]
  · exact ⟨by scalar_tac, by simp, by simp⟩

def resOf : core.result.Result adapted.ParsedAdapted adapted.ErrorAdapted → PRes
  | .Ok p => .ok (toksOf p.tokens.val, p.is_recursive, p.has_metachars)
  | .Err e => .error (e.pos.val, e.kind)

theorem toksOf_append (l : List adapted.PatternTokenAdapted) (t : adapted.PatternTokenAdapted) :
    toksOf (l ++ [t]) = toksOf l ++ [tokOf t] := by simp [toksOf]

theorem pmodel_unfold (cs : List Nat) (toks : List MTok) (isRec hm : Bool) (i : Nat) (h : i < cs.length) :
    pmodel cs toks isRec hm i =
      if cs[i] = 63 then pmodel cs (toks ++ [.anyChar]) isRec true (i + 1)
      else if cs[i] = 42 then
        match starActionM cs i toks with
        | .err p k => .error (p, k)
        | .pushSeq j => pmodel cs (toks ++ [.anySeq]) isRec true j
        | .pushRec j => pmodel cs (toks ++ [.anyRec]) true true j
        | .skipRec j => pmodel cs toks isRec true j
      else if cs[i] = 91 then
        match bracketM cs i with
        | .invalid => .error (i, .InvalidRange)
        | .except a b n => pmodel cs (toks ++ [.except (pspecsM ((cs.drop a).take (b - a)))]) isRec true n
        | .within a b n => pmodel cs (toks ++ [.within (pspecsM ((cs.drop a).take (b - a)))]) isRec true n
      else pmodel cs (toks ++ [.char cs[i]]) isRec hm (i + 1) := by
  rw [pmodel]
  simp only [dif_pos h]
  split_ifs <;> (try rfl) <;> (split <;> simp_all)

theorem new_spec (chars : Slice U32) (hmax : chars.length + 4 ≤ Usize.max) :
    adapted.new_adapted chars ⦃ r => resOf r = pmodel (cps chars) [] false false 0 ⦄ := by
  unfold adapted.new_adapted adapted.new_adapted_loop
  have hlen : (cps chars).length = chars.length := cps_length chars
  apply loop.spec_decr_nat
    (fun st : alloc.vec.Vec adapted.PatternTokenAdapted × Bool × Bool × Usize => chars.length + 1 - st.2.2.2.val)
    (fun st => st.2.2.2.val ≤ chars.length ∧ st.1.val.length ≤ st.2.2.2.val ∧
      pmodel (cps chars) (toksOf st.1.val) st.2.1 st.2.2.1 st.2.2.2.val = pmodel (cps chars) [] false false 0)
  · rintro ⟨v, b, b1, i⟩ ⟨hle, hvl, hinv⟩
    simp only at hle hvl hinv
    unfold adapted.new_adapted_loop.body
    dsimp only
    by_cases hlt : i < Slice.len chars
    · rw [if_pos hlt]
      have hi : i.val < chars.length := by scalar_tac
      have hic : i.val < (cps chars).length := by rw [hlen]; exact hi
      rw [pmodel_unfold _ _ _ _ _ hic] at hinv
      apply spec_bind (Slice.index_usize_spec chars i hi); intro c hc
      have hcv : (cps chars)[i.val] = c.val := by rw [cps_getElem chars i.val hi, hc]
      rw [hcv] at hinv
      by_cases hq : c = adapted.QUESTION
      · rw [if_pos hq]
        have : c.val = 63 := by rw [hq]; simp [adapted.QUESTION]
        rw [if_pos this] at hinv
        apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v1 hv1
        apply spec_bind (Usize.add_spec (by scalar_tac)); intro i3 hi3
        apply (spec_ok _).mpr
        refine ⟨⟨by scalar_tac, by simp [hv1]; scalar_tac, ?_⟩, by scalar_tac⟩
        rw [← hinv, hv1, toksOf_append, hi3]; rfl
      · rw [if_neg hq]
        have hq' : ¬ c.val = 63 := by intro h; apply hq; simp [adapted.QUESTION]; scalar_tac
        rw [if_neg hq'] at hinv
        by_cases hs : c = adapted.STAR
        · rw [if_pos hs]
          have hs' : c.val = 42 := by rw [hs]; simp [adapted.STAR]
          rw [if_pos hs'] at hinv
          have hs'' : (cps chars)[i.val] = 42 := by rw [hcv, hs']
          have hnext := starActionM_nextOk (cps chars) i.val (toksOf v.val) hic hs''
          apply spec_bind (star_action_spec chars i (alloc.vec.Vec.deref v) hi); intro a ha
          have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
          rw [hdv] at ha
          rw [← ha] at hinv hnext
          cases a with
          | Error e =>
            apply (spec_ok _).mpr
            simp only [actOf] at hinv
            simp only [resOf]; exact hinv
          | PushSequence j =>
            simp only [actOf, StarAct.nextOk] at hinv hnext
            apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v1 hv1
            apply (spec_ok _).mpr
            refine ⟨⟨by scalar_tac, by simp [hv1]; scalar_tac, ?_⟩, by scalar_tac⟩
            rw [← hinv, hv1, toksOf_append]; rfl
          | PushRecursive j =>
            simp only [actOf, StarAct.nextOk] at hinv hnext
            apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v1 hv1
            apply (spec_ok _).mpr
            refine ⟨⟨by scalar_tac, by simp [hv1]; scalar_tac, ?_⟩, by scalar_tac⟩
            rw [← hinv, hv1, toksOf_append]; rfl
          | SkipRecursive j =>
            simp only [actOf, StarAct.nextOk] at hinv hnext
            apply (spec_ok _).mpr
            refine ⟨⟨by scalar_tac, by scalar_tac, ?_⟩, by scalar_tac⟩
            exact hinv
        · rw [if_neg hs]
          have hs' : ¬ c.val = 42 := by intro h; apply hs; simp [adapted.STAR]; scalar_tac
          rw [if_neg hs'] at hinv
          by_cases hl : c = adapted.LBRACKET
          · rw [if_pos hl]
            have hl' : c.val = 91 := by rw [hl]; simp [adapted.LBRACKET]
            rw [if_pos hl'] at hinv
            have hbn := bracketM_next (cps chars) i.val
            apply spec_bind (bracket_spec chars i hi hmax); intro br hbr
            rw [← hbr] at hinv hbn
            cases br with
            | Invalid =>
              apply (spec_ok _).mpr
              simp only [brOf] at hinv
              simp only [resOf]; exact hinv
            | Except a e n =>
              simp only [brOf] at hinv hbn
              obtain ⟨ha, hae, hn, hel⟩ := hbn.1 _ _ _ rfl
              unfold core.slice.index.Slice.index
              apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ chars
                (by scalar_tac) (by simp; scalar_tac))
              intro sl ⟨hsl, hsll⟩
              apply spec_bind (parse_char_specifiers_spec sl (by scalar_tac)); intro cs1 hcs1
              apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v2 hv2
              apply (spec_ok _).mpr
              refine ⟨⟨by scalar_tac, by simp [hv2]; scalar_tac, ?_⟩, by scalar_tac⟩
              rw [← hinv, hv2, toksOf_append]
              simp only [tokOf, hcs1]
              congr 3
              simp [cps, hsl, List.slice, List.map_drop, List.map_take]
            | Within a e n =>
              simp only [brOf] at hinv hbn
              obtain ⟨ha, hae, hn, hel⟩ := hbn.2 _ _ _ rfl
              unfold core.slice.index.Slice.index
              apply spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ chars
                (by scalar_tac) (by simp; scalar_tac))
              intro sl ⟨hsl, hsll⟩
              apply spec_bind (parse_char_specifiers_spec sl (by scalar_tac)); intro cs1 hcs1
              apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v2 hv2
              apply (spec_ok _).mpr
              refine ⟨⟨by scalar_tac, by simp [hv2]; scalar_tac, ?_⟩, by scalar_tac⟩
              rw [← hinv, hv2, toksOf_append]
              simp only [tokOf, hcs1]
              congr 3
              simp [cps, hsl, List.slice, List.map_drop, List.map_take]
          · rw [if_neg hl]
            have hl' : ¬ c.val = 91 := by intro h; apply hl; simp [adapted.LBRACKET]; scalar_tac
            rw [if_neg hl'] at hinv
            apply spec_bind (alloc.vec.Vec.push_spec v _ (by scalar_tac)); intro v1 hv1
            apply spec_bind (Usize.add_spec (by scalar_tac)); intro i3 hi3
            apply (spec_ok _).mpr
            refine ⟨⟨by scalar_tac, by simp [hv1]; scalar_tac, ?_⟩, by scalar_tac⟩
            rw [← hinv, hv1, toksOf_append, hi3]; rfl
    · rw [if_neg hlt]
      apply (spec_ok _).mpr
      have hge : ¬ i.val < (cps chars).length := by rw [hlen]; scalar_tac
      rw [pmodel, dif_neg hge] at hinv
      simp only [resOf]; exact hinv
  · exact ⟨by scalar_tac, by simp, rfl⟩

end GlobProofs