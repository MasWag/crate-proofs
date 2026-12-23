import Proofs.Parse

/-! The parser model `pmodel` agrees with the independent `GlobSpec.parseFrom`
at every index (`pmodel_spec`): same acceptance, same error position and kind,
and the release token stream is the compilation `compileFrom` of the spec tokens
(including the release's collapsing of `**` that directly follows `**`).
Also `escapeM` is `GlobSpec.escape`. -/

open Aeneas Aeneas.Std
open glob

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace GlobProofs

/-- Code points of a character list (`s.chars().map(|c| c as u32)`). -/
def cpOf (s : List Char) : List Nat := s.map Char.toNat

theorem char_eq_iff (c d : Char) : c = d ↔ c.toNat = d.toNat := by
  constructor
  · intro h; rw [h]
  · intro h; exact Char.ext (UInt32.toNat_inj.mp h)

theorem escapeM_cpOf (s : List Char) : escapeM (cpOf s) = cpOf (GlobSpec.escape s) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    simp only [cpOf, List.map_cons, escapeM, GlobSpec.escape] at ih ⊢
    have e1 : c = '?' ↔ c.toNat = 63 := char_eq_iff c '?'
    have e2 : c = '*' ↔ c.toNat = 42 := char_eq_iff c '*'
    have e3 : c = '[' ↔ c.toNat = 91 := char_eq_iff c '['
    have e4 : c = ']' ↔ c.toNat = 93 := char_eq_iff c ']'
    by_cases h : c.toNat = 63 ∨ c.toNat = 42 ∨ c.toNat = 91 ∨ c.toNat = 93
    · have h' : c = '?' ∨ c = '*' ∨ c = '[' ∨ c = ']' := by
        rw [e1, e2, e3, e4]; exact h
      rw [if_pos h, if_pos h', ih]; rfl
    · have h' : ¬ (c = '?' ∨ c = '*' ∨ c = '[' ∨ c = ']') := by
        rw [e1, e2, e3, e4]; exact h
      rw [if_neg h, if_neg h', ih]; rfl

def kindOf : GlobSpec.ErrKind → adapted.ErrorKindAdapted
  | .wildcards => .Wildcards
  | .recursiveWildcards => .RecursiveWildcards
  | .invalidRange => .InvalidRange

def itemOf : GlobSpec.SetItem → MCS
  | .single c => .single c.toNat
  | .range a b => .range a.toNat b.toNat

/-- Compilation of one spec token into the release token stream (state:
tokens, `is_recursive`, `has_metachars`), including the release's collapsing of
`**` that directly follows a `**` (when at least two tokens exist). -/
def stepTok (st : List MTok × Bool × Bool) : GlobSpec.Tok → List MTok × Bool × Bool
  | .lit c => (st.1 ++ [.char c.toNat], st.2.1, st.2.2)
  | .any => (st.1 ++ [.anyChar], st.2.1, true)
  | .star => (st.1 ++ [.anySeq], st.2.1, true)
  | .within items => (st.1 ++ [.within (items.map itemOf)], st.2.1, true)
  | .except items => (st.1 ++ [.except (items.map itemOf)], st.2.1, true)
  | .recDir => match recActM st.1 0 with
    | .skipRec _ => (st.1, st.2.1, true)
    | _ => (st.1 ++ [.anyRec], true, true)
  | .recAll => match recActM st.1 0 with
    | .skipRec _ => (st.1, st.2.1, true)
    | _ => (st.1 ++ [.anyRec], true, true)

def compileFrom (st : List MTok × Bool × Bool) (S : List GlobSpec.Tok) : List MTok × Bool × Bool :=
  S.foldl stepTok st

/-- The release token stream of an accepted pattern. -/
def compile (S : List GlobSpec.Tok) : List MTok × Bool × Bool := compileFrom ([], false, false) S

def specRes (st : List MTok × Bool × Bool) : Except (Nat × GlobSpec.ErrKind) (List GlobSpec.Tok) → PRes
  | .error (p, k) => .error (p, kindOf k)
  | .ok S => .ok (compileFrom st S)

theorem specRes_cons (st : List MTok × Bool × Bool) (t : GlobSpec.Tok) (e : Except (Nat × GlobSpec.ErrKind) (List GlobSpec.Tok)) :
    specRes st ((t :: ·) <$> e) = specRes (stepTok st t) e := by
  cases e <;> rfl

/-- Component-start context of index `i` of the pattern. -/
def cst (p : List Char) (i : Nat) : Bool := decide (i = 0 ∨ p[i - 1]? = some '/')

theorem cpOf_length (p : List Char) : (cpOf p).length = p.length := by simp [cpOf]

theorem cpOf_getElem (p : List Char) (i : Nat) (h : i < (cpOf p).length) :
    (cpOf p)[i] = (p[i]'(by simpa [cpOf] using h)).toNat := by simp [cpOf]

theorem cpOf_getElem? (p : List Char) (i : Nat) : (cpOf p)[i]? = p[i]?.map Char.toNat := by simp [cpOf]

theorem sepAt_cpOf (p : List Char) (i : Nat) : sepAt (cpOf p) i = decide (p[i]? = some '/') := by
  simp only [sepAt, cpOf_getElem?]
  cases h : p[i]? with
  | none => simp
  | some c => simp [char_eq_iff c '/']

/-! ### Bracket bodies -/

theorem setItems_cons_ne (a m : Char) (rest : List Char) (h : m ≠ '-') :
    GlobSpec.setItems (a :: m :: rest) = .single a :: GlobSpec.setItems (m :: rest) := by
  conv => lhs; rw [GlobSpec.setItems.eq_def]
  split
  · rename_i h1; simp at h1; exact absurd h1.2.1 h
  · rename_i h1 h2; simp at h2; obtain ⟨rfl, rfl⟩ := h2; rfl
  · simp at *

theorem pspecsM_cpOf : ∀ (body : List Char), pspecsM (cpOf body) = (GlobSpec.setItems body).map itemOf
  | [] => by simp [cpOf, pspecsM, GlobSpec.setItems]
  | [a] => by simp [cpOf, pspecsM, GlobSpec.setItems, itemOf]
  | [a, m] => by simp [cpOf, pspecsM, GlobSpec.setItems, itemOf]
  | a :: m :: b :: r => by
    by_cases hm : m = '-'
    · subst hm
      have := pspecsM_cpOf r
      simp only [cpOf, List.map_cons] at this ⊢
      simp [pspecsM, GlobSpec.setItems, itemOf, this]
    · have hm' : m.toNat ≠ 45 := by intro h; apply hm; exact (char_eq_iff m '-').mpr h
      have := pspecsM_cpOf (m :: b :: r)
      simp only [cpOf, List.map_cons] at this ⊢
      rw [pspecsM, if_neg hm', this, setItems_cons_ne a m (b :: r) hm]
      simp [itemOf]

theorem splitClose_cons_ne (c : Char) (r : List Char) (h : c ≠ ']') :
    GlobSpec.splitClose (c :: r) = (GlobSpec.splitClose r).map fun q => (c :: q.1, q.2) := by
  rw [GlobSpec.splitClose.eq_def (c :: r)]
  split
  · rename_i h1; simp at h1
  · rename_i h1; simp at h1; exact absurd h1.1 h
  · rename_i h1 h2 h3; simp at h3; obtain ⟨rfl, rfl⟩ := h3; rfl

def CloseRel (p : List Char) (k : Nat) : Option (List Char × List Char) → Option Nat → Prop
  | none, none => True
  | some (body, rest), some m => m = k + body.length ∧ body = (p.drop k).take body.length ∧
      rest = p.drop (k + body.length + 1)
  | _, _ => False

theorem firstClose_splitClose (p : List Char) : ∀ n k, p.length - k = n →
    CloseRel p k (GlobSpec.splitClose (p.drop k)) (firstClose (cpOf p) k) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h1 : p.drop k = [] := List.drop_eq_nil_of_le (by omega)
    have h2 : ¬ k < (cpOf p).length := by rw [cpOf_length]; omega
    rw [h1, firstClose, dif_neg h2]; simp [GlobSpec.splitClose, CloseRel]
  | succ n ih =>
    intro k hk
    have hk' : k < p.length := by omega
    have hkc : k < (cpOf p).length := by rw [cpOf_length]; exact hk'
    rw [List.drop_eq_getElem_cons hk', firstClose, dif_pos hkc, cpOf_getElem]
    by_cases hc : p[k] = ']'
    · have : p[k].toNat = 93 := by rw [hc]; rfl
      rw [if_pos this, hc]
      simp [GlobSpec.splitClose, CloseRel, List.drop_drop]
    · have : p[k].toNat ≠ 93 := by intro h; apply hc; exact (char_eq_iff _ _).mpr h
      rw [if_neg this]
      have hsc := splitClose_cons_ne p[k] (p.drop (k + 1)) hc
      rw [hsc]
      have := ih (k + 1) (by omega)
      revert this
      cases GlobSpec.splitClose (p.drop (k + 1)) <;> cases firstClose (cpOf p) (k + 1) <;>
        simp [CloseRel]
      rename_i q m
      intro h1 h2 h3
      refine ⟨by omega, ?_, ?_⟩
      · rw [List.drop_eq_getElem_cons hk', List.take_succ_cons, ← h2]
      · rw [h3]; congr 1; omega

/-! ### Equations of the spec parser -/

open GlobSpec in
theorem pf_nil (pos : Nat) (cs : Bool) : parseFrom pos cs [] = .ok [] := by rw [parseFrom]

open GlobSpec in
theorem pf_q (pos : Nat) (cs : Bool) (r : List Char) :
    parseFrom pos cs ('?' :: r) = (Tok.any :: ·) <$> parseFrom (pos + 1) false r := by rw [parseFrom]

open GlobSpec in
theorem pf_s3 (pos : Nat) (cs : Bool) (r : List Char) :
    parseFrom pos cs ('*' :: '*' :: '*' :: r) = .error (pos + 2, .wildcards) := by rw [parseFrom]

open GlobSpec in
theorem pf_s2nil (pos : Nat) (cs : Bool) :
    parseFrom pos cs ['*', '*'] = if cs then .ok [Tok.recAll] else .error (pos - 1, .recursiveWildcards) := by
  rw [parseFrom]

open GlobSpec in
theorem pf_s2slash (pos : Nat) (cs : Bool) (r : List Char) :
    parseFrom pos cs ('*' :: '*' :: '/' :: r) =
      if cs then (Tok.recDir :: ·) <$> parseFrom (pos + 3) true r else .error (pos - 1, .recursiveWildcards) := by
  rw [parseFrom]

open GlobSpec in
theorem pf_s2other (pos : Nat) (cs : Bool) (d : Char) (r : List Char) (h1 : d ≠ '*') (h2 : d ≠ '/') :
    parseFrom pos cs ('*' :: '*' :: d :: r) =
      if cs then .error (pos + 2, .recursiveWildcards) else .error (pos - 1, .recursiveWildcards) := by
  rw [parseFrom.eq_def]; simp [h1, h2]

open GlobSpec in
theorem pf_s1 (pos : Nat) (cs : Bool) (r : List Char) (h : r.head? ≠ some '*') :
    parseFrom pos cs ('*' :: r) = (Tok.star :: ·) <$> parseFrom (pos + 1) false r := by
  rw [parseFrom.eq_def]
  cases r with
  | nil => simp
  | cons d r => simp at h; simp [h]

open GlobSpec in
theorem pf_lit (pos : Nat) (cs : Bool) (c : Char) (r : List Char) (h1 : c ≠ '?') (h2 : c ≠ '*') (h3 : c ≠ '[') :
    parseFrom pos cs (c :: r) = (Tok.lit c :: ·) <$> parseFrom (pos + 1) (c == '/') r := by
  rw [parseFrom.eq_def]; simp [h1, h2, h3]

open GlobSpec in
theorem pf_br (pos : Nat) (cs : Bool) (r : List Char) :
    parseFrom pos cs ('[' :: r) = match bracket r with
      | none => .error (pos, .invalidRange)
      | some (neg, body, rest) =>
        ((if neg then Tok.except (setItems body) else Tok.within (setItems body)) :: ·) <$>
          parseFrom (pos + 1 + (r.length - rest.length)) false rest := by
  rw [parseFrom]
  split <;> rename_i h <;> simp [h]

/-! ### starEnd on code points of a pattern -/

theorem drop_cons_getElem (p : List Char) (i : Nat) (c : Char) (r : List Char) (h : p.drop i = c :: r) :
    ∃ hi : i < p.length, p[i] = c ∧ p.drop (i + 1) = r := by
  have hi : i < p.length := by
    by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
  rw [List.drop_eq_getElem_cons hi] at h
  injection h with h1 h2
  exact ⟨hi, h1, h2⟩

theorem starEnd_cpOf_star (p : List Char) (i : Nat) (r : List Char) (h : p.drop i = '*' :: r) :
    starEnd (cpOf p) i = starEnd (cpOf p) (i + 1) := by
  obtain ⟨hi, hc, _⟩ := drop_cons_getElem p i _ _ h
  apply starEnd_step _ _ (by rw [cpOf_length]; exact hi)
  rw [cpOf_getElem, hc]; rfl

theorem starEnd_cpOf_stop (p : List Char) (i : Nat) (h : (p.drop i).head? ≠ some '*') :
    starEnd (cpOf p) i = i := by
  rw [starEnd]
  split
  · rename_i hi
    have hi' : i < p.length := by rw [cpOf_length] at hi; exact hi
    have : p[i] ≠ '*' := by
      intro e; apply h; rw [List.drop_eq_getElem_cons hi', e]; rfl
    have : (cpOf p)[i] ≠ 42 := by rw [cpOf_getElem]; intro e; exact this ((char_eq_iff _ _).mpr e)
    simp [this]
  · rfl

theorem cst_succ (p : List Char) (i : Nat) (hi : i < p.length) :
    cst p (i + 1) = decide (p[i] = '/') := by
  simp [cst, List.getElem?_eq_getElem hi]

theorem cpOf_getElem_of_drop (p : List Char) (i : Nat) (c : Char) (r : List Char) (h : p.drop i = c :: r) :
    (cpOf p)[i]? = some c.toNat := by
  obtain ⟨hi, hc, _⟩ := drop_cons_getElem p i c r h
  rw [cpOf_getElem?, List.getElem?_eq_getElem hi, hc]; rfl

theorem starActionM_s3 (p : List Char) (i : Nat) (r : List Char) (toks : List MTok)
    (h : p.drop i = '*' :: '*' :: '*' :: r) :
    starActionM (cpOf p) i toks = .err (i + 2) .Wildcards := by
  have h1 : p.drop (i + 1) = '*' :: '*' :: r := by
    have := (drop_cons_getElem p i _ _ h).2.2; exact this
  have h2 : p.drop (i + 2) = '*' :: r := (drop_cons_getElem p (i + 1) _ _ h1).2.2
  have e1 := starEnd_cpOf_star p i _ h
  have e2 := starEnd_cpOf_star p (i + 1) _ h1
  have e3 := starEnd_cpOf_star p (i + 2) _ h2
  have g := starEnd_ge (cpOf p) (i + 3)
  have e : starEnd (cpOf p) i = starEnd (cpOf p) (i + 3) := by
    rw [e1, e2, show i + 1 + 1 = i + 2 by omega, e3]
  unfold starActionM
  simp only
  rw [if_pos (by omega)]

theorem starActionM_s2 (p : List Char) (i : Nat) (r : List Char) (toks : List MTok)
    (h : p.drop i = '*' :: '*' :: r) (hr : r.head? ≠ some '*') :
    starActionM (cpOf p) i toks = match dblStarM (cpOf p) i (i + 2) with
      | .error (q, k) => .err q k
      | .ok n => recActM toks n := by
  have h1 : p.drop (i + 1) = '*' :: r := (drop_cons_getElem p i _ _ h).2.2
  have h2 : p.drop (i + 2) = r := (drop_cons_getElem p (i + 1) _ _ h1).2.2
  have e1 := starEnd_cpOf_star p i _ h
  have e2 := starEnd_cpOf_star p (i + 1) _ h1
  have e3 := starEnd_cpOf_stop p (i + 2) (by rw [h2]; exact hr)
  unfold starActionM
  simp only
  rw [e1, e2, show i + 1 + 1 = i + 2 by omega, e3, if_neg (by omega), if_pos (by omega)]
  cases dblStarM (cpOf p) i (i + 2) <;> rfl

theorem starActionM_s1 (p : List Char) (i : Nat) (r : List Char) (toks : List MTok)
    (h : p.drop i = '*' :: r) (hr : r.head? ≠ some '*') :
    starActionM (cpOf p) i toks = .pushSeq (i + 1) := by
  have h1 : p.drop (i + 1) = r := (drop_cons_getElem p i _ _ h).2.2
  have e1 := starEnd_cpOf_star p i _ h
  have e2 := starEnd_cpOf_stop p (i + 1) (by rw [h1]; exact hr)
  unfold starActionM
  simp only
  rw [e1, e2, if_neg (by omega), if_neg (by omega)]

theorem dbl_cond (p : List Char) (i : Nat) :
    (i + 2 = 2 ∨ sepAt (cpOf p) (i + 2 - 3) = true) ↔ cst p i = true := by
  rw [sepAt_cpOf]
  simp only [cst, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · left; omega
    · by_cases hi : i = 0
      · left; exact hi
      · right; have : i + 2 - 3 = i - 1 := by omega
        rw [this] at h; exact h
  · rintro (h | h)
    · left; omega
    · by_cases hi : i = 0
      · left; omega
      · right; have : i + 2 - 3 = i - 1 := by omega
        rw [this]; exact h

theorem recActM_ctor (toks : List MTok) (k : Nat) :
    (recActM toks k = .skipRec k ∧ recActM toks 0 = .skipRec 0) ∨
    (recActM toks k = .pushRec k ∧ recActM toks 0 = .pushRec 0) := by
  unfold recActM; split <;> simp

theorem pmodel_end (cs : List Nat) (toks : List MTok) (isRec hm : Bool) (i : Nat) (h : ¬ i < cs.length) :
    pmodel cs toks isRec hm i = .ok (toks, isRec, hm) := by
  rw [pmodel, dif_neg h]

theorem cst_after (p : List Char) (i : Nat) (c : Char) (r : List Char) (h : p.drop i = c :: r) :
    cst p (i + 1) = decide (c = '/') := by
  obtain ⟨hi, hc, _⟩ := drop_cons_getElem p i c r h
  rw [cst_succ p i hi, hc]

theorem recAct_step (p : List Char) (toks : List MTok) (isRec : Bool) (k : Nat) (hk : k ≤ p.length)
    (rest : Except (Nat × GlobSpec.ErrKind) (List GlobSpec.Tok))
    (IHk : ∀ toks isRec hm, pmodel (cpOf p) toks isRec hm k = specRes (toks, isRec, hm) rest)
    (t : GlobSpec.Tok) (ht : t = .recDir ∨ t = .recAll) :
    (match recActM toks k with
      | .err q e => (.error (q, e) : PRes)
      | .pushSeq j => pmodel (cpOf p) (toks ++ [.anySeq]) isRec true j
      | .pushRec j => pmodel (cpOf p) (toks ++ [.anyRec]) true true j
      | .skipRec j => pmodel (cpOf p) toks isRec true j) = specRes (stepTok (toks, isRec, true) t) rest := by
  rcases recActM_ctor toks k with ⟨h1, h0⟩ | ⟨h1, h0⟩ <;> rw [h1] <;> simp only <;> rw [IHk] <;>
    rcases ht with rfl | rfl <;> simp [stepTok, h0]

theorem firstClose_char (cs : List Nat) (k m : Nat) (h : firstClose cs k = some m) : cs[m]? = some 93 := by
  induction k using firstClose.induct cs with
  | case1 k hk hc => rw [firstClose] at h; simp [hk, hc] at h; subst h; simp [List.getElem?_eq_getElem hk, hc]
  | case2 k hk hc ih => rw [firstClose] at h; simp [hk, hc] at h; exact ih h
  | case3 k hk => rw [firstClose] at h; simp [hk] at h

theorem bracketM_short (cs : List Nat) (i : Nat) (h : ¬ i + 3 ≤ cs.length) : bracketM cs i = .invalid := by
  unfold bracketM; rw [if_neg (by omega), if_neg (by omega)]

/-- One accepted bracket: model and spec agree given the shared continuation. -/
theorem bracket_ok (p : List Char) (k : Nat) (c2 : Char) (r2 body rest : List Char) (m : Nat)
    (hdrop : p.drop k = c2 :: r2) (hf : firstClose (cpOf p) (k + 1) = some m)
    (hrel : CloseRel p (k + 1) (some (body, rest)) (some m)) (hr2 : p.drop (k + 1) = r2) :
    ((cpOf p).drop k).take (m - k) = cpOf (c2 :: body) ∧ m + 1 ≤ p.length ∧ rest = p.drop (m + 1) := by
  simp only [CloseRel] at hrel
  obtain ⟨hm, hb, hrest⟩ := hrel
  have hlt := (firstClose_gt _ _ _ hf).2
  rw [cpOf_length] at hlt
  refine ⟨?_, by omega, by rw [hrest, hm]⟩
  rw [show m - k = body.length + 1 by omega]
  simp only [cpOf, ← List.map_drop, ← List.map_take, hdrop, List.take_succ_cons]
  rw [hr2] at hb
  rw [← hb]

theorem cst_after_close (p : List Char) (m : Nat) (hm : m < p.length) (h : (cpOf p)[m]? = some 93) :
    cst p (m + 1) = false := by
  rw [cst_succ p m hm]
  rw [cpOf_getElem?, List.getElem?_eq_getElem hm] at h
  simp at h
  have : p[m] = ']' := (char_eq_iff _ _).mpr h
  simp [this]

/-- Shared conclusion for an accepted bracket at `i` with body starting at `k`. -/
theorem bracket_case (p : List Char) (i k : Nat) (neg : Bool) (c2 : Char) (r2 body rest : List Char) (m : Nat)
    (toks : List MTok) (isRec hm : Bool)
    (hdrop : p.drop k = c2 :: r2) (hf : firstClose (cpOf p) (k + 1) = some m)
    (hrel : CloseRel p (k + 1) (some (body, rest)) (some m)) (hr2 : p.drop (k + 1) = r2)
    (hik : k ≤ i + 2) (hki : i < k)
    (IH : ∀ j, i < j → j ≤ p.length → ∀ toks isRec hm, pmodel (cpOf p) toks isRec hm j =
      specRes (toks, isRec, hm) (GlobSpec.parseFrom j (cst p j) (p.drop j)))
    (rlen : Nat) (hrlen : rlen = p.length - (i + 1)) :
    pmodel (cpOf p) (toks ++ [(if neg then MTok.except else MTok.within)
        (pspecsM (List.take (m - k) (List.drop k (cpOf p))))]) isRec true (m + 1) =
      specRes (toks, isRec, hm)
        (((if neg then GlobSpec.Tok.except (GlobSpec.setItems (c2 :: body)) else GlobSpec.Tok.within (GlobSpec.setItems (c2 :: body))) :: ·) <$>
          GlobSpec.parseFrom (i + 1 + (rlen - rest.length)) false rest) := by
  obtain ⟨h1, h2, h3⟩ := bracket_ok p k c2 r2 body rest m hdrop hf hrel hr2
  have hmk := (firstClose_gt _ _ _ hf).1
  rw [h1, pspecsM_cpOf, specRes_cons, h3,
    show i + 1 + (rlen - (p.drop (m + 1)).length) = m + 1 by simp; omega,
    IH (m + 1) (by omega) h2, cst_after_close p m (by omega) (firstClose_char _ _ _ hf)]
  cases neg <;> rfl

theorem toNat_ne (c d : Char) (h : c ≠ d) : c.toNat ≠ d.toNat := fun e => h ((char_eq_iff c d).mpr e)

set_option maxHeartbeats 4000000 in
/-- The parser model equals the independent spec parser `GlobSpec.parseFrom`
(acceptance, error position and kind, and token compilation), at every index. -/
theorem pmodel_spec (p : List Char) : ∀ n i, p.length - i = n → i ≤ p.length →
    ∀ toks isRec hm, pmodel (cpOf p) toks isRec hm i =
      specRes (toks, isRec, hm) (GlobSpec.parseFrom i (cst p i) (p.drop i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hn hle toks isRec hm
  have IH : ∀ j, i < j → j ≤ p.length → ∀ toks isRec hm, pmodel (cpOf p) toks isRec hm j =
      specRes (toks, isRec, hm) (GlobSpec.parseFrom j (cst p j) (p.drop j)) :=
    fun j h1 h2 => ih (p.length - j) (by omega) j rfl h2
  by_cases hi : i < p.length
  swap
  · rw [pmodel_end _ _ _ _ _ (by rw [cpOf_length]; omega), List.drop_eq_nil_of_le (by omega), pf_nil]; rfl
  have hic : i < (cpOf p).length := by rw [cpOf_length]; exact hi
  obtain ⟨c, r, hcr⟩ : ∃ c r, p.drop i = c :: r := ⟨_, _, List.drop_eq_getElem_cons hi⟩
  obtain ⟨_, hc, hr⟩ := drop_cons_getElem p i c r hcr
  rw [pmodel_unfold _ _ _ _ _ hic, cpOf_getElem]
  simp only [hc]
  rw [hcr]
  have hcst := cst_after p i c r hcr
  by_cases hq : c = '?'
  · subst hq
    rw [if_pos (show '?'.toNat = 63 from rfl), pf_q, specRes_cons, IH (i + 1) (by omega) (by omega), hcst, hr]; rfl
  rw [if_neg (show c.toNat ≠ 63 from toNat_ne _ _ hq)]
  by_cases hs : c = '*'
  · subst hs
    rw [if_pos (show '*'.toNat = 42 from rfl)]
    have hplen : i + 1 + r.length = p.length := by
      have := congrArg List.length hr; simp at this; omega
    rcases r with _ | ⟨d, r2⟩
    · rw [starActionM_s1 p i [] toks hcr (by simp), pf_s1 _ _ _ (by simp), specRes_cons]
      try simp only
      rw [IH (i + 1) (by omega) (by omega), hcst, hr]; rfl
    by_cases hd : d = '*'
    swap
    · rw [starActionM_s1 p i _ toks hcr (by simp [hd]), pf_s1 _ _ _ (by simp [hd]), specRes_cons]
      try simp only
      rw [IH (i + 1) (by omega) (by omega), hcst, hr]; rfl
    subst hd
    have hr' : p.drop (i + 1 + 1) = r2 := (drop_cons_getElem p (i + 1) _ _ hr).2.2
    rcases r2 with _ | ⟨e, r3⟩
    · rw [starActionM_s2 p i [] toks hcr (by simp), pf_s2nil]
      try simp only [List.length_nil, List.length_cons] at hplen
      unfold dblStarM
      by_cases hcs : cst p i = true
      · rw [if_pos ((dbl_cond p i).mpr hcs), if_neg (by rw [cpOf_length]; omega),
          if_pos (by rw [cpOf_length]; omega), if_pos hcs]
        try simp only
        exact recAct_step p toks isRec (i + 2) (by omega) (.ok [])
          (fun _ _ _ => by rw [pmodel_end _ _ _ _ _ (by rw [cpOf_length]; omega)]; rfl) _ (Or.inr rfl)
      · rw [if_neg (fun h => hcs ((dbl_cond p i).mp h)), if_neg hcs]; rfl
    by_cases he : e = '*'
    · subst he
      rw [starActionM_s3 p i r3 toks hcr, pf_s3]; rfl
    rw [starActionM_s2 p i (e :: r3) toks hcr (by simp [he])]
    have hsep : sepAt (cpOf p) (i + 2) = decide (e = '/') := by
      rw [sepAt_cpOf, show i + 2 = i + 1 + 1 by omega, List.getElem?_eq_getElem (by simp at hplen; omega)]
      have := (drop_cons_getElem p (i + 1 + 1) _ _ hr').2.1
      simp [this]
    by_cases hsl : e = '/'
    · subst hsl
      rw [pf_s2slash]
      have hr'' : p.drop (i + 3) = r3 := by
        have := (drop_cons_getElem p (i + 1 + 1) _ _ hr').2.2; rw [← this]
      unfold dblStarM
      by_cases hcs : cst p i = true
      · rw [if_pos ((dbl_cond p i).mpr hcs), if_pos ⟨by rw [cpOf_length]; simp at hplen; omega, by rw [hsep]; rfl⟩,
          if_pos hcs, specRes_cons]
        try simp only
        have hc3 : cst p (i + 3) = true := by
          have := cst_after p (i + 1 + 1) _ _ hr'; rw [show i + 1 + 1 + 1 = i + 3 by omega] at this
          rw [this]; rfl
        exact recAct_step p toks isRec (i + 3) (by simp at hplen; omega) _
          (fun toks isRec hm => by rw [IH (i + 3) (by omega) (by simp at hplen; omega), hc3, hr'']) _ (Or.inl rfl)
      · rw [if_neg (fun h => hcs ((dbl_cond p i).mp h)), if_neg hcs]; rfl
    · rw [pf_s2other _ _ _ _ he hsl]
      unfold dblStarM
      by_cases hcs : cst p i = true
      · rw [if_pos ((dbl_cond p i).mpr hcs), if_neg (by rw [hsep]; simp [hsl]),
          if_neg (by rw [cpOf_length]; simp at hplen; omega), if_pos hcs]; rfl
      · rw [if_neg (fun h => hcs ((dbl_cond p i).mp h)), if_neg hcs]; rfl
  rw [if_neg (show c.toNat ≠ 42 from toNat_ne _ _ hs)]
  by_cases hb : c = '['
  · subst hb
    rw [if_pos (show '['.toNat = 91 from rfl), pf_br]
    have hplen : i + 1 + r.length = p.length := by
      have := congrArg List.length hr; simp at this; omega
    rcases r with _ | ⟨c1, r1⟩
    · rw [bracketM_short _ _ (by rw [cpOf_length]; simp at hplen; omega)]; rfl
    have hd1 : p.drop (i + 1) = c1 :: r1 := hr
    have hd2 : p.drop (i + 2) = r1 := (drop_cons_getElem p (i + 1) _ _ hd1).2.2
    have hcs1 : (cpOf p)[i + 1]? = some c1.toNat := cpOf_getElem_of_drop p (i + 1) _ _ hd1
    by_cases hbang : c1 = '!'
    · subst hbang
      rcases r1 with _ | ⟨c2, r2⟩
      · rw [bracketM_short _ _ (by rw [cpOf_length]; simp at hplen; omega)]; rfl
      have hd3 : p.drop (i + 2 + 1) = r2 := (drop_cons_getElem p (i + 2) _ _ hd2).2.2
      have hrel := firstClose_splitClose p _ (i + 2 + 1) rfl
      rw [hd3] at hrel
      have hbr : GlobSpec.bracket ('!' :: c2 :: r2) =
          (GlobSpec.splitClose r2).map fun q => (true, c2 :: q.1, q.2) := by rw [GlobSpec.bracket]
      rw [hbr]
      revert hrel
      cases hsc : GlobSpec.splitClose r2 <;> cases hfc : firstClose (cpOf p) (i + 2 + 1) <;> intro hrel <;>
        simp only [CloseRel] at hrel
      · have : bracketM (cpOf p) i = .invalid := by
          unfold bracketM
          rw [show i + 3 = i + 2 + 1 by omega, hfc]
          split_ifs with ha hb2
          · rfl
          · exact absurd hcs1 hb2.2
          · rfl
        rw [this]; rfl
      · rename_i q m
        obtain ⟨body, rest⟩ := q
        have hlt := (firstClose_gt _ _ _ hfc)
        have : bracketM (cpOf p) i = .except (i + 2) m (m + 1) := by
          unfold bracketM
          rw [if_pos ⟨by rw [cpOf_length] at hlt ⊢; omega, hcs1⟩, show i + 3 = i + 2 + 1 by omega, hfc]
        rw [this]
        dsimp only
        exact bracket_case p i (i + 2) true c2 r2 body rest m toks isRec hm hd2 hfc hrel hd3 (by omega) (by omega)
          IH ('!' :: c2 :: r2).length (by simp only [List.length_cons] at hplen ⊢; omega)
    · rcases hr1 : r1 with _ | ⟨c2, r2⟩
      · rw [bracketM_short _ _ (by rw [cpOf_length]; subst hr1; simp at hplen; omega)]
        simp [GlobSpec.bracket, hbang, GlobSpec.splitClose, specRes]; rfl
      subst hr1
      have hrel := firstClose_splitClose p _ (i + 1 + 1) rfl
      rw [show i + 1 + 1 = i + 2 by omega, hd2] at hrel
      have hbr : GlobSpec.bracket (c1 :: c2 :: r2) =
          (GlobSpec.splitClose (c2 :: r2)).map fun q => (false, c1 :: q.1, q.2) := by
        rw [GlobSpec.bracket]
        · simp [hbang]
        · intro _ _ h; exact absurd h hbang
      rw [hbr]
      have hne : c1.toNat ≠ 33 := toNat_ne _ '!' hbang
      revert hrel
      cases hsc : GlobSpec.splitClose (c2 :: r2) <;> cases hfc : firstClose (cpOf p) (i + 2) <;> intro hrel <;>
        simp only [CloseRel] at hrel
      · have : bracketM (cpOf p) i = .invalid := by
          unfold bracketM
          rw [if_neg (by rw [hcs1]; simp [hne]), hfc]
          split_ifs <;> rfl
        rw [this]; rfl
      · rename_i q m
        obtain ⟨body, rest⟩ := q
        have hlt := (firstClose_gt _ _ _ hfc)
        have : bracketM (cpOf p) i = .within (i + 1) m (m + 1) := by
          unfold bracketM
          rw [if_neg (by rw [hcs1]; simp [hne]), if_pos ⟨by rw [cpOf_length] at hlt ⊢; omega, by rw [hcs1]; simp [hne]⟩, hfc]
        rw [this]
        dsimp only
        exact bracket_case p i (i + 1) false c1 (c2 :: r2) body rest m toks isRec hm hd1 hfc hrel hd2 (by omega) (by omega)
          IH (c1 :: c2 :: r2).length (by simp only [List.length_cons] at hplen ⊢; omega)
  rw [if_neg (show c.toNat ≠ 91 from toNat_ne _ _ hb), pf_lit _ _ _ _ hq hs hb, specRes_cons, IH (i + 1) (by omega) (by omega), hcst, hr]
  simp only [stepTok]
  congr 2

end GlobProofs
