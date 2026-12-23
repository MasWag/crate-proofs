import Proofs.Api

/-! Restricted matcher-vs-spec theorem: for patterns whose spec tokens contain no
wildcard sequence (`*`, `**/`, trailing `**`) and for case-sensitive options (any
literal-separator / leading-dot flags), the adapted `matches_with` agrees with the
independent `GlobSpec.Matches`. Patterns with `*`/`**` (where the release's
`EntirePatternDoesntMatch` pruning acts) and case-insensitive options are not covered. -/

open Aeneas Aeneas.Std Aeneas.Std.WP
open glob

set_option linter.unusedSimpArgs false

namespace GlobProofs

/-- No `*`, `**/` or trailing `**` token. -/
def starFree : List GlobSpec.Tok → Prop
  | [] => True
  | .star :: _ => False
  | .recDir :: _ => False
  | .recAll :: _ => False
  | _ :: r => starFree r

def convTok : GlobSpec.Tok → MTok
  | .lit c => .char c.toNat
  | .any => .anyChar
  | .within i => .within (i.map itemOf)
  | .except i => .except (i.map itemOf)
  | _ => .anySeq

theorem compile_starFree : ∀ (S : List GlobSpec.Tok), starFree S → ∀ toks r hm, ∃ hm',
    compileFrom (toks, r, hm) S = (toks ++ S.map convTok, r, hm')
  | [], _, toks, r, hm => ⟨hm, by simp [compileFrom]⟩
  | t :: S, h, toks, r, hm => by
    cases t <;> simp only [starFree] at h
    all_goals
      first
      | (obtain ⟨hm', e⟩ := compile_starFree S h _ r _
         exact ⟨hm', by simp only [compileFrom, List.foldl_cons, stepTok] at e ⊢; rw [e]; simp [convTok]⟩)

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
  show a.val ≤ b.val ↔ a.val.toNat ≤ b.val.toNat
  exact UInt32.le_iff_toNat_le

theorem beq_toNat (c d : Char) : (c == d) = decide (c.toNat = d.toNat) := by
  rw [Bool.eq_iff_iff]; simp [char_eq_iff]

theorem inSpecs_cs (items : List GlobSpec.SetItem) (d : Char) :
    inSpecsM (items.map itemOf) d.toNat true = items.any (fun it => it.has d) := by
  induction items with
  | nil => rfl
  | cons it items ih =>
    simp only [inSpecsM, List.map_cons, List.any_cons] at ih ⊢
    rw [ih]
    congr 1
    cases it with
    | single c => simp [itemOf, hitM, charsEqM, GlobSpec.SetItem.has, beq_toNat, eq_comm]
    | range a b => simp [itemOf, hitM, rangeHitM, GlobSpec.SetItem.has, char_le_iff]

/-- Spec acceptance of one non-wildcard token on character `d`. -/
def specAccepts (o : GlobSpec.Options) (ps : Bool) (d : Char) : GlobSpec.Tok → Bool
  | .lit c => GlobSpec.charEq o c d
  | .any => GlobSpec.wildOk o ps d
  | .within items => GlobSpec.wildOk o ps d && GlobSpec.inSet o items d
  | .except items => GlobSpec.wildOk o ps d && !GlobSpec.inSet o items d
  | _ => false

theorem sep_toNat (d : Char) : (d == '/') = decide (d.toNat = 47) := by rw [beq_toNat]; rfl
theorem dot_toNat (d : Char) : (d == '.') = decide (d.toNat = 46) := by rw [beq_toNat]; rfl

theorem wildOk_blocked (rls rld ps : Bool) (d : Char) :
    GlobSpec.wildOk ⟨true, rls, rld⟩ ps d = !blockedM d.toNat ps (MatchOptions.mk true rls rld) := by
  simp only [GlobSpec.wildOk, GlobSpec.leadingDot, blockedM, sep_toNat, dot_toNat]
  cases rls <;> cases rld <;> cases ps <;> simp

theorem inSet_cs (rls rld : Bool) (items : List GlobSpec.SetItem) (d : Char) :
    GlobSpec.inSet ⟨true, rls, rld⟩ items d = inSpecsM (items.map itemOf) d.toNat true := by
  rw [inSpecs_cs]; simp [GlobSpec.inSet, GlobSpec.caseVariants]

theorem charEq_cs (rls rld : Bool) (c d : Char) :
    GlobSpec.charEq ⟨true, rls, rld⟩ c d = charsEqM d.toNat c.toNat true := by
  simp only [GlobSpec.charEq, GlobSpec.caseVariants, charsEqM, if_true]
  rw [Bool.eq_iff_iff]
  simp [char_eq_iff, eq_comm]

theorem accepts_conv (rls rld ps : Bool) (d : Char) (tk : GlobSpec.Tok) (h : starFree [tk]) :
    acceptsM (convTok tk) d.toNat ps (MatchOptions.mk true rls rld) = specAccepts ⟨true, rls, rld⟩ ps d tk := by
  cases tk <;> simp only [starFree] at h
  · simp only [convTok, acceptsM, specAccepts, charEq_cs]
  · simp only [convTok, acceptsM, specAccepts, wildOk_blocked]
  · simp only [convTok, acceptsM, specAccepts, wildOk_blocked, inSet_cs]
  · simp only [convTok, acceptsM, specAccepts, wildOk_blocked, inSet_cs]

theorem matchesB_cons_nonstar (o : GlobSpec.Options) (ps : Bool) (tk : GlobSpec.Tok) (S : List GlobSpec.Tok)
    (h : starFree [tk]) (d : Char) (t : List Char) :
    GlobSpec.matchesB o ps (tk :: S) (d :: t) = (specAccepts o ps d tk && GlobSpec.matchesB o (d == '/') S t) := by
  cases tk <;> simp only [starFree] at h <;> simp [GlobSpec.matchesB, specAccepts, Bool.and_assoc]

theorem matchesB_cons_nil (o : GlobSpec.Options) (ps : Bool) (tk : GlobSpec.Tok) (S : List GlobSpec.Tok)
    (h : starFree [tk]) : GlobSpec.matchesB o ps (tk :: S) [] = false := by
  cases tk <;> simp only [starFree] at h <;> simp [GlobSpec.matchesB]

theorem starFree_cons {tk : GlobSpec.Tok} {S : List GlobSpec.Tok} (h : starFree (tk :: S)) :
    starFree [tk] ∧ starFree S := by
  cases tk <;> simp only [starFree] at h ⊢ <;> exact ⟨trivial, h⟩

theorem mfM_starFree (rls rld : Bool) :
    ∀ (S : List GlobSpec.Tok), starFree S → ∀ (fs : Bool) (t : List Char),
      mfM (MatchOptions.mk true rls rld) (S.map convTok) fs (cpOf t) = .Match ↔
        GlobSpec.matchesB ⟨true, rls, rld⟩ fs S t = true
  | [], _, fs, t => by cases t <;> simp [mfM_nil, cpOf, GlobSpec.matchesB]
  | tk :: S, h, fs, t => by
    obtain ⟨h1, h2⟩ := starFree_cons h
    have hns : isStarM (convTok tk) = false := by
      cases tk <;> simp only [starFree] at h1 <;> rfl
    rw [List.map_cons, mfM_cons, if_neg (by rw [hns]; simp)]
    cases t with
    | nil => simp [cpOf, matchesB_cons_nil _ _ _ _ h1]
    | cons d t =>
      simp only [cpOf, List.map_cons]
      rw [matchesB_cons_nonstar _ _ _ _ h1, accepts_conv rls rld fs d tk h1, sep_toNat]
      cases specAccepts ⟨true, rls, rld⟩ fs d tk
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        exact mfM_starFree rls rld S h2 _ t

/-- Restricted C1 `Denotes` on the adapted bodies: if the spec tokens of `p` contain no
`*`/`**` and `case_sensitive = true`, then `new` succeeds and `matches_with` returns
`true` exactly when `GlobSpec.Matches` holds, for every input string. -/
theorem matches_with_restricted_api (chars F : Slice U32) (p t : List Char) (S : List GlobSpec.Tok)
    (hp : cps chars = cpOf p) (hb : chars.length + 4 ≤ Usize.max) (hS : GlobSpec.parse p = .ok S)
    (hsf : starFree S) (ht : cps F = cpOf t) (o : MatchOptions) (hcs : o.case_sensitive = true) :
    ∃ parsed, adapted.new_adapted chars = .ok (.Ok parsed) ∧
      ∃ b, adapted.matches_with_adapted (alloc.vec.Vec.deref parsed.tokens) F o = .ok b ∧
        (b = true ↔ GlobSpec.Matches (optOf o) true S t) := by
  obtain ⟨r, hr, hres⟩ := new_spec_api chars p hp hb
  rw [hS] at hres
  obtain ⟨hm', hcomp⟩ := compile_starFree S hsf [] false false
  cases r with
  | Err e => simp [resOf, specRes] at hres
  | Ok parsed =>
    refine ⟨parsed, hr, ?_⟩
    obtain ⟨b, hb', hbv⟩ := matches_with_api (alloc.vec.Vec.deref parsed.tokens) F o
    refine ⟨b, hb', ?_⟩
    simp only [resOf, specRes, hcomp, Except.ok.injEq, Prod.mk.injEq, List.nil_append] at hres
    rw [hbv, deref_val, hres.1, ht, ← GlobSpec.matchesB_iff]
    obtain ⟨cs, rls, rld⟩ := o
    simp only at hcs; subst hcs
    have := mfM_starFree rls rld S hsf true t
    simp only [optOf]
    cases hm : mfM (MatchOptions.mk true rls rld) (S.map convTok) true (cpOf t) <;> simp_all [isMatchM]

end GlobProofs
