import Proofs.Api

/-! Checked refutations of the C1 `Denotes` contract on the adapted bodies
(GLOB-001, GLOB-002): concrete inputs where the spec relation `GlobSpec.Matches`
and the adapted `matches_with` disagree. -/

open Aeneas Aeneas.Std Aeneas.Std.WP
open glob

set_option linter.unusedSimpArgs false

namespace GlobProofs

/-- GLOB-001: with `case_sensitive = false`, the spec matches `"a"` against `[0-Z]`
(its case variant `A` is in the range) but the adapted matcher returns `false`. -/
theorem glob_001_refutation (chars F : Slice U32) (hp : cps chars = cpOf "[0-Z]".toList)
    (ht : cps F = cpOf "a".toList) (hb : chars.length + 4 ≤ Usize.max) :
    GlobSpec.PatMatches ⟨false, false, false⟩ "[0-Z]".toList "a".toList ∧
    ∃ parsed, adapted.new_adapted chars = .ok (.Ok parsed) ∧
      adapted.matches_with_adapted (alloc.vec.Vec.deref parsed.tokens) F (MatchOptions.mk false false false) = .ok false := by
  have hparse : GlobSpec.parse "[0-Z]".toList = .ok [.within [.range '0' 'Z']] := by
    rw [show "[0-Z]".toList = ['[', '0', '-', 'Z', ']'] from rfl, GlobSpec.parse, pf_br]
    have hb : GlobSpec.bracket ['0', '-', 'Z', ']'] = some (false, ['0', '-', 'Z'], []) := by decide
    rw [hb]
    simp only [Bool.false_eq_true, if_false]
    rw [pf_nil]; decide
  refine ⟨⟨_, hparse, by decide⟩, ?_⟩
  obtain ⟨r, hr, hres⟩ := new_spec_api chars _ hp hb
  rw [hparse] at hres
  cases r with
  | Err e => simp [resOf, specRes] at hres
  | Ok parsed =>
    refine ⟨parsed, hr, ?_⟩
    obtain ⟨b, hb', hbv⟩ := matches_with_api (alloc.vec.Vec.deref parsed.tokens) F (MatchOptions.mk false false false)
    simp only [resOf, specRes, compileFrom, List.foldl, stepTok, itemOf, Except.ok.injEq] at hres
    simp at hres
    rw [hb', hbv, deref_val, hres.1, ht]
    simp [compileFrom, stepTok, itemOf, cpOf, mfM_cons, mfM_nil, isStarM, acceptsM, blockedM, inSpecsM, hitM,
      rangeHitM, lowerM, upperM, isMatchM]

/-- GLOB-002: under `MatchOptions::new()`, the spec rejects `"abc"` for the pattern
`**/` (the written `/` must be matched), but the adapted matcher returns `true`. -/
theorem glob_002_refutation (chars F : Slice U32) (hp : cps chars = cpOf "**/".toList)
    (ht : cps F = cpOf "abc".toList) (hb : chars.length + 4 ≤ Usize.max) :
    ¬ GlobSpec.PatMatches GlobSpec.Options.new "**/".toList "abc".toList ∧
    ∃ parsed, adapted.new_adapted chars = .ok (.Ok parsed) ∧
      adapted.matches_with_adapted (alloc.vec.Vec.deref parsed.tokens) F (MatchOptions.mk true false false) = .ok true := by
  have hparse : GlobSpec.parse "**/".toList = .ok [.recDir] := by
    rw [show "**/".toList = ['*', '*', '/'] from rfl, GlobSpec.parse, pf_s2slash, if_pos rfl, pf_nil]; rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨toks, h1, h2⟩
    rw [hparse] at h1; cases h1
    revert h2; decide
  obtain ⟨r, hr, hres⟩ := new_spec_api chars _ hp hb
  rw [hparse] at hres
  cases r with
  | Err e => simp [resOf, specRes] at hres
  | Ok parsed =>
    refine ⟨parsed, hr, ?_⟩
    obtain ⟨b, hb', hbv⟩ := matches_with_api (alloc.vec.Vec.deref parsed.tokens) F (MatchOptions.mk true false false)
    simp only [resOf, specRes, compileFrom, List.foldl, stepTok, recActM, Except.ok.injEq] at hres
    simp at hres
    rw [hb', hbv, deref_val, hres.1, ht]
    simp [compileFrom, stepTok, recActM, cpOf, mfM_cons, mfM_nil, scanM_cons, scanM_nil, isStarM, isMatchM]

end GlobProofs
