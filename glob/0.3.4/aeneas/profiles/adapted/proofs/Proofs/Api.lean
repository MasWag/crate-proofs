import Proofs.Basic
import Proofs.Parse
import Proofs.ParseSpec
import Proofs.Match
import Proofs.Escape

/-! Public API theorems of the adapted profile (total-success form). -/

open Aeneas Aeneas.Std Aeneas.Std.WP
open glob

namespace GlobProofs

/-- `MatchOptions` as the spec's `Options`. -/
def optOf (o : MatchOptions) : GlobSpec.Options :=
  { caseSensitive := o.case_sensitive, requireLiteralSeparator := o.require_literal_separator,
    requireLiteralLeadingDot := o.require_literal_leading_dot }

/-- `Pattern::escape` (C2): on the code points of `s`, the result is exactly
`GlobSpec.escape s`. Premise: the output length fits (`3 * len < usize::MAX`). -/
theorem escape_api (s : Slice U32) (p : List Char) (hs : cps s = cpOf p) (hb : 3 * s.length < Usize.max) :
    ∃ v, adapted.escape_adapted s = .ok v ∧ vcps v = cpOf (GlobSpec.escape p) := by
  obtain ⟨v, hv, hpost⟩ := ok_of_spec (escape_loop_spec s hb)
  exact ⟨v, hv, by rw [hpost, hs, escapeM_cpOf]⟩

/-- `Pattern::new` (body refinement): total success, and the result equals the
code-point parser model `pmodel` (release algorithm, not the spec parser).
Premise: `len + 4 ≤ usize::MAX` (any `&str` has at most `isize::MAX` bytes). -/
theorem new_api (chars : Slice U32) (hb : chars.length + 4 ≤ Usize.max) :
    ∃ r, adapted.new_adapted chars = .ok r ∧ resOf r = pmodel (cps chars) [] false false 0 :=
  ok_of_spec (new_spec chars hb)

/-- `FromStr for Pattern`: identical to `Pattern::new`. -/
theorem from_str_api (chars : Slice U32) (hb : chars.length + 4 ≤ Usize.max) :
    ∃ r, adapted.from_str_adapted chars = .ok r ∧ adapted.new_adapted chars = .ok r ∧
      resOf r = pmodel (cps chars) [] false false 0 := by
  obtain ⟨r, hr, hp⟩ := new_api chars hb
  refine ⟨r, ?_, hr, hp⟩
  unfold adapted.from_str_adapted; exact hr

/-- Derived `Ord::cmp` on `MatchOptions` (C5). -/
theorem match_options_cmp_api (a b : MatchOptions) :
    ∃ r, adapted.match_options_cmp_adapted a b = .ok r ∧ r = GlobSpec.Options.cmp (optOf a) (optOf b) := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  unfold adapted.match_options_cmp_adapted adapted.bool_cmp_adapted
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [GlobSpec.Options.cmp, GlobSpec.boolCmp, optOf]

/-- Derived `PartialOrd::partial_cmp` on `MatchOptions` (C5). -/
theorem match_options_partial_cmp_api (a b : MatchOptions) :
    ∃ r, adapted.match_options_partial_cmp_adapted a b = .ok r ∧
      r = some (GlobSpec.Options.cmp (optOf a) (optOf b)) := by
  obtain ⟨r, hr, hp⟩ := match_options_cmp_api a b
  refine ⟨some r, ?_, by rw [hp]⟩
  unfold adapted.match_options_partial_cmp_adapted; rw [hr]; simp

/-- `Pattern::matches_with` (body refinement): total success, and the result is
`true` exactly when the release-algorithm model `mfM` returns `Match`. -/
theorem matches_with_api (T : Slice adapted.PatternTokenAdapted) (F : Slice U32) (o : MatchOptions) :
    ∃ b, adapted.matches_with_adapted T F o = .ok b ∧ b = isMatchM (mfM o (toksOf T.val) true (cps F)) :=
  ok_of_spec (matches_with_refine T F o)

/-- `Pattern::matches` (body refinement): `matches_with` at `MatchOptions::new()`. -/
theorem matches_api (T : Slice adapted.PatternTokenAdapted) (F : Slice U32) :
    ∃ b, adapted.matches_adapted T F = .ok b ∧
      b = isMatchM (mfM (MatchOptions.mk true false false) (toksOf T.val) true (cps F)) := by
  obtain ⟨b, hb, hp⟩ := matches_with_api T F (MatchOptions.mk true false false)
  exact ⟨b, by unfold adapted.matches_adapted; simp [MatchOptions.new, hb], hp⟩

/-- `Pattern::new` against the independent spec (C1, errors and acceptance): for
the code points of any pattern `p`, the result is `Err` exactly when
`GlobSpec.parse p` fails, with the same position and message kind, and otherwise
`Ok` with the release's token compilation (`compileFrom`, a transcription of the
release tokenizer) of the spec tokens. -/
theorem new_spec_api (chars : Slice U32) (p : List Char) (hs : cps chars = cpOf p)
    (hb : chars.length + 4 ≤ Usize.max) :
    ∃ r, adapted.new_adapted chars = .ok r ∧
      resOf r = specRes ([], false, false) (GlobSpec.parse p) := by
  obtain ⟨r, hr, hp⟩ := new_api chars hb
  refine ⟨r, hr, ?_⟩
  rw [hp, hs, pmodel_spec p p.length 0 (by simp) (by simp)]
  simp [cst, GlobSpec.parse]

/-- C3′ on the adapted bodies: escaping `p`, compiling the result and matching
with any case-sensitive options accepts exactly `p`. Premise: `3 · len + 4 ≤ usize::MAX`. -/
theorem escape_roundtrip_api (s : Slice U32) (p : List Char) (hs : cps s = cpOf p)
    (hb : 3 * s.length + 4 ≤ Usize.max) (o : MatchOptions) (hcs : o.case_sensitive = true) :
    ∃ v parsed, adapted.escape_adapted s = .ok v ∧
      adapted.new_adapted (alloc.vec.Vec.deref v) = .ok (.Ok parsed) ∧
      ∀ F : Slice U32, ∃ b, adapted.matches_with_adapted (alloc.vec.Vec.deref parsed.tokens) F o = .ok b ∧
        (b = true ↔ cps F = cpOf p) := by
  obtain ⟨v, hv, hvc⟩ := escape_api s p hs (by omega)
  have hsl : p.length = s.val.length := by
    have := congrArg List.length hs; simpa [cps, cpOf] using this.symm
  have h1 : v.val.length = (GlobSpec.escape p).length := by
    have := congrArg List.length hvc; simpa [vcps, cpOf] using this
  have h2 : (GlobSpec.escape p).length ≤ 3 * s.val.length := by
    have := escapeM_length_le (cpOf p)
    rw [escapeM_cpOf] at this; simp [cpOf] at this; omega
  have hlen : (alloc.vec.Vec.deref v).length ≤ 3 * s.length := by
    show (alloc.vec.Vec.deref v).val.length ≤ 3 * s.val.length
    rw [deref_val]; omega
  obtain ⟨r, hr, hres⟩ := new_spec_api (alloc.vec.Vec.deref v) (GlobSpec.escape p)
    (by simp [cps, vcps] at hvc ⊢; exact hvc) (by omega)
  rw [show GlobSpec.parse (GlobSpec.escape p) = .ok (escToks p) from parse_escape p 0 true] at hres
  obtain ⟨hm', hcomp⟩ := compile_escToks p [] false false
  cases r with
  | Err e => simp [resOf, specRes] at hres
  | Ok parsed =>
    refine ⟨v, parsed, hv, hr, ?_⟩
    intro F
    obtain ⟨b, hb', hbv⟩ := matches_with_api (alloc.vec.Vec.deref parsed.tokens) F o
    refine ⟨b, hb', ?_⟩
    simp only [resOf, specRes, hcomp, Except.ok.injEq, Prod.mk.injEq, List.nil_append] at hres
    rw [hbv, deref_val, hres.1]
    have := mfM_escMToks o hcs p true (cps F)
    cases hm : mfM o (escMToks p) true (cps F) <;> simp_all [isMatchM]

/-- `FromStr for Pattern` against the independent spec (C1 errors and acceptance). -/
theorem from_str_spec_api (chars : Slice U32) (p : List Char) (hs : cps chars = cpOf p)
    (hb : chars.length + 4 ≤ Usize.max) :
    ∃ r, adapted.from_str_adapted chars = .ok r ∧
      resOf r = specRes ([], false, false) (GlobSpec.parse p) := by
  obtain ⟨r, hr, hp⟩ := new_spec_api chars p hs hb
  exact ⟨r, by unfold adapted.from_str_adapted; exact hr, hp⟩

end GlobProofs
