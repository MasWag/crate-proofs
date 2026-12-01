import Strsim
import Proofs.Spec

open Aeneas.Std

namespace StrsimProofs

/-- The successive observations of a Rust iterator up to its first exhaustion. -/
inductive IteratorTrace {State Elem : Type _}
    (next : State → Result (Option Elem × State)) : State → List Elem → Prop where
  | nil {state after} (step : next state = .ok (none, after)) :
      IteratorTrace next state []
  | cons {state after x xs} (step : next state = .ok (some x, after))
      (rest : IteratorTrace next after xs) : IteratorTrace next state (x :: xs)

def hammingOutput : core.result.Result Usize strsim.StrSimError → Option Nat
  | .Ok count => some count.val
  | .Err .DifferentLengthArgs => none

private theorem usizeAddOk (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, (a + b) = Result.ok c ∧ c.val = a.val + b.val := by
  have hs := Usize.add_spec (x := a) (y := b) h
  cases he : (a + b) using Result.cases with
  | ret c =>
    rw [he, WP.spec_ok] at hs
    exact ⟨c, rfl, hs⟩
  | vis effect k =>
    rw [he, WP.spec_vis] at hs
    exact False.elim hs
  | div =>
    rw [he, WP.spec_div] at hs
    exact False.elim hs

private theorem hammingLoop_spec
    {InputA InputB StateA StateB ElemA ElemB : Type _}
    (iterA : core.iter.traits.collect.IntoIterator InputA ElemA StateA)
    (iterB : core.iter.traits.collect.IntoIterator InputB ElemB StateB)
    (partialEq : core.cmp.PartialEq ElemA ElemB)
    (different : ElemA → ElemB → Bool)
    (neSpec : ∀ a b, partialEq.ne a b = .ok (different a b))
    {a b xs ys}
    (traceA : IteratorTrace iterA.iteratorInst.next a xs)
    (traceB : IteratorTrace iterB.iteratorInst.next b ys)
    (count : Usize)
    (bound : count.val + StrsimSpec.mismatchCount different xs ys ≤ Usize.max) :
    ∃ out, strsim.generic_hamming_loop iterA iterB partialEq a b count = .ok out ∧
      hammingOutput out = (StrsimSpec.hamming different xs ys).map (count.val + ·) := by
  induction traceA generalizing b ys count with
  | nil ha =>
    cases traceB with
    | nil hb =>
      exact ⟨.Ok count, by
        rw [strsim.generic_hamming_loop, loop.eq_def]
        simp [strsim.generic_hamming_loop.body, ha, hb, bind_ok],
        by simp [hammingOutput, StrsimSpec.hamming, StrsimSpec.mismatchCount]⟩
    | cons hb _ =>
      exact ⟨.Err .DifferentLengthArgs, by
        rw [strsim.generic_hamming_loop, loop.eq_def]
        simp [strsim.generic_hamming_loop.body, ha, hb, bind_ok],
        by simp [hammingOutput, StrsimSpec.hamming]⟩
  | @cons a a' x xs ha _ ih =>
    cases traceB with
    | nil hb =>
      exact ⟨.Err .DifferentLengthArgs, by
        rw [strsim.generic_hamming_loop, loop.eq_def]
        simp [strsim.generic_hamming_loop.body, ha, hb, bind_ok],
        by simp [hammingOutput, StrsimSpec.hamming]⟩
    | @cons b b' y ys hb rest =>
      cases hxy : different x y with
      | false =>
        have tailBound : count.val + StrsimSpec.mismatchCount different xs ys ≤ Usize.max := by
          simpa [StrsimSpec.mismatchCount, hxy] using bound
        obtain ⟨out, hout, hv⟩ := ih rest count tailBound
        refine ⟨out, ?_, ?_⟩
        · rw [strsim.generic_hamming_loop, loop.eq_def]
          simpa [strsim.generic_hamming_loop.body, ha, hb, neSpec, hxy, bind_ok,
            strsim.generic_hamming_loop] using hout
        · simpa [StrsimSpec.hamming, StrsimSpec.mismatchCount, hxy] using hv
      | true =>
        have plusBound : count.val + (1#usize : Usize).val ≤ Usize.max := by
          simp [StrsimSpec.mismatchCount, hxy] at bound
          simp
          omega
        obtain ⟨count', hcount', hval⟩ := usizeAddOk count 1#usize plusBound
        have tailBound : count'.val + StrsimSpec.mismatchCount different xs ys ≤ Usize.max := by
          simp [StrsimSpec.mismatchCount, hxy] at bound
          simp at hval
          omega
        obtain ⟨out, hout, hv⟩ := ih rest count' tailBound
        refine ⟨out, ?_, ?_⟩
        · rw [strsim.generic_hamming_loop, loop.eq_def]
          simpa [strsim.generic_hamming_loop.body, ha, hb, neSpec, hxy, bind_ok, hcount',
            strsim.generic_hamming_loop] using hout
        · simpa [StrsimSpec.hamming, StrsimSpec.mismatchCount, hxy, hval, Nat.add_assoc]
            using hv

/-- Total success of the translated generic algorithm, including its checked
    mismatch counter and different-length error. -/
theorem generic_hamming_spec
    {InputA InputB StateA StateB ElemA ElemB : Type _}
    (iterA : core.iter.traits.collect.IntoIterator InputA ElemA StateA)
    (iterB : core.iter.traits.collect.IntoIterator InputB ElemB StateB)
    (partialEq : core.cmp.PartialEq ElemA ElemB)
    (different : ElemA → ElemB → Bool)
    (neSpec : ∀ a b, partialEq.ne a b = .ok (different a b))
    (a : InputA) (b : InputB)
    {stateA stateB xs ys}
    (initA : iterA.into_iter a = .ok stateA)
    (initB : iterB.into_iter b = .ok stateB)
    (traceA : IteratorTrace iterA.iteratorInst.next stateA xs)
    (traceB : IteratorTrace iterB.iteratorInst.next stateB ys)
    (bound : StrsimSpec.mismatchCount different xs ys ≤ Usize.max) :
    ∃ out, strsim.generic_hamming iterA iterB partialEq a b = .ok out ∧
      hammingOutput out = StrsimSpec.hamming different xs ys := by
  have initialBound : (0#usize : Usize).val + StrsimSpec.mismatchCount different xs ys ≤
      Usize.max := by simpa using bound
  obtain ⟨out, hout, hresult⟩ := hammingLoop_spec iterA iterB
    partialEq different neSpec traceA traceB 0#usize initialBound
  refine ⟨out, ?_, ?_⟩
  · simpa [strsim.generic_hamming, initA, initB, bind_ok]
      using hout
  · simpa using hresult

end StrsimProofs
