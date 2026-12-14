import PrefixCore
import Specs.Codec

open Aeneas Aeneas.Std

namespace DiffProofs

private theorem specResult {α : Type} {r : Result α} {p : α → Prop}
    (h : r ⦃ x => p x ⦄) : ∃ x, r = .ok x ∧ p x := by
  cases r using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [WP.spec_ok] using h⟩
  | vis e k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h


/-- The scan consumes exactly the leading true entries of the comparison slice. -/
theorem common_run_spec (equals : Slice Bool) :
    ∃ n, diff.prefix.common_run equals = .ok n ∧
      DiffSpec.commonRun (fun k => equals.val[k]?.getD false) equals.val.length n.val := by
  have h : diff.prefix.common_run equals ⦃ n =>
      DiffSpec.commonRun (fun k => equals.val[k]?.getD false) equals.val.length n.val ⦄ := by
    unfold diff.prefix.common_run diff.prefix.common_run_loop
    apply loop.spec_decr_nat (measure := fun index => equals.val.length - index.val)
      (inv := fun index =>
        index.val ≤ equals.val.length ∧
        ∀ k, k < index.val → equals.val[k]?.getD false = true)
    · intro index ⟨bound, before⟩
      unfold diff.prefix.common_run_loop.body
      by_cases inside : index.val < equals.val.length
      · have test : index < equals.len := by scalar_tac
        obtain ⟨b, hread, hb⟩ := specResult (Slice.index_usize_spec equals index inside)
        have hvalue : equals.val[index.val]?.getD false = b := by
          rw [List.getElem?_eq_getElem inside]
          simpa using hb.symm
        simp only [ite_eq_left test, hread, bind_ok]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          exact ⟨bound, before, fun _ => hvalue⟩
        · have room : index.val + 1 ≤ Usize.max := by
            have limit := equals.length_ineq
            omega
          obtain ⟨next, hnext, hval⟩ := specResult
            (Usize.add_spec (x := index) (y := 1#usize) (by simpa using room))
          have advance : next.val = index.val + 1 := by simpa using hval
          simp only [ite_true, hnext, bind_ok, WP.spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro k hk
          by_cases prior : k < index.val
          · exact before k prior
          · have same : k = index.val := by omega
            simpa [same] using hvalue
      · have test : ¬ index < equals.len := by scalar_tac
        simp only [ite_eq_right test, WP.spec_ok]
        exact ⟨bound, before, fun h => False.elim (inside h)⟩
    · simp
  exact specResult h

end DiffProofs
