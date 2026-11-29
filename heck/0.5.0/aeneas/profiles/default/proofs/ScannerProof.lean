import NextBoundaryProof

open Aeneas Aeneas.Std
open HeckSpec

namespace HeckVerification

private abbrev Span := Std.Usize × Std.Usize

private def observeSpans (spans : alloc.vec.Vec Span) : List (Nat × Nat) :=
  spans.val.map fun span => (span.1.val, span.2.val)

private theorem scanPartition
    (classes : Slice Std.U8) :
    heck.scan_boundaries classes ⦃ out => IsWordPartition (classes.val.map UScalar.val) (observeSpans out) ⦄ := by
  let input := classes.val.map UScalar.val
  have hLength : input.length = classes.val.length := by simp [input]
  unfold heck.scan_boundaries heck.scan_boundaries_loop
  apply loop.spec_decr_nat (measure := fun state => input.length - state.2.val)
    (inv := fun (spans, start) =>
      spans.val.length ≤ start.val ∧ start.val ≤ input.length ∧
      (start.val = input.length ∨ start.val = 0 ∨ isBoundary input start.val = true) ∧
      ∀ remaining, SpanChain input start.val remaining →
        IsWordPartition input (observeSpans spans ++ remaining))
  · rintro ⟨spans, start⟩ ⟨capacity, bounded, validStart, assembled⟩
    unfold heck.scan_boundaries_loop.body
    by_cases inBounds : start.val < input.length
    · have test : start < classes.len := by scalar_tac
      obtain ⟨stop, computed, specified⟩ := next_boundary_spec classes start (by omega)
      obtain ⟨advanced, endBound, interior, endpoint⟩ :=
        nextBoundary_spec input start.val inBounds (validStart.resolve_left (by omega))
      change stop.val = nextBoundary input start.val at specified
      rw [← specified] at advanced endBound interior endpoint
      have room : spans.val.length < Usize.max := by
        have limit := classes.length_ineq
        omega
      simp only [ite_eq_left test, computed, Std.bind_ok]
      apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ room)
      intro nextSpans appended
      rw [WP.spec_ok]
      have newLength := congrArg List.length appended
      simp only [List.length_append, List.length_cons, List.length_nil] at newLength
      have nextStart : stop.val = input.length ∨ stop.val = 0 ∨ isBoundary input stop.val = true :=
        endpoint.imp id Or.inr
      dsimp only
      refine ⟨⟨by omega, endBound, nextStart, ?_⟩, by omega⟩
      intro remaining chain
      simp only [observeSpans, appended, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.singleton_append]
      exact assembled _ (.cons advanced endBound interior endpoint chain)
    · have test : ¬start < classes.len := by scalar_tac
      simp only [ite_eq_right test, WP.spec_ok]
      have atEnd : start.val = input.length := by omega
      simpa using assembled [] (atEnd ▸ SpanChain.nil (classes := input))
  · simp only
    refine ⟨by simp, by simp, Or.inr (Or.inl (by simp)), ?_⟩
    intro remaining chain
    simpa [observeSpans, IsWordPartition] using chain

/-- The adapted scanner returns the complete, unique positional partition for
every input slice in the Aeneas model. Its endpoints count classifications,
independently of the Rust UTF-8 and formatting adapter. -/
theorem scan_boundaries_spec (classes : Slice Std.U8) :
    ∃ out, heck.scan_boundaries classes = Result.ok out ∧
      IsWordPartition (classes.val.map UScalar.val)
        (out.val.map fun span => (span.1.val, span.2.val)) := by
  have checked := scanPartition classes
  generalize heck.scan_boundaries classes = result at checked ⊢
  cases result using Result.cases with
  | ret spans =>
    rw [WP.spec_ok] at checked
    exact ⟨spans, rfl, checked⟩
  | vis effect continuation => simp only [WP.spec_vis] at checked
  | div => simp only [WP.spec_div] at checked

end HeckVerification
