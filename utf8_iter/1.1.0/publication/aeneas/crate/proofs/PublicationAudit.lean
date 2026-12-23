import Lean
import Proofs.ByteEnums
import Proofs.Grammar
import Proofs.Indices
import Proofs.SizeHint
import Proofs.Slices
import Proofs.State
import Proofs.StepComposition
import Proofs.StepSpec
import Proofs.Validators
import Specs.Partition
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `Utf8Iter.next_spec,
    `Utf8Iter.next_back_spec,
    `Utf8Iter.indices_next_spec,
    `Utf8Iter.indices_next_back_spec,
    `Utf8Iter.chars_last_spec,
    `Utf8Iter.indices_last_spec,
    `Utf8Iter.chars_clone_spec,
    `Utf8Iter.indices_clone_spec,
    `Utf8Iter.default_error_spec,
    `Utf8Iter.chars_new_spec,
    `Utf8Iter.chars_as_slice_spec,
    `Utf8Iter.chars_handler_spec,
    `Utf8Iter.indices_new_spec,
    `Utf8Iter.indices_as_slice_spec,
    `Utf8Iter.indices_handler_spec,
    `Utf8Iter.indices_offset_spec,
    `Utf8Iter.chars_size_hint_spec,
    `Utf8Iter.indices_size_hint_spec,
    `utf8_iter.split_first_spec,
    `utf8_iter.split_last_spec,
    `Utf8Iter.ascii_is,
    `Utf8Iter.ascii_new,
    `Utf8Iter.cont_is,
    `Utf8Iter.cont_new,
    `Utf8Iter.lead2_is,
    `Utf8Iter.lead2_new,
    `Utf8Iter.lead3_is,
    `Utf8Iter.lead3_new,
    `Utf8Iter.lead4_is,
    `Utf8Iter.lead4_new,
    `Utf8Iter.lookup_spec,
    `Utf8Iter.prepared_two_spec,
    `Utf8Iter.prepared_three_with_spec,
    `Utf8Iter.prepared_three_spec,
    `Utf8Iter.prefix_two_spec,
    `Utf8Iter.prefix_four_spec,
    `Utf8Iter.ascii_try_spec,
    `Utf8Iter.two_try_spec,
    `Utf8Iter.three_try_spec,
    `Utf8Iter.four_try_spec,
    `Utf8Iter.front_plan_correct,
    `Utf8Iter.back_plan_correct,
    `utf8_iter.forward_fallback,
    `utf8_iter.forward_fast,
    `utf8_iter.backward_fallback,
    `utf8_iter.backward_fast,
    `Utf8Iter.forward_plan_partition,
    `Utf8Iter.backward_plan_partition,
    `Utf8Iter.partition_after_front,
    `Utf8Iter.partition_after_back,
    `Utf8Iter.next_empty,
    `Utf8Iter.next_back_empty,
    `Utf8Iter.indices_initial_bound,
    `Utf8Iter.replacement_bytes,
    `Utf8Iter.Spec.width_bounds,
    `Utf8Iter.Spec.continuations_prefix,
    `Utf8Iter.Spec.first_bounds,
    `Utf8Iter.Spec.partitionFrom_cons,
    `Utf8Iter.Spec.lastShape_partition,
    `Utf8Iter.Spec.first_take,
    `Utf8Iter.Spec.partitionFrom_bytes,
    `Utf8Iter.Spec.partitionFrom_prefix,
    `Utf8Iter.Spec.partitionFrom_back,
    `Utf8Iter.Spec.partitionFrom_size_hint
  ]
  for theorem_name in roots do
    match (← getEnv).find? theorem_name with
    | some (.thmInfo _) => pure ()
    | _ => throwError "Expected a theorem: {theorem_name}"
    let axioms ← Lean.collectAxioms theorem_name
    for axiomName in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "Unapproved axiom {axiomName} in {theorem_name}"
    liftIO <| IO.println s!"proofs.rs:supplementary-audit:{theorem_name}"
