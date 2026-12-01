import Lean
import Proofs.Basic
import Proofs.Blocks
import Proofs.Buffer
import Proofs.Clone
import Proofs.Codec
import Proofs.Compose
import Proofs.Groups
import Proofs.Remove
import Proofs.Short
import Proofs.Spec
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `adler32.new_spec,
    `adler32.from_value_spec,
    `adler32.hash_spec,
    `adler32.update_spec,
    `adler32.remove_spec,
    `adler32.update_buffer_spec,
    `adler32.from_buffer_spec,
    `adler32.default_spec,
    `adler32.clone_spec,
    `adler32.clone_from_spec,
    `adler32.hash_from_value,
    `Adler32Spec.rawBuffer_fits,
    `Adler32Spec.rolling_bounded,
    `Adler32Spec.rolling_counterexample,
    `adler32.do16_spec,
    `adler32.update_buffer_short_spec,
    `adler32.inner_loop_spec,
    `adler32.tail_groups_spec,
    `adler32.tail_bytes_spec,
    `adler32.outer_loop_spec,
    `adler32.sliceHeadroom_of_rust_length,
    `adler32.remove_head_bounded_spec,
    `adler32.remove_large_window_counterexample,
    `adler32.clone_from_default_connection,
    `adler32.update_buffer_append_spec,
    `adler32.from_buffer_hash_spec,
    `adler32.hash_remove_large_window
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
