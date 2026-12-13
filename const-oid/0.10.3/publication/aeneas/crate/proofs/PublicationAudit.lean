import Lean
import Proofs.Buffer
import Proofs.Decoder
import Proofs.Digit
import Proofs.Encoding
import Specs.Oid
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `OidProof.push_arc_total,
    `OidProof.push_arc_length_wrap,
    `OidProof.base128_len_spec,
    `OidProof.base128_byte_spec,
    `OidProofs.try_next,
    `OidProofs.try_next_tail_loop,
    `OidProofs.scanTail_item_iff,
    `OidProofs.root_new,
    `OidProofs.root_try_from,
    `OidProofs.root_first_arc,
    `OidProofs.root_second_arc,
    `OidSpec.subidentifier_fold,
    `OidSpec.der_append,
    `OidProof.buffer_len_spec,
    `OidProof.buffer_eq_spec,
    `OidProof.buffer_as_bytes_spec,
    `OidProof.oid_as_bytes_spec,
    `OidProofs.try_next_nonminimal_zero,
    `OidProofs.arcs_next,
    `OidProofs.try_next_tail_item_iff,
    `OidProof.oid_starts_with_spec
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
