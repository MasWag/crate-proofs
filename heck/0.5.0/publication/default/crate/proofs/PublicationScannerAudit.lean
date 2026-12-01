import Lean
import NextBoundaryProof
import ScannerProof
import Specs
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `HeckSpec.nextBoundary_spec,
    `HeckSpec.SpanChain.unique,
    `HeckVerification.next_boundary_spec,
    `HeckVerification.scan_boundaries_spec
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
