import Lean
import Proofs
import FragmentProofs
import NumberProof
import LexProof
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `clap_lex.cursor_spec,
    `clap_lex.seek_spec,
    `clap_lex.cursor_clone_spec,
    `clap_lex.cursor_eq_spec,
    `clap_lex.cursor_cmp_spec,
    `clap_lex.cursor_partial_cmp_spec,
    `clap_lex.raw_args_clone_spec,
    `clap_lex_cursor_fragments.cursor_next_spec,
    `clap_lex_cursor_fragments.cursor_peek_spec,
    `clap_lex_cursor_fragments.parsed_arg_identity_spec,
    `ClapLex.Byte.is_empty_spec,
    `ClapLex.Byte.is_stdio_spec,
    `ClapLex.Byte.is_escape_spec,
    `ClapLex.Byte.is_short_spec,
    `ClapLex.Byte.is_long_spec,
    `ClapLex.Byte.short_remainder_spec,
    `ClapLex.Byte.long_parts_spec,
    `ClapLex.NumberProof.is_number_spec,
    `ClapLex.NumberProof.is_negative_number_spec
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
