import Lean
import Proofs.Integer
import Proofs.ShortEscape
import Proofs.String
import Proofs.Tokens
import Specs.Writer
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `WriterProofs.Integer.format_new,
    `WriterProofs.Integer.format_default,
    `WriterProofs.Integer.as_decimal,
    `WriterProofs.Integer.as_hex_upper,
    `WriterProofs.Integer.as_hex_lower,
    `WriterProofs.Integer.as_octal,
    `WriterProofs.Integer.as_binary,
    `WriterProofs.Integer.integer_new,
    `WriterProofs.Integer.format_correct,
    `WriterProofs.Integer.format_i32_correct,
    `WriterProofs.Integer.dispatch_integer_correct,
    `WriterStringProof.short_escape_correct,
    `WriterStringProof.string_as_basic,
    `WriterStringProof.string_as_ml_basic,
    `WriterStringProof.string_as_literal,
    `WriterStringProof.string_as_ml_literal,
    `WriterStringProof.string_as_basic_pretty,
    `WriterStringProof.string_as_ml_basic_pretty,
    `WriterStringProof.string_as_default,
    `WriterStringProof.key_as_basic,
    `WriterStringProof.key_as_unquoted,
    `WriterStringProof.key_as_literal,
    `WriterStringProof.key_as_basic_pretty,
    `WriterStringProof.key_as_default,
    `WriterStringProof.key_calculate_bytes,
    `WriterStringProof.value_calculate_bytes,
    `WriterStringProof.escape_byte,
    `WriterStringProof.scan_escaped_chunk,
    `WriterStringProof.key_default_bytes,
    `WriterStringProof.string_default_bytes,
    `WriterProofs.Tokens.open_table_header,
    `WriterProofs.Tokens.close_table_header,
    `WriterProofs.Tokens.open_array_of_tables_header,
    `WriterProofs.Tokens.close_array_of_tables_header,
    `WriterProofs.Tokens.open_inline_table,
    `WriterProofs.Tokens.close_inline_table,
    `WriterProofs.Tokens.open_array,
    `WriterProofs.Tokens.close_array,
    `WriterProofs.Tokens.key_sep,
    `WriterProofs.Tokens.keyval_sep,
    `WriterProofs.Tokens.val_sep,
    `WriterProofs.Tokens.space,
    `WriterProofs.Tokens.open_comment,
    `WriterProofs.Tokens.newline,
    `WriterSpec.keyFold,
    `WriterSpec.valueFold,
    `WriterSpec.scanChunk_maximal,
    `WriterSpec.bareFastPath,
    `WriterSpec.subsetFastPath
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
