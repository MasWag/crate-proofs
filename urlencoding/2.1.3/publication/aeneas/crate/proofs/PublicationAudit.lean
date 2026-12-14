import Lean
import Proofs
import Specs
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `UrlencodingVerification.decode_binary_spec,
    `EncodeProof.is_safe_spec,
    `EncodeProof.to_hex_digit_spec,
    `EncodeProof.encode_bytes_spec,
    `EncodeProof.encoded_new_spec,
    `EncodeProof.encoded_str_spec,
    `EncodeProof.encode_bytes_ascii,
    `RoundTripProof.decode_encode_core,
    `StreamProof.stream_byte_safe_spec,
    `StreamProof.safe_run_spec,
    `StreamProof.escape_digit_spec,
    `StreamProof.escape_spec,
    `StreamProof.release_nibbles,
    `StreamProof.stream_step_spec,
    `Codec.decode_cons,
    `Codec.decode_pct,
    `Codec.decode_length,
    `Codec.encode_length,
    `Codec.unhex_hex,
    `Codec.encode_ascii,
    `Codec.decode_encode,
    `Codec.encode_of_borrow,
    `Codec.decode_of_borrow,
    `Codec.decode_bad_second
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
