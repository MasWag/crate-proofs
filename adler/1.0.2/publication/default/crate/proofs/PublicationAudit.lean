import Lean
import Proofs.AlgoHelpers
import Proofs.AlgoOps
import Proofs.ByteDefault
import Proofs.ChunkLemmas
import Proofs.Clone
import Proofs.Codec
import Proofs.Compute
import Proofs.ComputeChunks
import Proofs.FinalCombine
import Proofs.FinalTail
import Proofs.FourChunks
import Proofs.GroupBridge
import Proofs.LaneLoop
import Proofs.LaneMath
import Proofs.Loop4
import Proofs.OuterLoop
import Proofs.PublicUpdate
import Proofs.RawBridge
import Proofs.Smoke
import Proofs.Spec
import Proofs.SplitPrelude
import Proofs.SumLoops
import Proofs.Traits
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `adler.new_spec,
    `adler.initial_checksum,
    `adler.checksum_spec,
    `adler.from_checksum_spec,
    `adler.checksum_from_checksum,
    `adler.from_checksum_checksum,
    `adler.chunksExact_length,
    `adler.chunksExact_remainder_lt,
    `adler.chunksExact_partition,
    `adler.sliceChunksExact_partition,
    `adler.chunksExact_getRemainder,
    `adler.chunksExact_next_cons,
    `adler.chunksExact_next_nil,
    `adler.u32x4_from_spec,
    `adler.run_append,
    `adler.run_normalize_seed,
    `adler.u32x4_rem_assign_spec,
    `adler.u32x4_add_assign_spec,
    `adler.u32x4_mul_assign_spec,
    `adler.laneInv_initial_normalized,
    `adler.laneInv_step,
    `adler.laneInv_mod,
    `adler.laneInv_combine,
    `adler.compute_loop1_spec,
    `adler.compute_loop0_loop0_spec,
    `adler.sliceChunks4_spec,
    `adler.sliceChunks4_full,
    `adler.sliceChunks4_short,
    `adler.compute_loop4_spec,
    `adler.compute_loop2_spec,
    `adler.compute_loop3_spec,
    `adler.normalize_rawRun,
    `adler.laneInv_groups,
    `adler.remainder_chunk_multiple4,
    `adler.loop0_body_cons_numeric,
    `adler.compute_loop0_spec,
    `adler.split4Prelude_spec,
    `adler.finalCombine_laneInv,
    `adler.finalTail_spec,
    `adler.compute_spec,
    `adler.write_slice_spec,
    `adler.adler32_slice_spec,
    `adler.split_update_spec,
    `adler.write_slice_append_spec,
    `adler.write_slice_resume_spec,
    `adler.resume_checksum_spec,
    `adler.default_spec,
    `adler.hasher_write_spec,
    `adler.hasher_finish_spec,
    `adler.clone_spec,
    `adler.clone_from_spec,
    `adler.clone_from_default_connection,
    `adler.hasher_write_u8_spec,
    `adler.write_u8_default_connection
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
