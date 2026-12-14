import Lean
import Proofs
open Lean Elab Command

run_cmd do
  let roots : List Name := [
    `fastrand.with_seed_spec,
    `fastrand.clone_spec,
    `fastrand.seed_spec,
    `fastrand.get_seed_spec,
    `fastrand.fork_spec,
    `fastrand.eq_spec,
    `fastrand.gen_u32_spec,
    `fastrand.gen_u64_spec,
    `fastrand.gen_u128_spec,
    `fastrand.gen_u64_trace_spec,
    `fastrand.fork_equal_states,
    `fastrand.fork_equal_streams,
    `Fastrand.mul_high_u32_exact,
    `Fastrand.gen_mod_u32_trace,
    `Fastrand.gen_mod_u32_zero,
    `Fastrand.gen_mod_u32_divisor,
    `Fastrand.mul_high_u64_exact,
    `Fastrand.gen_mod_u64_trace,
    `Fastrand.gen_mod_u64_zero,
    `Fastrand.gen_mod_u64_divisor,
    `Fastrand.mul_high_u128_exact,
    `Fastrand.gen_mod_u128_trace,
    `Fastrand.gen_mod_u128_zero,
    `Fastrand.gen_mod_u128_divisor,
    `Fastrand.consecutive_has_accepted,
    `Fastrand.orbit_step,
    `Fastrand.stateAt_reaches,
    `Fastrand.accepting_trace_from_index,
    `Fastrand.gen_mod_u32_has_trace,
    `Fastrand.gen_mod_u64_has_trace,
    `Fastrand.gen_mod_u32_total,
    `Fastrand.gen_mod_u64_total,
    `fastrand.stateAt_succ,
    `Fastrand.gen_mod_u128_small_total,
    `Fastrand.gen_mod_u128_scaled_total,
    `Fastrand.gen_mod_u128_from_target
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
