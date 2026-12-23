import Proofs.Count

/-! # Second-round adapted API theorems -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

universe u

theorem api_count_ones_adapted : count_ones_adapted_contract.{u} := by
  intro B inst L v hv; exact count_ones_eq_model L v hv

theorem api_iter_clone_adapted : iter_clone_adapted_contract.{u} := by
  intro B inst L it
  rfl

end bit_vec.Proofs
