import Proofs.Ops5

/-!
# Adapted-profile API theorems

Each theorem proves exactly one `*_adapted_contract` proposition of
`Specs.lean` (or the conjunction of an API's success and documented-panic
contracts) about the generated adapted bodies.
-/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

universe u v

theorem api_set_adapted : set_adapted_contract.{u} ∧ set_panic_adapted_contract.{u} := by
  refine ⟨?_, ?_⟩
  · intro B inst L v i x hv hi
    exact spec_iff_exists.1 (set_adapted_spec L v i x hv hi)
  · intro B inst _ v i x h
    exact set_adapted_panic v i x h

theorem api_push_adapted : push_adapted_contract.{u} ∧ push_overflow_adapted_contract.{u} := by
  refine ⟨?_, ?_⟩
  · intro B inst L v b hv hmax
    exact spec_iff_exists.1 (push_adapted_spec L v b hv hmax)
  · intro B inst L v b h
    exact push_adapted_overflow L v b h

theorem api_from_fn_general_adapted : from_fn_general_adapted_contract.{u, v} :=
  from_fn_general_adapted_contract_holds

theorem api_truncate_adapted : truncate_adapted_contract.{u} := by
  intro B inst L v len hv; exact spec_iff_exists.1 (truncate_spec L v len hv)

theorem api_remove_all_adapted : remove_all_adapted_contract.{u} := by
  intro B inst L v; exact spec_iff_exists.1 (remove_all_spec L v)

theorem api_clear_adapted : clear_adapted_contract.{u} := by
  intro B inst L v hv; exact spec_iff_exists.1 (clear_spec L v hv)

theorem api_fill_adapted : fill_adapted_contract.{u} := by
  intro B inst L v bit hv; exact spec_iff_exists.1 (fill_spec L v bit hv)

theorem api_set_all_adapted : set_all_adapted_contract.{u} := by
  intro B inst L v hv; exact spec_iff_exists.1 (set_all_spec L v hv)

theorem api_negate_adapted : negate_adapted_contract.{u} := by
  intro B inst L v hv; exact spec_iff_exists.1 (negate_spec L v hv)

theorem api_pop_adapted : pop_adapted_contract.{u} := by
  intro B inst L v hv
  obtain ⟨⟨r, v'⟩, heq, post⟩ := spec_iff_exists.1 (pop_spec L v hv)
  simp only [uncurry'_pair] at post
  exact ⟨r, v', heq, post⟩

theorem api_none_adapted : none_adapted_contract.{u} := by
  intro B inst L v hv; exact none_eq L v hv

theorem api_any_adapted : any_adapted_contract.{u} := by
  intro B inst L v hv; exact any_eq L v hv

theorem api_eq_vec_adapted : eq_vec_adapted_contract.{u} := by
  intro B inst L v s; exact eq_vec_eq L v s

theorem api_or_adapted : or_adapted_contract.{u} := or_adapted_contract_holds
theorem api_union_adapted : union_adapted_contract.{u} := union_adapted_contract_holds
theorem api_and_adapted : and_adapted_contract.{u} := and_adapted_contract_holds
theorem api_intersect_adapted : intersect_adapted_contract.{u} := intersect_adapted_contract_holds
theorem api_difference_adapted : difference_adapted_contract.{u} := difference_adapted_contract_holds
theorem api_xor_adapted : xor_adapted_contract.{u} := xor_adapted_contract_holds
theorem api_nand_adapted : nand_adapted_contract.{u} := nand_adapted_contract_holds
theorem api_nor_adapted : nor_adapted_contract.{u} := nor_adapted_contract_holds
theorem api_xnor_adapted : xnor_adapted_contract.{u} := xnor_adapted_contract_holds

theorem api_clone_from_adapted : clone_from_adapted_contract.{u} := by
  intro B inst L v s hs; exact spec_iff_exists.1 (clone_from_spec L v s hs)

theorem api_eq_adapted : eq_adapted_contract.{u} := by
  intro B inst L v o hv ho; exact eq_adapted_eq L v o hv ho

theorem api_cmp_adapted : cmp_adapted_contract.{u} := by
  intro B inst L v o hv ho; exact cmp_eq L v o hv ho

theorem api_partial_cmp_adapted : partial_cmp_adapted_contract.{u} := by
  intro B inst L v o hv ho; exact partial_cmp_eq L v o hv ho

theorem api_blocks_next_adapted : blocks_next_adapted_contract.{u} := by
  intro B inst L it; exact blocks_next_eq L it

theorem api_iter_nth_adapted : iter_nth_adapted_contract.{u} := by
  intro B inst L it k h; exact nth_eq L it k h

theorem api_iter_size_hint_adapted : iter_size_hint_adapted_contract.{u} := by
  intro B inst L it h; exact size_hint_eq L it h

end bit_vec.Proofs
