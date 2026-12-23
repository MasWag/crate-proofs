import Proofs.IntoIter

/-!
# Default-profile contracts

Each theorem below proves exactly one `*_contract` proposition stated in
`Specs.lean` about the unchanged generated release bodies.
-/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

universe u

theorem new_general_contract_holds : new_general_contract.{u} := by
  intro B inst L
  exact spec_iff_exists.1 (new_general_spec L)

theorem default_contract_holds : default_contract.{u} := by
  intro B inst L
  exact spec_iff_exists.1 (default_spec L)

theorem with_capacity_general_contract_holds : with_capacity_general_contract.{u} := by
  intro B inst L c
  exact spec_iff_exists.1 (with_capacity_general_spec L c)

theorem from_elem_general_contract_holds : from_elem_general_contract.{u} := by
  intro B inst L len bit
  exact spec_iff_exists.1 (from_elem_general_spec L len bit)

theorem blocks_contract_holds : blocks_contract.{u} := by
  intro B inst _ v
  refine ⟨⟨⟨alloc.vec.Vec.deref v.storage, 0⟩⟩, by simp [BitVec.blocks, core.slice.Slice.iter], ?_, rfl⟩
  simp [alloc.vec.Vec.deref]

theorem storage_contract_holds : storage_contract.{u} := by
  intro B inst _ v
  refine ⟨_, rfl, ?_⟩
  simp [alloc.vec.Vec.deref]

theorem get_contract_holds : get_contract.{u} := by
  intro B inst L v i hv
  exact get_ok L v i hv

theorem set_contract_holds : set_contract.{u} := by
  intro B inst L v i x hv hi
  exact spec_iff_exists.1 (set_spec L v i x hv hi)

theorem set_panic_contract_holds : set_panic_contract.{u} := by
  intro B inst _ v i x h
  exact set_panic v i x h

theorem len_contract_holds : len_contract.{u} := by
  intro B inst L v
  exact ⟨v.nbits, rfl, by simp⟩

theorem is_empty_contract_holds : is_empty_contract.{u} := by
  intro B inst L v
  exact is_empty_eq L v

theorem push_contract_holds : push_contract.{u} := by
  intro B inst L v b hv hmax
  exact spec_iff_exists.1 (push_spec L v b hv hmax)

theorem push_overflow_contract_holds : push_overflow_contract.{u} := by
  intro B inst L v b h
  exact push_overflow L v b h

theorem index_contract_holds : index_contract.{u} := by
  intro B inst L v i hv
  exact index_eq L v i hv

theorem clone_contract_holds : clone_contract.{u} := by
  intro B inst L v
  exact clone_eq L v

theorem into_iter_contract_holds : into_iter_contract.{u} := by
  intro B inst L v hv
  refine ⟨_, into_iter_eq v, rfl, ⟨hv, le_refl _⟩, ?_⟩
  unfold intoIterRemaining; simp

theorem into_iter_next_contract_holds : into_iter_next_contract.{u} := by
  intro B inst L it h
  obtain ⟨⟨r, it'⟩, heq, post⟩ := spec_iff_exists.1 (next_spec L it h)
  simp only [uncurry'_pair] at post
  exact ⟨r, it', heq, post⟩

theorem into_iter_next_back_contract_holds : into_iter_next_back_contract.{u} := by
  intro B inst L it h
  obtain ⟨⟨r, it'⟩, heq, post⟩ := spec_iff_exists.1 (next_back_spec L it h)
  simp only [uncurry'_pair] at post
  exact ⟨r, it', heq, post⟩

theorem into_iter_drain_contract_holds : into_iter_drain_contract.{u} := by
  intro B inst L v hv
  exact ⟨_, into_iter_eq v, drain_into_iter L v hv⟩

end bit_vec.Proofs
