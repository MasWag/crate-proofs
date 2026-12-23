import Proofs.FromFn

/-!
# Per-API theorems (default profile)

Where an API has both a success contract and a documented-panic contract in
`Specs.lean`, the API theorem is their conjunction; otherwise it restates the
single contract.  Every statement is exactly a `Specs.lean` proposition.

`set`, `push` and `from_fn_general` are proved in `Proofs.Set`, `Proofs.Push`
and `Proofs.FromFn` against the unchanged release bodies, but those bodies
reach `core::fmt::Debug for usize` through a formatted panic message, which the
Aeneas backend types with the axiom `core.fmt.Formatter`.  They therefore do not
pass the three-axiom audit and are not listed here; the adapted profile proves
message-free copies instead.
-/

namespace bit_vec.Proofs
open bit_vec.Spec

universe u v

theorem api_new_general : new_general_contract.{u} := new_general_contract_holds
theorem api_default : default_contract.{u} := default_contract_holds
theorem api_with_capacity_general : with_capacity_general_contract.{u} :=
  with_capacity_general_contract_holds
theorem api_from_elem_general : from_elem_general_contract.{u} := from_elem_general_contract_holds
theorem api_blocks : blocks_contract.{u} := blocks_contract_holds
theorem api_storage : storage_contract.{u} := storage_contract_holds
theorem api_get : get_contract.{u} := get_contract_holds
theorem api_len : len_contract.{u} := len_contract_holds
theorem api_is_empty : is_empty_contract.{u} := is_empty_contract_holds
theorem api_index : index_contract.{u} := index_contract_holds
theorem api_clone : clone_contract.{u} := clone_contract_holds
theorem api_into_iter : into_iter_contract.{u} ∧ into_iter_drain_contract.{u} :=
  ⟨into_iter_contract_holds, into_iter_drain_contract_holds⟩
theorem api_into_iter_next : into_iter_next_contract.{u} := into_iter_next_contract_holds
theorem api_into_iter_next_back : into_iter_next_back_contract.{u} := into_iter_next_back_contract_holds

end bit_vec.Proofs
