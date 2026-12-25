import Proofs.FromFn
namespace bit_vec.Proofs
open bit_vec.Spec
universe u

theorem set_checked : set_contract.{u} ∧ set_panic_contract.{u} :=
  ⟨set_contract_holds, set_panic_contract_holds⟩

theorem push_checked : push_contract.{u} ∧ push_overflow_contract.{u} :=
  ⟨push_contract_holds, push_overflow_contract_holds⟩

end bit_vec.Proofs
