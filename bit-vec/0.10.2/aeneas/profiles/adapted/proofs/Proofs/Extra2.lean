import Proofs.Grow

/-! # Third-round adapted API theorems -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

universe u

theorem api_all_adapted : all_adapted_contract.{u} := by
  intro B inst L v hv; exact all_eq_model L v hv

theorem api_count_zeros_adapted : count_zeros_adapted_contract.{u} := by
  intro B inst L v hv hsize; exact count_zeros_eq_model L v hv hsize

theorem api_reverse_bits_adapted : reverse_bits_adapted_contract := by
  intro b
  obtain ⟨r, hr, hrv⟩ := reverse_bits_eq b
  exact ⟨r, hr, fun k hk => by rw [hrv]; simp [hk]⟩

theorem api_to_bytes_adapted : to_bytes_adapted_contract.{u} := by
  intro B inst L v hv hsize; exact to_bytes_eq L v hv hsize

theorem api_from_bytes_general_adapted : from_bytes_general_adapted_contract.{u} := by
  intro B inst L bytes
  exact ⟨fun h => from_bytes_general_spec L bytes h, fun h => from_bytes_general_overflow bytes h⟩

theorem grow_overflow {B : Type u} {inst : BitBlock B} (v : BitVec B) (n : Usize) (value : Bool)
    (h : Usize.max < v.nbits.val + n.val) :
    ∃ e, adapted.BitVec.grow_adapted inst v n value = fail e := by
  unfold adapted.BitVec.grow_adapted BitVec.ensure_invariant
  simp only [bind_ok]
  have hca := Usize.checked_add_bv_spec v.nbits n
  split at hca
  · exfalso; obtain ⟨h1, _⟩ := hca; omega
  · rename_i hn
    exact ⟨Error.panic, by simp [lift, hn, core.option.Option.expect, Result.ofOption]⟩

theorem api_grow_adapted : grow_adapted_contract.{u} := by
  intro B inst L v n value
  exact ⟨fun hv hmax => grow_eq L v hv n value hmax, fun h => grow_overflow v n value h⟩

end bit_vec.Proofs
