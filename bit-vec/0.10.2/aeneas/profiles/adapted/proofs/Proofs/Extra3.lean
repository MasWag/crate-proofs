import Proofs.SplitOff
import Proofs.Extra2

/-! # Fourth-round adapted API theorems: `insert`, `remove`, `append`, `split_off` -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

universe u

theorem usize_add_overflow (x y : Usize) (h : Usize.max < x.val + y.val) :
    (x + y : Result Usize) = fail .integerOverflow := by
  have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by rw [Usize.max_def]; simp [Usize.numBits]
  have hp : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  have h' : 2 ^ System.Platform.numBits ≤ x.val + y.val := by omega
  simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption]
  split
  · rename_i hc; exfalso; simp [UScalar.check_bounds] at hc; obtain ⟨hc, _⟩ := hc
    simp only [HAdd.hAdd, Add.add] at h'; omega
  · rfl

theorem insert_overflow {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst) (v : BitVec B) (at_ : Usize)
    (bit : Bool) (hat : at_.val ≤ v.nbits.val) (h : v.nbits.val = Usize.max) :
    ∃ e, adapted.BitVec.insert_adapted inst v at_ bit = fail e := by
  have hw := w_pos L
  refine ⟨Error.integerOverflow, ?_⟩
  unfold adapted.BitVec.insert_adapted BitVec.ensure_invariant
  have hatle : at_ ≤ v.nbits := by scalar_tac
  simp only [massert, hatle, decide_true, ite_true, bind_ok, bits_eq L]
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  obtain ⟨r, hr, hrv⟩ := spec_iff_exists.1 (Usize.rem_spec v.nbits hnz)
  have hodd : v.nbits.val % L.w ≠ 0 := by
    rw [h]
    rcases Usize.bounds_eq with hm|hm <;> rw [hm] <;>
      rcases L.w_cases with hw'|hw'|hw'|hw' <;> rw [hw'] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have hr0 : ¬ r = 0#usize := by
    intro h0; apply hodd; rw [bitsU_val] at hrv; rw [← hrv]; scalar_tac
  rw [hr]; simp only [bind_ok]
  obtain ⟨q, hq, _⟩ := spec_iff_exists.1 (Usize.div_spec at_ hnz)
  rw [hq]; simp only [bind_ok]
  obtain ⟨m, hm, _⟩ := spec_iff_exists.1 (Usize.rem_spec at_ hnz)
  rw [hm]; simp only [bind_ok, hr0, ite_false]
  rw [usize_add_overflow _ _ (by simp; omega)]
  simp

theorem api_insert_adapted : insert_adapted_contract.{u} ∧ insert_overflow_adapted_contract.{u} := by
  refine ⟨?_, ?_⟩
  · intro B inst L v at_ bit
    refine ⟨fun hv hat hmax => insert_eq L v hv at_ bit hat hmax, fun h => ⟨Error.assertionFailure, ?_⟩⟩
    unfold adapted.BitVec.insert_adapted
    have : ¬ at_ ≤ v.nbits := by scalar_tac
    simp [massert, this]
  · intro B inst L v at_ bit hat h
    exact insert_overflow L v at_ bit hat h

theorem api_remove_adapted : remove_adapted_contract.{u} := by
  intro B inst L v at_
  refine ⟨fun hv hat => remove_eq L v hv at_ hat, fun h => ⟨Error.assertionFailure, ?_⟩⟩
  unfold adapted.BitVec.remove_adapted
  have : ¬ at_ < v.nbits := by scalar_tac
  simp [massert, this]

theorem api_split_off_adapted : split_off_adapted_contract.{u} := by
  intro B inst L v at_
  refine ⟨fun hv hat => split_off_eq L v hv at_ hat, fun h => ⟨Error.assertionFailure, ?_⟩⟩
  unfold adapted.BitVec.split_off_adapted BitVec.ensure_invariant
  have : ¬ at_.val ≤ v.nbits.val := by omega
  simp [massert, len_eq, this]

theorem append_overflow {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst) (v o : BitVec B)
    (ho : Valid L o) (h : Usize.max < v.nbits.val + o.nbits.val) :
    ∃ e, adapted.BitVec.append_adapted inst v o = fail e := by
  have hw := w_pos L
  refine ⟨Error.integerOverflow, ?_⟩
  unfold adapted.BitVec.append_adapted BitVec.ensure_invariant
  simp only [bind_ok, is_last_block_fixed_valid L o ho, massert, ite_true, len_eq, bits_eq L]
  have hbnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  obtain ⟨b1, hb1, hb1v⟩ := spec_iff_exists.1 (Usize.rem_spec v.nbits hbnz)
  rw [hb1]; simp only [bind_ok]
  obtain ⟨om, hom, homv⟩ := spec_iff_exists.1 (Usize.rem_spec o.nbits hbnz)
  rw [hom]; simp only [bind_ok]
  have hb1w : b1.val < L.w := by rw [hb1v, bitsU_val]; exact Nat.mod_lt _ hw
  have homw : om.val < L.w := by rw [homv, bitsU_val]; exact Nat.mod_lt _ hw
  have hU : 128 ≤ Usize.max := by
    rcases Usize.bounds_eq with hm|hm <;> rw [hm] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have := w_le L
  obtain ⟨i3, hi3, _⟩ := spec_iff_exists.1 (Usize.add_spec (x := b1) (y := om) (by omega))
  rw [hi3]; simp only [bind_ok]
  rw [usize_add_overflow _ _ h]
  split <;> (try split) <;> simp

theorem api_append_adapted : append_adapted_contract.{u} := by
  intro B inst L v o hv ho
  exact ⟨fun hmax => append_eq L v o hv ho hmax, fun h => append_overflow L v o ho h⟩

end bit_vec.Proofs
