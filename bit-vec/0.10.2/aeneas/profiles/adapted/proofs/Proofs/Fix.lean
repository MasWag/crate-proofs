import Proofs.Set

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem blocksFor_mul_le (n : Nat) : n ≤ blocksFor L.w n * L.w := by
  unfold blocksFor
  rcases L.w_cases with hw|hw|hw|hw <;> rw [hw] <;> omega

theorem blocksFor_of_mod_zero (n : Nat) (h : n % L.w = 0) : blocksFor L.w n * L.w = n := by
  unfold blocksFor
  rcases L.w_cases with hw|hw|hw|hw <;> rw [hw] at h ⊢ <;> omega

theorem blocksFor_of_mod_pos (n : Nat) (h : 0 < n % L.w) : blocksFor L.w n = n / L.w + 1 := by
  unfold blocksFor
  rcases L.w_cases with hw|hw|hw|hw <;> rw [hw] at h ⊢ <;> omega

/-- `fix_last_block` clears exactly the storage bits at positions `≥ nbits`. -/
theorem fix_last_block_spec (v : BitVec B) (hlen : v.storage.val.length = blocksFor L.w v.nbits.val) :
    BitVec.fix_last_block inst v ⦃ v' => v'.nbits = v.nbits ∧
      v'.storage.val.length = v.storage.val.length ∧
      ∀ k, bitAt L v'.storage.val k = (decide (k < v.nbits.val) && bitAt L v.storage.val k) ⦄ := by
  have hw := w_pos L
  unfold BitVec.fix_last_block BitVec.last_block_mut_with_mask BitVec.len
  simp only [bind_ok, bits_eq L, one_eq L]
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  step as ⟨e, e_post⟩
  have ee : e.val = v.nbits.val % L.w := by rw [e_post, bitsU_val]
  split
  · rename_i he
    have he' : 0 < e.val := by scalar_tac
    have hel : e.val < L.w := by rw [ee]; exact Nat.mod_lt _ hw
    obtain ⟨f, hf, hfv⟩ := L.shl_ok (oneB L) e hel
    have hf2 := shl_one_toNat L e hel f hfv
    simp only [hf, bind_ok]
    have h1 : L.toNat (oneB L) ≤ L.toNat f := by rw [hf2, toNat_oneB]; exact Nat.one_le_two_pow
    obtain ⟨m, hm, hmv⟩ := L.sub_ok f (oneB L) h1
    simp only [hm, bind_ok]
    have hblk := blocksFor_of_mod_pos L v.nbits.val (by rw [← ee]; exact he')
    have hlpos : 0 < v.storage.val.length := by simp [hlen, hblk]
    step as ⟨j, j_post⟩
    have hjl0 : j.val < v.storage.length := by
      have : j.val = v.storage.length - 1 := by scalar_tac
      simp only [alloc.vec.Vec.length] at *; omega
    apply spec_bind (alloc.vec.Vec.index_mut_usize_spec v.storage j hjl0)
    rintro ⟨lb, back⟩ ⟨hlb, hback⟩
    simp only [and_eq L, hback]
    simp
    have hj : j.val = v.nbits.val / L.w := by
      have : j.val = v.storage.length - 1 := by scalar_tac
      rw [this]; simp [hlen, hblk]
    have hjl : j.val < v.storage.val.length := by rw [hj, hlen, hblk]; omega
    intro k
    rw [bitAt_set L _ _ _ hjl]
    split
    · rename_i hk
      rw [toNat_andB, Nat.testBit_and, hmv, hf2, toNat_oneB, Nat.testBit_two_pow_sub_one, hlb]
      unfold bitAt
      rw [hk, blockVal_of_lt L _ _ hjl]
      have : (decide (k % L.w < e.val)) = decide (k < v.nbits.val) := by
        rw [ee]
        apply decide_eq_decide.2
        have := Nat.div_add_mod k L.w
        have := Nat.div_add_mod v.nbits.val L.w
        rw [hj] at hk
        constructor
        · intro h; nlinarith [hk]
        · intro h
          by_contra h2
          have : k ≥ L.w * (k / L.w) + v.nbits.val % L.w := by omega
          rw [hk] at this; omega
      rw [this, Bool.and_comm]
    · rename_i hk
      by_cases hkn : k < v.nbits.val
      · simp [hkn]
      · have : bitAt L v.storage.val k = false := by
          unfold bitAt
          have : k / L.w ≥ v.storage.val.length := by
            rw [hlen, hblk]
            have : k / L.w ≥ v.nbits.val / L.w := Nat.div_le_div_right (by omega)
            rw [hj] at hk; omega
          rw [blockVal_of_ge L _ _ this]; simp
        simp [hkn, this]
  · rename_i he
    have he' : e.val = 0 := by scalar_tac
    simp
    intro k hk
    by_contra hkn
    have : bitAt L v.storage.val k = false := by
      apply bitAt_ge_len
      rw [hlen, blocksFor_of_mod_zero L _ (by rw [← ee]; exact he')]; omega
    rw [this] at hk; exact absurd hk (by simp)

end
end bit_vec.Proofs
