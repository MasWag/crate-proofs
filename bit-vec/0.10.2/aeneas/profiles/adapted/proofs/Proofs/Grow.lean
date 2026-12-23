import Proofs.FromBytes

/-! # `grow` (adapted) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem grow_loop0_noop (v : alloc.vec.Vec B) (full : B) (stop idx : Usize) (h : stop.val ≤ idx.val) :
    adapted.BitVec.grow_adapted_loop0 v full stop idx = ok v := by
  unfold adapted.BitVec.grow_adapted_loop0
  apply eq_ok_of_spec
  apply loop.spec_decr_nat (fun (_ : alloc.vec.Vec B × Usize) => 0) (fun x => x = (v, idx))
  · intro x hx; subst hx
    unfold adapted.BitVec.grow_adapted_loop0.body
    have : ¬ idx < stop := by scalar_tac
    simp [this]
  · rfl

theorem grow_loop1_spec (v : alloc.vec.Vec B) (full : B) (to_add : Usize)
    (h : v.val.length + to_add.val ≤ Usize.max) :
    adapted.BitVec.grow_adapted_loop1 v full to_add 0#usize ⦃ v2 =>
      v2.val = v.val ++ List.replicate to_add.val full ⦄ := by
  unfold adapted.BitVec.grow_adapted_loop1
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec B × Usize) => to_add.val - x.2.val)
    (fun x => x.2.val ≤ to_add.val ∧ x.1.val = v.val ++ List.replicate x.2.val full)
  · intro x hx
    obtain ⟨w, k⟩ := x
    simp only at hx
    obtain ⟨hk, hw⟩ := hx
    unfold adapted.BitVec.grow_adapted_loop1.body
    by_cases hlt : k < to_add
    · simp only [hlt, ite_true]
      have hlt' : k.val < to_add.val := by scalar_tac
      have : w.val.length < Usize.max := by rw [hw]; simp; omega
      step as ⟨w1, hw1⟩
      step as ⟨k1, hk1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [hw1, hw, hk1, List.replicate_succ', List.append_assoc]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : k.val = to_add.val := by scalar_tac
      show w.val = _
      rw [hw, this]
  · exact ⟨by simp, by simp⟩

theorem full_value_spec (value : Bool) :
    (if value then (do let t ← inst.zero; inst.coreopsbitNotInst.not t) else inst.zero) ⦃ f =>
      ∀ t, (L.toNat f).testBit t = (decide (t < L.w) && value) ⦄ := by
  cases value
  · simp only [Bool.false_eq_true, ite_false, zero_eq L, spec_ok]
    intro t; simp
  · simp only [ite_true, zero_eq L, bind_ok, not_eq L, spec_ok]
    intro t; rw [testBit_notB]; simp

theorem grow_final (v : BitVec B) (hv : Valid L v) (nn n : Usize) (hnn : nn.val = v.nbits.val + n.val)
    (value : Bool) (S2 : alloc.vec.Vec B) (hl : S2.val.length = blocksFor L.w nn.val)
    (hb : ∀ k, k < nn.val → bitAt L S2.val k = (if k < v.nbits.val then bitAt L v.storage.val k else value)) :
    BitVec.fix_last_block inst { storage := S2, nbits := nn } ⦃ v' =>
      Valid L v' ∧ model L v' = model L v ++ List.replicate n.val value ⦄ := by
  apply spec_mono (fix_last_block_spec L { storage := S2, nbits := nn } hl)
  intro v' ⟨hn', hl', hb'⟩
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by rw [hl', hn']; exact hl, fun k hk => ?_⟩
    have hk' : nn.val ≤ k := by rw [hn'] at hk; exact hk
    rw [hb']; simp [show ¬ k < nn.val by omega]
  · apply model_ext L v' _ (by simp [hn', hnn])
    intro k hk
    rw [hb', hn'] at *
    simp only [hk, decide_true, Bool.true_and]
    rw [hb k hk]
    by_cases hkn : k < v.nbits.val
    · rw [if_pos hkn, List.getElem_append_left (by simpa using hkn), model_getElem]
    · rw [if_neg hkn, List.getElem_append_right (by simp; omega)]
      simp

theorem grow_eq (v : BitVec B) (hv : Valid L v) (n : Usize) (value : Bool)
    (hmax : v.nbits.val + n.val ≤ Usize.max) :
    ∃ v', adapted.BitVec.grow_adapted inst v n value = ok v' ∧ Valid L v' ∧
      model L v' = model L v ++ List.replicate n.val value := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  suffices hs : spec (adapted.BitVec.grow_adapted inst v n value)
      (fun v' => Valid L v' ∧ model L v' = model L v ++ List.replicate n.val value) from
    spec_iff_exists.1 hs
  unfold adapted.BitVec.grow_adapted BitVec.ensure_invariant
  simp only [bind_ok]
  have hca := Usize.checked_add_bv_spec v.nbits n
  split at hca
  · rename_i nn hnn
    obtain ⟨_, hnnv, _⟩ := hca
    simp only [lift, hnn, bind_ok, core.option.Option.expect, Result.ofOption]
    apply spec_bind (blocks_for_bits_spec L nn); intro nb hnb
    apply spec_bind (full_value_spec L value); intro full hfull
    apply spec_bind (blocks_for_bits_spec L v.nbits); intro ncur hncur
    simp only [bits_eq L, bind_ok]
    have hbnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
    step as ⟨r, hr⟩
    have hrv : r.val = v.nbits.val % L.w := by rw [hr, bitsU_val]
    have hncl : ncur.val = v.storage.val.length := by rw [hncur, hv'.1]
    have hnbge : v.storage.val.length ≤ nb.val := by
      rw [hnb, hv'.1]; unfold blocksFor; exact Nat.div_le_div_right (by omega)
    apply spec_bind (Pₘ := fun (s : alloc.vec.Vec B) => s.val.length = v.storage.val.length ∧ ∀ k, bitAt L s.val k =
          (if k < v.nbits.val then bitAt L v.storage.val k else (decide (k / L.w < v.storage.val.length) && value)))
    · split
      · rename_i hpos
        have hpos' : 0 < v.nbits.val % L.w := by rw [← hrv]; scalar_tac
        apply spec_bind (mask_for_bits_spec L v.nbits); intro mask hmask
        have hmask' : L.toNat mask = 2 ^ (v.nbits.val % L.w) - 1 := by
          rw [hmask, Nat.mod_eq_of_lt (by omega : L.w - v.nbits.val % L.w < L.w)]; congr 2
          have := Nat.mod_lt v.nbits.val hw; omega
        have hlast : v.storage.val.length = v.nbits.val / L.w + 1 := by rw [hv'.1]; exact blocksFor_of_mod_pos L _ hpos'
        split
        · rename_i hval
          step as ⟨i2, hi2⟩
          have hi2l : i2.val < v.storage.length := by
            show i2.val < v.storage.val.length; rw [hi2, hncl]; omega
          step as ⟨blk, back, hblk, hback⟩
          simp only [not_eq L, bind_ok]
          obtain ⟨b1, hb1, hb1v⟩ := L.bitor_assign_ok blk (notB L mask)
          rw [hb1]; simp only [bind_ok]
          apply (spec_ok _).mpr
          have hi2v : i2.val = v.nbits.val / L.w := by rw [hi2, hncl]; omega
          refine ⟨by simp [hback], ?_⟩
          intro k
          rw [hback]
          simp only [alloc.vec.Vec.set_val_eq]
          rw [bitAt_set L _ _ _ (by rw [hi2v, hlast]; omega)]
          split
          · rename_i hk
            rw [hb1v, Nat.testBit_or, testBit_notB, hmask', Nat.testBit_two_pow_sub_one, hblk]
            have hkm : k % L.w < L.w := Nat.mod_lt _ hw
            have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
            have hnn : v.nbits.val / L.w * L.w + v.nbits.val % L.w = v.nbits.val := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod _ L.w
            rw [hi2v] at hk
            have hold : (L.toNat v.storage.val[i2.val]).testBit (k % L.w) = bitAt L v.storage.val k := by
              unfold bitAt; rw [blockVal_of_lt L _ _ (by rw [hk, hlast]; omega)]; simp [hi2v, hk]
            rw [hold]
            by_cases hkn : k < v.nbits.val
            · have : k % L.w < v.nbits.val % L.w := by
                have : k / L.w * L.w = v.nbits.val / L.w * L.w := by rw [hk]
                omega
              simp [hkn, this]
            · have : ¬ k % L.w < v.nbits.val % L.w := by
                have : k / L.w * L.w = v.nbits.val / L.w * L.w := by rw [hk]
                omega
              simp [hkn, this, hkm, hval, show k / L.w < v.storage.val.length by rw [hk, hlast]; omega]
          · rename_i hk
            split
            · rfl
            · rename_i hkn
              rw [hv'.2 k (by omega)]
              have : ¬ k / L.w < v.storage.val.length := by
                intro h; apply hk; rw [hi2v]
                have : v.nbits.val / L.w ≤ k / L.w := Nat.div_le_div_right (by omega)
                omega
              simp [this]
        · rename_i hval
          apply (spec_ok _).mpr
          refine ⟨rfl, fun k => ?_⟩
          split
          · rfl
          · rename_i hkn; rw [hv'.2 k (by omega)]; simp [hval]
      · rename_i hpos
        have hz : v.nbits.val % L.w = 0 := by rw [← hrv]; scalar_tac
        apply (spec_ok _).mpr
        refine ⟨rfl, fun k => ?_⟩
        split
        · rfl
        · rename_i hkn
          rw [hv'.2 k (by omega)]
          have hlen : v.storage.val.length * L.w = v.nbits.val := by rw [hv'.1]; exact blocksFor_of_mod_zero L _ hz
          have : ¬ k / L.w < v.storage.val.length := by
            intro h
            have := (Nat.div_lt_iff_lt_mul hw).1 h
            omega
          simp [this]
    intro S1 ⟨hS1l, hS1b⟩
    have hnbl : nb.val = blocksFor L.w nn.val := hnb
    simp only [core.cmp.min, core.cmp.OrdUsize, liftFun2, bind_ok]
    have hstopv : (core.cmp.impls.OrdUsize.min (alloc.vec.Vec.len S1) nb).val = v.storage.val.length := by
      rw [core.cmp.impls.OrdUsize.min_val]; simp only [alloc.vec.Vec.len_val]
      show min S1.val.length nb.val = _
      rw [hS1l]; omega
    rw [grow_loop0_noop _ _ _ _ (by rw [hstopv, hncl])]
    simp only [bind_ok]
    have hS1k : ∀ k, k < nn.val → k / L.w < S1.val.length →
        bitAt L S1.val k = (if k < v.nbits.val then bitAt L v.storage.val k else value) := by
      intro k _ hk
      rw [hS1b k]; split
      · rfl
      · rw [hS1l] at hk; simp [hk]
    split
    · rename_i hgt
      have hgt' : S1.val.length < nb.val := by scalar_tac
      step as ⟨to_add, hto⟩
      have hnbmax : nb.val ≤ Usize.max := by scalar_tac
      apply spec_bind (grow_loop1_spec S1 full to_add (by rw [hto]; scalar_tac))
      intro S2 hS2
      apply grow_final L v hv nn n hnnv value S2 (by rw [hS2]; simp [hto]; omega)
      intro k hk
      by_cases hkl : k / L.w < S1.val.length
      · rw [hS2, bitAt_append_of_lt L _ _ _ hkl]; exact hS1k k hk hkl
      · have hkn : ¬ k < v.nbits.val := by
          intro h; apply hkl; rw [hS1l, hv'.1]; exact div_lt_blocksFor L _ _ h
        rw [if_neg hkn, hS2]
        have hkb : k / L.w < nb.val := by rw [hnbl]; exact div_lt_blocksFor L _ _ hk
        unfold bitAt blockVal
        have hlt2 : k / L.w - S1.val.length < to_add.val := by
          rw [hto]; simp only [alloc.vec.Vec.len_val]
          have : S1.length = S1.val.length := rfl
          omega
        rw [List.getElem?_append_right (by omega), List.getElem?_replicate, if_pos hlt2]
        simp only []
        rw [hfull]; simp [Nat.mod_lt _ hw]
    · rename_i hle
      have hle' : nb.val ≤ S1.val.length := by scalar_tac
      apply grow_final L v hv nn n hnnv value S1 (by rw [hS1l, ← hnbl]; omega)
      intro k hk
      have hkl : k / L.w < S1.val.length := by
        have := div_lt_blocksFor L _ _ hk; rw [← hnbl] at this; omega
      exact hS1k k hk hkl
  · exfalso; omega

end
end bit_vec.Proofs
