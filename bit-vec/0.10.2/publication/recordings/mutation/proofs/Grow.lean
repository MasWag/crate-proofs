import Proofs.Push

/-! # `grow` on release storage -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)


theorem grow_loop0_noop (v : alloc.vec.Vec B) (full : B) (stop idx : Usize) (h : stop.val ≤ idx.val) :
    BitVec.grow_loop {start := idx, «end» := stop} v full = ok v := by
  let r : core.ops.range.Range Usize := ⟨idx, stop⟩
  obtain ⟨⟨o, r'⟩, heq, post⟩ := spec_iff_exists.1
    (core.iter.range.IteratorRange.next_Usize_none_spec r h)
  simp only [uncurry'_pair] at post
  rw [post.1, post.2] at heq
  unfold BitVec.grow_loop
  apply eq_ok_of_spec
  apply loop.spec_decr_nat (fun (_ : core.ops.range.Range Usize × alloc.vec.Vec B) => 0)
    (fun x => x = (r, v))
  · intro x hx; subst hx
    simp [BitVec.grow_loop.body, heq]
  · rfl

theorem extend_spec (v : alloc.vec.Vec B) (full : B) (n : Usize)
    (h : v.val.length + n.val ≤ Usize.max) :
    (do
      let rn ← core.iter.sources.repeat_n.repeat_n inst.coremarkerCopyInst.cloneInst full n
      alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend alloc.alloc.Global
        (core.iter.traits.collect.IntoIterator.Blanket
          (core.iter.sources.repeat_n.RepeatN.Insts.CoreIterTraitsIteratorIterator
            inst.coremarkerCopyInst.cloneInst)) v rn) ⦃ v' =>
        v'.val = v.val ++ List.replicate n.val full ⦄ := by
  unfold core.iter.sources.repeat_n.repeat_n alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
  simp only [bind_ok, dite_eq_left (show (v.val ++ List.replicate n.val full).length ≤ Usize.max by simpa using h),
    spec_ok, alloc.vec.Vec.from_val]

theorem full_value_spec (value : Bool) :
    (if value then (do let t ← inst.zero; inst.coreopsbitNotInst.not t) else inst.zero) ⦃ f =>
      ∀ t, (L.toNat f).testBit t = (decide (t < L.w) && value) ⦄ := by
  cases value
  · simp only [Bool.false_eq_true, ite_false, zero_eq L, spec_ok]
    intro t; simp
  · simp only [ite_true, zero_eq L, bind_ok, not_eq L, spec_ok]
    intro t; rw [testBit_notB]; simp

theorem grow_final (v : BitVec B) (_hv : Valid L v) (nn n : Usize) (hnn : nn.val = v.nbits.val + n.val)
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
    · rw [ite_eq_left hkn, List.getElem_append_left (by simpa using hkn), model_getElem]
    · rw [ite_eq_right hkn, List.getElem_append_right (by simp; omega)]
      simp

theorem mask_for_bits_spec (n : Usize) :
    mask_for_bits inst n ⦃ m => L.toNat m = 2 ^ (L.w - (L.w - n.val % L.w) % L.w) - 1 ⦄ := by
  have hw := w_pos L
  unfold mask_for_bits
  simp only [zero_eq L, not_eq L, bits_eq L, bind_ok]
  have hbw : (bitsU L).val = L.w := bitsU_val L
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hs : i3.val = (L.w - n.val % L.w) % L.w := by rw [hi3, hi2, hi1, hbw]
  have hslt : i3.val < L.w := by rw [hs]; exact Nat.mod_lt _ hw
  apply spec_mono (shr_spec L _ i3 hslt)
  intro m hm
  rw [hm, toNat_notB, toNat_zeroB, Nat.sub_zero, ← hs]
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  simp only [decide_eq_decide]; omega

theorem grow_eq (v : BitVec B) (hv : Valid L v) (n : Usize) (value : Bool)
    (hmax : v.nbits.val + n.val ≤ Usize.max) :
    ∃ v', BitVec.grow inst v n value = ok v' ∧ Valid L v' ∧
      model L v' = model L v ++ List.replicate n.val value := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  suffices hs : spec (BitVec.grow inst v n value)
      (fun v' => Valid L v' ∧ model L v' = model L v ++ List.replicate n.val value) from
    spec_iff_exists.1 hs
  unfold BitVec.grow BitVec.ensure_invariant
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
    simp only [core.cmp.min, liftFun2, bind_ok]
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
      obtain ⟨S2, hext, hS2⟩ := spec_iff_exists.1 (extend_spec (inst := inst) S1 full to_add (by rw [hto]; scalar_tac))
      simp only [core.iter.sources.repeat_n.repeat_n, bind_ok] at hext ⊢
      rw [hext, bind_ok]
      apply grow_final L v hv nn n hnnv value S2 (by rw [hS2]; simp [hto]; omega)
      intro k hk
      by_cases hkl : k / L.w < S1.val.length
      · rw [hS2, bitAt_append_of_lt L _ _ _ hkl]; exact hS1k k hk hkl
      · have hkn : ¬ k < v.nbits.val := by
          intro h; apply hkl; rw [hS1l, hv'.1]; exact div_lt_blocksFor L _ _ h
        rw [ite_eq_right hkn, hS2]
        have hkb : k / L.w < nb.val := by rw [hnbl]; exact div_lt_blocksFor L _ _ hk
        unfold bitAt blockVal
        have hlt2 : k / L.w - S1.val.length < to_add.val := by
          rw [hto]; simp only [alloc.vec.Vec.len_val]
          have : S1.length = S1.val.length := rfl
          omega
        rw [List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left hlt2]
        simp only []
        rw [hfull]; simp [Nat.mod_lt _ hw]
    · rename_i hle
      have hle' : nb.val ≤ S1.val.length := by scalar_tac
      simp only [bind_ok]
      apply grow_final L v hv nn n hnnv value S1 (by rw [hS1l, ← hnbl]; omega)
      intro k hk
      have hkl : k / L.w < S1.val.length := by
        have := div_lt_blocksFor L _ _ hk; rw [← hnbl] at this; omega
      exact hS1k k hk hkl
  · exfalso; omega

end
universe u
theorem grow_overflow {B : Type u} {inst : BitBlock B} (v : BitVec B) (n : Usize) (value : Bool)
    (h : Usize.max < v.nbits.val + n.val) :
    ∃ e, BitVec.grow inst v n value = fail e := by
  unfold BitVec.grow BitVec.ensure_invariant
  simp only [bind_ok]
  have hca := Usize.checked_add_bv_spec v.nbits n
  split at hca
  · exfalso; obtain ⟨h1, _⟩ := hca; omega
  · rename_i hn
    exact ⟨Error.panic, by simp [lift, hn, core.option.Option.expect, Result.ofOption]⟩

def grow_release_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst)
    (v : BitVec B) (n : Usize) (value : Bool),
    (Valid L v → v.nbits.val + n.val ≤ Usize.max →
      ∃ v', BitVec.grow inst v n value = ok v' ∧ Valid L v' ∧
        model L v' = model L v ++ List.replicate n.val value) ∧
    (Usize.max < v.nbits.val + n.val →
      ∃ e, BitVec.grow inst v n value = fail e)

theorem api_grow_release : grow_release_contract.{u} := by
  intro B inst L v n value
  exact ⟨fun hv hmax => grow_eq L v hv n value hmax, fun h => grow_overflow v n value h⟩

end bit_vec.Proofs
