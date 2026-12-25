import Proofs.Fix

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem empty_valid (v : BitVec B) (hs : v.storage.val = []) (hn : v.nbits.val = 0) :
    Valid L v ∧ model L v = [] := by
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by have := w_pos L; simp [hs, hn, blocksFor]; omega, ?_⟩
    intro i _
    unfold bitAt; rw [blockVal_of_ge L _ _ (by simp [hs])]; simp
  · simp [model, hn]

theorem default_spec : BitVec.Insts.CoreDefaultDefault.default inst ⦃ v => Valid L v ∧ model L v = [] ⦄ := by
  unfold BitVec.Insts.CoreDefaultDefault.default
  simp only [spec_ok]
  exact empty_valid L _ (by simp) (by simp)

theorem new_general_spec : BitVec.new_general inst ⦃ v => Valid L v ∧ model L v = [] ⦄ := by
  unfold BitVec.new_general; exact default_spec L

theorem with_capacity_general_spec (c : Usize) :
    BitVec.with_capacity_general inst c ⦃ v => Valid L v ∧ model L v = [] ⦄ := by
  unfold BitVec.with_capacity_general
  apply spec_bind (blocks_for_bits_spec L c)
  intro r _
  simp only [spec_ok]
  exact empty_valid L _ (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new]) (by simp)

theorem from_elem_general_spec (len : Usize) (bit : Bool) :
    BitVec.from_elem_general inst len bit ⦃ v => Valid L v ∧ model L v = List.replicate len.val bit ⦄ := by
  have hw := w_pos L
  unfold BitVec.from_elem_general
  apply spec_bind (blocks_for_bits_spec L len)
  intro nb hnb
  -- the fill block and its bits
  have key : ∃ t, (if bit then (do let t1 ← inst.zero; inst.coreopsbitNotInst.not t1) else inst.zero) = ok t ∧
      ∀ s, s < L.w → (L.toNat t).testBit s = bit := by
    split
    · rename_i hb
      refine ⟨notB L (zeroB L), by simp [zero_eq L, not_eq L], ?_⟩
      intro s hs
      rw [testBit_notB]; simp [hs, hb]
    · rename_i hb
      refine ⟨zeroB L, zero_eq L, ?_⟩
      intro s hs; simp [hb]
  obtain ⟨t, ht, htb⟩ := key
  rw [ht]; simp only [bind_ok]
  step as ⟨vv, hvv, hvl⟩
  · exact L.clone_ok t
  · have hlen : (({ storage := vv, nbits := len } : BitVec B)).storage.val.length =
        blocksFor L.w len.val := by simp [hvv, hnb]
    apply spec_mono (fix_last_block_spec L _ hlen)
    rintro v' ⟨hn, hl, hb⟩
    simp only at hn hl hb
    refine ⟨?_, ?_⟩
    · rw [valid_iff]
      refine ⟨by rw [hl, hlen, hn], ?_⟩
      intro k hk
      rw [hb]
      have : ¬ k < len.val := by
        have : v'.nbits.val = len.val := by rw [hn]
        omega
      simp [this]
    · apply model_ext L v' _ (by simp [hn])
      intro k hk
      rw [hb]
      rw [hn] at hk
      simp only [hk, decide_true, Bool.true_and, List.getElem_replicate]
      have hkb : k / L.w < nb.val := by rw [hnb]; exact div_lt_blocksFor L _ _ hk
      unfold bitAt
      rw [blockVal_of_lt L _ _ (by simp [hvv]; exact hkb)]
      simp only [hvv, List.getElem_replicate]
      exact htb _ (Nat.mod_lt _ hw)

theorem len_eq (v : BitVec B) : BitVec.len inst v = ok v.nbits := rfl

theorem is_empty_eq (v : BitVec B) : BitVec.is_empty inst v = ok (model L v).isEmpty := by
  unfold BitVec.is_empty
  simp only [len_eq, bind_ok]
  congr 1
  by_cases h : v.nbits = 0#usize
  · have : v.nbits.val = 0 := by scalar_tac
    simp [h, model, this]
  · have : v.nbits.val ≠ 0 := by intro h'; apply h; scalar_tac
    simp [h, model, List.isEmpty_iff, this]

theorem index_eq (v : BitVec B) (i : Usize) (hv : Valid L v) :
    BitVec.Insts.CoreOpsIndexIndexUsizeBool.index inst v i =
      match (model L v)[i.val]? with
      | some b => ok b
      | none => fail Error.panic := by
  unfold BitVec.Insts.CoreOpsIndexIndexUsizeBool.index
  rw [get_ok L v i hv]
  simp only [bind_ok]
  split
  · rename_i b hb
    simp only [hb, core.option.Option.expect, Result.ofOption, bind_ok]
    cases b <;> rfl
  · rename_i hb
    simp [hb, core.option.Option.expect, Result.ofOption]

include L in
theorem clone_eq (v : BitVec B) : BitVec.Insts.CoreCloneClone.clone inst v = ok v := by
  unfold BitVec.Insts.CoreCloneClone.clone BitVec.ensure_invariant
  simp only [bind_ok]
  obtain ⟨s, hs1, hs2⟩ := spec_iff_exists.1
    (Slice.clone_spec (clone := inst.coremarkerCopyInst.cloneInst.clone) (s := v.storage.slice)
      (fun x _ => L.clone_ok x))
  simp [alloc.vec.CloneVec.clone, hs1, ← hs2]

theorem set_panic (v : BitVec B) (i : Usize) (x : Bool) (h : v.nbits.val ≤ i.val) :
    BitVec.set inst v i x = fail Error.panic := by
  unfold BitVec.set BitVec.ensure_invariant
  have : ¬ i < v.nbits := by scalar_tac
  simp only [bind_ok, this, ite_false]
  simp only [bind_tc_eq, bind_new_debug, bind_args_new]

end
end bit_vec.Proofs
