import Proofs.Binop

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u v
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem process_len_fail {F : Type v} (fm : core.ops.function.FnMut F (B × B) B)
    (v o : BitVec B) (hn : v.nbits ≠ o.nbits) (op : F) (tail : Bool) :
    adapted.BitVec.process_adapted inst fm v o op tail = fail Error.assertionFailure := by
  unfold adapted.BitVec.process_adapted
  simp [len_eq, massert, hn]

/-- Shape of the wrappers `or/xor/nand/nor/xnor`: pre- and post-assertion. -/
theorem wrap_post {F : Type v} (fm : core.ops.function.FnMut F (B × B) B) (g : B → B → B)
    (h : Bool → Bool → Bool) (hop : ∀ c a b, fm.call_mut c (a, b) = ok (g a b, c))
    (hg : ∀ x y t, t < L.w → (L.toNat (g x y)).testBit t = h ((L.toNat x).testBit t) ((L.toNat y).testBit t))
    (tail : Bool) (htail : tail = false → h false false = false) (op : F)
    (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) :
    (v.nbits = o.nbits →
      ∃ changed v', (do
          BitVec.ensure_invariant inst v
          let b ← BitVec.is_last_block_fixed inst o
          massert b
          let (result, self1) ← adapted.BitVec.process_adapted inst fm v o op tail
          let b1 ← BitVec.is_last_block_fixed inst self1
          massert b1
          ok (result, self1)) = ok (changed, v') ∧ Valid L v' ∧
        model L v' = List.zipWith h (model L v) (model L o) ∧
        changed = decide (model L v' ≠ model L v)) ∧
    (v.nbits ≠ o.nbits → ∃ e, (do
          BitVec.ensure_invariant inst v
          let b ← BitVec.is_last_block_fixed inst o
          massert b
          let (result, self1) ← adapted.BitVec.process_adapted inst fm v o op tail
          let b1 ← BitVec.is_last_block_fixed inst self1
          massert b1
          ok (result, self1)) = fail e) := by
  refine ⟨?_, ?_⟩
  · intro hn
    obtain ⟨⟨c, v'⟩, heq, post⟩ := spec_iff_exists.1 (process_spec L fm g h hop hg tail htail v o hv ho hn op)
    simp only [uncurry'_pair] at post
    refine ⟨c, v', ?_, post⟩
    simp [BitVec.ensure_invariant, is_last_block_fixed_valid L o ho, massert, heq,
      is_last_block_fixed_valid L v' post.1]
  · intro hn
    exact ⟨Error.assertionFailure, by simp [BitVec.ensure_invariant, is_last_block_fixed_valid L o ho, massert,
      process_len_fail fm v o hn]⟩

theorem wrap_nopost {F : Type v} (fm : core.ops.function.FnMut F (B × B) B) (g : B → B → B)
    (h : Bool → Bool → Bool) (hop : ∀ c a b, fm.call_mut c (a, b) = ok (g a b, c))
    (hg : ∀ x y t, t < L.w → (L.toNat (g x y)).testBit t = h ((L.toNat x).testBit t) ((L.toNat y).testBit t))
    (hf : h false false = false) (op : F)
    (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) :
    (v.nbits = o.nbits →
      ∃ changed v', (do
          BitVec.ensure_invariant inst v
          let b ← BitVec.is_last_block_fixed inst o
          massert b
          adapted.BitVec.process_adapted inst fm v o op false) = ok (changed, v') ∧ Valid L v' ∧
        model L v' = List.zipWith h (model L v) (model L o) ∧
        changed = decide (model L v' ≠ model L v)) ∧
    (v.nbits ≠ o.nbits → ∃ e, (do
          BitVec.ensure_invariant inst v
          let b ← BitVec.is_last_block_fixed inst o
          massert b
          adapted.BitVec.process_adapted inst fm v o op false) = fail e) := by
  refine ⟨?_, ?_⟩
  · intro hn
    obtain ⟨⟨c, v'⟩, heq, post⟩ := spec_iff_exists.1 (process_spec L fm g h hop hg false (fun _ => hf) v o hv ho hn op)
    simp only [uncurry'_pair] at post
    refine ⟨c, v', ?_, post⟩
    simp [BitVec.ensure_invariant, is_last_block_fixed_valid L o ho, massert, heq]
  · intro hn
    exact ⟨Error.assertionFailure, by simp [BitVec.ensure_invariant, is_last_block_fixed_valid L o ho, massert,
      process_len_fail fm v o hn]⟩

theorem tb_not (x : B) (t : Nat) (ht : t < L.w) : (L.toNat (notB L x)).testBit t = !(L.toNat x).testBit t := by
  rw [testBit_notB]; simp [ht]

end

universe u
open bit_vec.Spec

theorem or_adapted_contract_holds : or_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.or_adapted
  exact wrap_post L _ (orB L) (· || ·) (by intro c a b; simp [adapted.BitVec.or_adapted.closure.Insts.CoreOpsFunctionFnMutPairB, adapted.BitVec.or_adapted.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, or_eq L])
    (by intro x y t _; simp [Nat.testBit_or]) false (fun _ => rfl) () v o hv ho

theorem union_adapted_contract_holds : union_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.union_adapted
  exact or_adapted_contract_holds inst L v o hv ho

theorem and_adapted_contract_holds : and_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.and_adapted
  exact wrap_nopost L _ (andB L) (· && ·) (by intro c a b; simp [adapted.BitVec.and_adapted.closure.Insts.CoreOpsFunctionFnMutPairB, adapted.BitVec.and_adapted.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, and_eq L])
    (by intro x y t _; simp [Nat.testBit_and]) rfl () v o hv ho

theorem intersect_adapted_contract_holds : intersect_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.intersect_adapted
  exact and_adapted_contract_holds inst L v o hv ho

theorem difference_adapted_contract_holds : difference_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.difference_adapted
  exact wrap_nopost L _ (fun a b => andB L a (notB L b)) (fun a b => a && !b)
    (by intro c a b; simp [adapted.BitVec.difference_adapted.closure.Insts.CoreOpsFunctionFnMutPairB, adapted.BitVec.difference_adapted.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, and_eq L, not_eq L])
    (by intro x y t ht; simp only [toNat_andB, Nat.testBit_and, tb_not L _ _ ht]) rfl () v o hv ho

theorem xor_adapted_contract_holds : xor_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.xor_adapted
  exact wrap_post L _ (xorB L) (· ^^ ·) (by intro c a b; simp [adapted.BitVec.xor_adapted.closure.Insts.CoreOpsFunctionFnMutPairB, adapted.BitVec.xor_adapted.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, xor_eq L])
    (by intro x y t _; simp [Nat.testBit_xor]) false (fun _ => rfl) () v o hv ho

theorem nand_adapted_contract_holds : nand_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.nand_adapted
  exact wrap_post L _ (fun a b => notB L (andB L a b)) (fun a b => !(a && b))
    (by intro c a b; simp [adapted.BitVec.nand_adapted.closure.Insts.CoreOpsFunctionFnMutPairB, adapted.BitVec.nand_adapted.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, and_eq L, not_eq L])
    (by intro x y t ht; rw [tb_not L _ _ ht, toNat_andB, Nat.testBit_and]) true (by simp) () v o hv ho

theorem nor_adapted_contract_holds : nor_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.nor_adapted
  exact wrap_post L _ (fun a b => notB L (orB L a b)) (fun a b => !(a || b))
    (by intro c a b; simp [adapted.BitVec.nor_adapted.closure.Insts.CoreOpsFunctionFnMutPairB, adapted.BitVec.nor_adapted.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, or_eq L, not_eq L])
    (by intro x y t ht; rw [tb_not L _ _ ht, toNat_orB, Nat.testBit_or]) true (by simp) () v o hv ho

theorem xnor_adapted_contract_holds : xnor_adapted_contract.{u} := by
  intro B inst L v o hv ho
  unfold adapted.BitVec.xnor_adapted
  exact wrap_post L _ (fun a b => notB L (xorB L a b)) (fun a b => !(a ^^ b))
    (by intro c a b; simp [adapted.BitVec.xnor_adapted.closure.Insts.CoreOpsFunctionFnMutPairB, adapted.BitVec.xnor_adapted.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, xor_eq L, not_eq L])
    (by intro x y t ht; rw [tb_not L _ _ ht, toNat_xorB, Nat.testBit_xor]) true (by simp) () v o hv ho

end bit_vec.Proofs
