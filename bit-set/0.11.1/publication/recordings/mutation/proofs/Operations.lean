import Loop
open Aeneas Aeneas.Std Result bit_set BitSetModel
namespace BitSetProofs.Mut

theorem nbits_le_max (s : set.BitSet U32) : s.bit_vec.nbits.val ≤ Usize.max := by scalar_tac

/-- `other_op` on valid sets: the result's bits are `op` of the operands' bits everywhere. -/
theorem other_op_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (a b : set.BitSet U32)
    (ha : Valid a) (hb : Valid b) (op : Op)
    (fn : core.ops.function.FnMut Unit (U32 × U32) U32)
    (hf : ∀ x y, fn.call_mut () (x,y) = ok (mergeOp op x y, ())) :
    ∃ a', set.BitSet.other_op I fn a b () = ok a' ∧ Valid a' ∧
      (∀ k, bitAt a'.bit_vec.storage.val k = opB op (bitAt a.bit_vec.storage.val k) (bitAt b.bit_vec.storage.val k)) ∧
      nbits a' = max (nbits a) (nbits b) ∧ nblocks a' = max (nblocks a) (nblocks b) := by
  unfold set.BitSet.other_op
  simp only [len_eq, bind_ok]
  obtain ⟨g, hgeq, hgi, hgn, hgb⟩ : ∃ g, (if a.bit_vec.nbits < b.bit_vec.nbits then (do
        let i2 ← b.bit_vec.nbits - a.bit_vec.nbits
        bit_vec.BitVec.grow I a.bit_vec i2 false) else ok a.bit_vec) = ok g ∧ Inv g ∧
      g.nbits.val = max a.bit_vec.nbits.val b.bit_vec.nbits.val ∧
      ∀ k, bitAt g.storage.val k = bitAt a.bit_vec.storage.val k := by
    by_cases hlt : a.bit_vec.nbits < b.bit_vec.nbits
    · have hlt' : a.bit_vec.nbits.val < b.bit_vec.nbits.val := hlt
      obtain ⟨d, hd, hdv⟩ := usub b.bit_vec.nbits a.bit_vec.nbits (by omega)
      obtain ⟨g, hg, hgn, hgi, hgb⟩ := grow_false_eq I h a.bit_vec ha d
        (by rw [hdv]; have := nbits_le_max b; omega)
      refine ⟨g, by simp [hlt, hd, hg], hgi, by rw [hgn, hdv]; omega, hgb⟩
    · have : ¬ a.bit_vec.nbits.val < b.bit_vec.nbits.val := hlt
      exact ⟨a.bit_vec, by simp [hlt], ha, by omega, fun _ => rfl⟩
  rw [hgeq]
  simp only [bind_ok]
  have hgL := hgi.len
  have hbL := hb.len
  have hLb : b.bit_vec.storage.val.length ≤ g.storage.val.length := by rw [hgL, hbL]; omega

  obtain ⟨x,y,ys,he,ht,hp⟩ := matched I h g b.bit_vec hLb
  simp only [he, bind_ok, uncurry_apply_pair]
  let pad := b.bit_vec.storage.val ++ List.replicate (g.storage.val.length - b.bit_vec.storage.val.length) 0#u32
  have hlen : pad.length = g.storage.val.length := by simp [pad]; omega
  have hpad : ∀ k, bitAt pad k = bitAt b.bit_vec.storage.val k := by
    intro k
    unfold pad
    rw [bitAt_append, bitAt_replicate_zero]
    split
    · rfl
    · rw [bitAt_of_ge _ _ (by omega)]
  have hge : b.bit_vec.nbits.val ≤ g.nbits.val := by rw [hgn]; omega
  have hmass : massert (g.nbits ≥ b.bit_vec.nbits) = ok () := by
    have : g.nbits ≥ b.bit_vec.nbits := hge
    simp [massert, this]
  rw [hmass, bind_ok]
  obtain ⟨r, hr, hrn, hrl, hrb⟩ := ok_of_spec (other_loop_spec I h op g b.bit_vec hgi hb hge
    fn hf ht pad hlen hpad g 0 (by omega) (by simpa using hp) rfl rfl (by simp))
  rw [hr, bind_ok]
  have hall : ∀ k, bitAt r.storage.val k = opB op (bitAt a.bit_vec.storage.val k) (bitAt b.bit_vec.storage.val k) := by
    intro k
    by_cases hk : k / 32 < g.storage.val.length
    · rw [hrb k hk, hgb]
    · rw [bitAt_of_ge _ _ (by omega), ← hgb, bitAt_of_ge _ _ (by omega),
        bitAt_of_ge _ _ (by omega), opB_ff]
  refine ⟨_, rfl, ⟨by rw [hrl, hrn]; exact hgL, ?_⟩, hall, ?_, ?_⟩
  · intro i hi
    simp only at hi ⊢
    rw [hrn, hgn] at hi
    rw [hall, ha.tail i (by omega), hb.tail i (by omega), opB_ff]
  · simp only [nbits, hrn]; rw [hgn]
  · simp only [nblocks, hrl, hgL, hgn, ha.len, hb.len]; omega

theorem elems_op (a b a' : set.BitSet U32)
    (ha : Valid a) (hb : Valid b) (ha' : Valid a') (op : Op)
    (hbits : ∀ k, bitAt a'.bit_vec.storage.val k = opB op (bitAt a.bit_vec.storage.val k) (bitAt b.bit_vec.storage.val k))
    (k : Nat) : k ∈ elems a' ↔ opB op (decide (k ∈ elems a)) (decide (k ∈ elems b)) = true := by
  rw [mem_elems_inv a' ha', hbits]
  have e1 : decide (k ∈ elems a) = bitAt a.bit_vec.storage.val k := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_elems_inv a ha]
  have e2 : decide (k ∈ elems b) = bitAt b.bit_vec.storage.val k := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_elems_inv b hb]
  rw [e1, e2]

end BitSetProofs.Mut
namespace BitSetSpecs
def union_with_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ a', set.BitSet.union_with I a b = ok a' ∧ Valid a' ∧
      elems a' = elems a ∪ elems b ∧ nbits a' = max (nbits a) (nbits b) ∧
      nblocks a' = max (nblocks a) (nblocks b)

def intersect_with_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ a', set.BitSet.intersect_with I a b = ok a' ∧ Valid a' ∧
      elems a' = elems a ∩ elems b ∧ nbits a' = max (nbits a) (nbits b) ∧
      nblocks a' = max (nblocks a) (nblocks b)

def difference_with_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ a', set.BitSet.difference_with I a b = ok a' ∧ Valid a' ∧
      elems a' = elems a \ elems b ∧ nbits a' = max (nbits a) (nbits b) ∧
      nblocks a' = max (nblocks a) (nblocks b)

def symmetric_difference_with_spec : Prop :=
  ∀ (I : bit_vec.BitBlock U32), LawfulU32 I → ∀ (a b : set.BitSet U32), Valid a → Valid b →
    ∃ a', set.BitSet.symmetric_difference_with I a b = ok a' ∧ Valid a' ∧
      elems a' = symmDiff (elems a) (elems b) ∧ nbits a' = max (nbits a) (nbits b) ∧
      nblocks a' = max (nblocks a) (nblocks b)

end BitSetSpecs

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem union_with : BitSetSpecs.union_with_spec := by
  intro I h a b ha hb
  obtain ⟨a', he, hv', hbits, hn, hl⟩ := other_op_eq I h a b ha hb .Or
    (set.BitSet.union_with.closure.Insts.CoreOpsFunctionFnMutPairB I) (by
      intro x y
      change set.BitSet.union_with.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut I () (x,y) = _
      simp [set.BitSet.union_with.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, h.or, mergeOp])
  refine ⟨a', he, hv', ?_, hn, hl⟩
  ext k; rw [elems_op a b a' ha hb hv' .Or hbits, Finset.mem_union]; simp [opB]

theorem intersect_with : BitSetSpecs.intersect_with_spec := by
  intro I h a b ha hb
  obtain ⟨a', he, hv', hbits, hn, hl⟩ := other_op_eq I h a b ha hb .And
    (set.BitSet.intersect_with.closure.Insts.CoreOpsFunctionFnMutPairB I) (by
      intro x y
      change set.BitSet.intersect_with.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut I () (x,y) = _
      simp [set.BitSet.intersect_with.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, h.and, mergeOp])
  refine ⟨a', he, hv', ?_, hn, hl⟩
  ext k; rw [elems_op a b a' ha hb hv' .And hbits, Finset.mem_inter]; simp [opB]

theorem difference_with : BitSetSpecs.difference_with_spec := by
  intro I h a b ha hb
  obtain ⟨a', he, hv', hbits, hn, hl⟩ := other_op_eq I h a b ha hb .AndNot
    (set.BitSet.difference_with.closure.Insts.CoreOpsFunctionFnMutPairB I) (by
      intro x y
      change set.BitSet.difference_with.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut I () (x,y) = _
      simp [set.BitSet.difference_with.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, h.not,h.and, mergeOp])
  refine ⟨a', he, hv', ?_, hn, hl⟩
  ext k; rw [elems_op a b a' ha hb hv' .AndNot hbits, Finset.mem_sdiff]; simp [opB]

theorem symmetric_difference_with : BitSetSpecs.symmetric_difference_with_spec := by
  intro I h a b ha hb
  obtain ⟨a', he, hv', hbits, hn, hl⟩ := other_op_eq I h a b ha hb .Xor
    (set.BitSet.symmetric_difference_with.closure.Insts.CoreOpsFunctionFnMutPairB I) (by
      intro x y
      change set.BitSet.symmetric_difference_with.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut I () (x,y) = _
      simp [set.BitSet.symmetric_difference_with.closure.Insts.CoreOpsFunctionFnMutPairB.call_mut, h.xor, mergeOp])
  refine ⟨a', he, hv', ?_, hn, hl⟩
  ext k; rw [elems_op a b a' ha hb hv' .Xor hbits, Finset.mem_symmDiff]
  by_cases h1 : k ∈ elems a <;> by_cases h2 : k ∈ elems b <;> simp [opB, h1, h2]

end BitSetProofs
