import Fold
open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs
open bit_vec.Spec
variable {B : Type} {inst : BitBlock B} (L : LawfulBlock inst)

theorem zeroSum (v : BitVec B) (hv : Valid L v) :
    (v.storage.val.map (fun b => L.w - popcount L.w (L.toNat b))).sum =
    (model L v).count false + (L.w - v.nbits.val % L.w) % L.w := by
  have total (s : List B) :
      (s.map (fun b => L.w - popcount L.w (L.toNat b))).sum +
      (s.map (fun b => popcount L.w (L.toNat b))).sum = s.length * L.w := by
    induction s with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have := popcount_le L (L.toNat x)
      omega
  have ht := total v.storage.val
  rw [(valid_iff L v |>.mp hv).1, blocksFor_mul_eq] at ht
  have hc := model_count_true L v hv
  simp only [popSum, List.take_length] at hc
  rw [count_false_eq, model_length]
  have hle := List.count_le_length (a := true) (l := model L v)
  rw [model_length] at hle
  omega

theorem ones (v : BitVec B) (hv : Valid L v) :
    ∃ c, BitVec.count_ones inst v = ok c ∧ c.val = (model L v).count true := by
  have hs := mapped L (BitVec.count_ones.closure.Insts.CoreOpsFunctionFnMutTupleBU64 inst)
    () (fun b => popcount L.w (L.toNat b)) (by
      intro b
      refine ⟨UScalar.cast .U64 (onesB L b), ?_, ?_⟩
      · simp [BitVec.count_ones.closure.Insts.CoreOpsFunctionFnMutTupleBU64.call_mut, count_ones_eq L, lift]
      · have hle : (onesB L b).val ≤ 64 := by rw [onesB_val]; exact le_trans (popcount_le L _) (w_le L)
        rw [← onesB_val]; scalar_tac)
    (alloc.vec.Vec.deref v.storage) v.storage.val 0 (by simp [alloc.vec.Vec.deref]) 0#u64
  have hc := model_count_true L v hv
  simp only [popSum, List.take_length] at hc
  have hb : (model L v).count true ≤ U64.max := by
    apply le_trans List.count_le_length
    rw [model_length]
    rcases Usize.bounds_eq with h | h <;> simp [Usize.max, U64.max, U32.max] at * <;> scalar_tac
  simp only [exactSum, show (0#u64).val = 0 by rfl, Nat.zero_add, ← hc, ite_eq_left hb] at hs
  simp only [BitVec.count_ones, BitVec.ensure_invariant, bind_ok, BitVec.blocks,
    core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default,
    core.iter.adapters.map.Map.new, core.iter.traits.iterator.Iterator.sum.default,
    U64.Insts.CoreIterTraitsAccumSumU64.sum]
  exact hs

theorem zeros (v : BitVec B) (hv : Valid L v) :
    if (model L v).count false + (L.w - v.nbits.val % L.w) % L.w ≤ U64.max then
      ∃ c, BitVec.count_zeros inst v = ok c ∧ c.val = (model L v).count false
    else BitVec.count_zeros inst v = fail .integerOverflow := by
  have hs := mapped L (BitVec.count_zeros.closure.Insts.CoreOpsFunctionFnMutTupleBU64 inst)
    () (fun b => L.w - popcount L.w (L.toNat b)) (by
      intro b
      refine ⟨UScalar.cast .U64 (zerosB L b), ?_, ?_⟩
      · simp [BitVec.count_zeros.closure.Insts.CoreOpsFunctionFnMutTupleBU64.call_mut,
          count_zeros_eq L, lift]
      · have hle : (zerosB L b).val ≤ 64 := by rw [zerosB_val]; have := w_le L; omega
        rw [← zerosB_val]; scalar_tac)
    (alloc.vec.Vec.deref v.storage) v.storage.val 0 (by simp [alloc.vec.Vec.deref]) 0#u64
  simp only [exactSum, show (0#u64).val = 0 by rfl, Nat.zero_add, zeroSum L v hv] at hs
  have hbw := bitsU_val L
  have hw := w_pos L
  have hbnz : (bitsU L).val ≠ 0 := by omega
  obtain ⟨r,hr,hrv⟩ := spec_iff_exists.1 (Usize.rem_spec v.nbits hbnz)
  have hle : r.val ≤ (bitsU L).val := by rw [hrv]; exact (Nat.mod_lt _ (by omega)).le
  obtain ⟨d,hd,hdv⟩ := spec_iff_exists.1 (Usize.sub_spec hle)
  obtain ⟨ex,he,hex⟩ := spec_iff_exists.1 (Usize.rem_spec d hbnz)
  rw [hdv.1,hrv,hbw] at hex
  have hcast : (UScalar.cast UScalarTy.U64 ex).val = ex.val := by
    have : ex.val < 64 := by rw [hex]; exact lt_of_lt_of_le (Nat.mod_lt _ hw) (w_le L)
    scalar_tac
  unfold BitVec.count_zeros BitVec.ensure_invariant
  simp only [bind_ok, bits_eq L, BitVec.len, hr, hd, he, BitVec.blocks, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.map.default, core.iter.adapters.map.Map.new,
    core.iter.traits.iterator.Iterator.sum.default,
    U64.Insts.CoreIterTraitsAccumSumU64.sum, lift]
  split <;> rename_i h
  · rw [ite_eq_left h] at hs
    obtain ⟨u,hu,hv'⟩ := hs
    erw [hu,bind_ok]
    apply spec_iff_exists.1
    step
    omega
  · rw [ite_eq_right h] at hs
    erw [hs]
    simp
end bit_vec.Proofs
