import Trace
import Arithmetic

open Aeneas Aeneas.Std Result bit_set WordModel
namespace SubsetProofs
variable {t : UScalarTy}

theorem blocks (I : bit_vec.BitBlock (UScalar t)) {w : Usize} (h : Laws I w) (v : bit_vec.BitVec (UScalar t)) :
    Trace (bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator I)
      ⟨⟨alloc.vec.Vec.deref v.storage,0⟩⟩ v.storage.val := by
  suffices ∀ (s : Slice (UScalar t)) xs (i : Nat), s.val.drop i = xs →
      Trace (bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator I) ⟨⟨s,i⟩⟩ xs from
    this _ _ _ (by simp [alloc.vec.Vec.deref])
  intro s xs i hd
  induction xs generalizing i with
  | nil =>
    have hi := Nat.not_lt.mpr (List.drop_eq_nil_iff.mp hd)
    apply Trace.done ⟨⟨s,i⟩⟩
    change bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp [bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next, hi,
      core.slice.iter.IteratorSliceIter.next, core.option.OptionShared0T.cloned]
  | cons x xs ih =>
    have hi : i < s.val.length := by
      have he := congrArg List.length hd
      simp at he
      omega
    rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hd
    refine Trace.cons ⟨⟨s,i+1⟩⟩ ?_ (ih _ hd.2)
    change bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp [bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next, hi,
      core.slice.iter.IteratorSliceIter.next, core.option.OptionShared0T.cloned, h.clone]
    exact hd.1

theorem paired (xs ys : List (UScalar t)) :
    (∀ z ∈ xs.zip ys, z.1 &&& z.2 = z.1) ↔
      ∀ j, (hx : j < xs.length) → (hy : j < ys.length) → xs[j] &&& ys[j] = xs[j] := by
  constructor
  · intro h j hx hy
    have hj : j < (xs.zip ys).length := by simp [hx,hy]
    simpa only [List.getElem_zip] using h _ (List.getElem_mem hj)
  · intro h z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    simp only [List.length_zip, lt_min_iff] at hj
    simp only [List.getElem_zip]
    exact h _ hj.1 hj.2

theorem remainder (xs : List (UScalar t)) (n : Nat) :
    (∀ x ∈ xs.drop n, x = zero t) ↔
      ∀ j, n ≤ j → (h : j < xs.length) → xs[j] = zero t := by
  constructor
  · intro h j hj hx
    have hi : j - n < (xs.drop n).length := by rw [List.length_drop]; omega
    have he := h _ (List.getElem_mem hi)
    simpa only [List.getElem_drop, Nat.add_sub_of_le hj] using he
  · intro h x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    exact h _ (by omega) _

theorem generic (I : bit_vec.BitBlock (UScalar t)) (w : Usize) (h : Laws I w)
    (a b : set.BitSet (UScalar t)) (ha : Valid a) (hb : Valid b) :
    set.BitSet.is_subset I a b = ok (decide (members a ⊆ members b)) := by
  have hw : Supported t.numBits := h.width ▸ h.supported
  obtain ⟨n,hn,hv⟩ := number_blocks I w h b.bit_vec.nbits
  have hn' : n.val = b.bit_vec.storage.val.length := hv.trans hb.len.symm
  have ta := blocks I h a.bit_vec
  have tb := blocks I h b.bit_vec
  obtain ⟨z,j,hz,hzv⟩ := tested (zipped ta tb)
    (set.BitSet.is_subset.closure.Insts.CoreOpsFunctionFnMutTuplePairBool I) ()
    (fun p => p.1 &&& p.2 = p.1) (by
      rintro ⟨w1,w2⟩
      refine ⟨decide (w1 &&& w2 = w1), ?_, by simp⟩
      simp [set.BitSet.is_subset.closure.Insts.CoreOpsFunctionFnMutTuplePairBool.call_mut, h.and, h.eq])
  rw [paired] at hzv
  unfold set.BitSet.is_subset
  simp only [bit_vec.BitVec.len, hn, bind_ok, bit_vec.BitVec.blocks, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.zip.trait_default, core.iter.traits.iterator.Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, hz, Aeneas.Std.uncurry]
  cases z
  · simp only [Bool.false_eq_true, ite_false]
    congr 1
    symm
    rw [decide_eq_false_iff_not, subset_iff_bits hw a b ha hb]
    intro ⟨h1, _⟩
    exact Bool.false_ne_true (hzv.mpr h1)
  · obtain ⟨y,k,hy,hyv⟩ := tested (skipped ta n)
      (set.BitSet.is_subset.closure_1.Insts.CoreOpsFunctionFnMutTupleBBool I) ()
      (fun x => x = zero t) (by
        intro x
        refine ⟨decide (x = zero t), ?_, by simp⟩
        simp [set.BitSet.is_subset.closure_1.Insts.CoreOpsFunctionFnMutTupleBBool.call_mut, h.zero_op, h.eq])
    rw [remainder, hn'] at hyv
    simp only [ite_true, core.iter.traits.iterator.Iterator.skip.default,
      core.iter.adapters.skip.Skip.new, bind_ok, hy, Aeneas.Std.uncurry]
    congr 1
    have hzz := hzv.mp rfl
    cases y
    · symm; rw [decide_eq_false_iff_not, subset_iff_bits hw a b ha hb]
      intro ⟨_, h2⟩; exact Bool.false_ne_true (hyv.mpr h2)
    · symm; rw [decide_eq_true_iff, subset_iff_bits hw a b ha hb]
      exact ⟨hzz, hyv.mp rfl⟩


theorem raw_eq (xs : List U32) (i : Nat) : atBit xs i = BitSetModel.bitAt xs i := by
  unfold atBit BitSetModel.bitAt
  rw [show UScalarTy.U32.numBits = 32 by rfl]
  cases xs[i / 32]? <;> rfl

theorem valid_eq (s : set.BitSet U32) (hv : BitSetModel.Valid s) : Valid s :=
  ⟨hv.len, fun i hi => (raw_eq _ _).trans (hv.tail i hi)⟩

theorem members_eq (s : set.BitSet U32) : members s = BitSetModel.elems s := by
  simp only [members, BitSetModel.elems, BitSetModel.elemsBV, raw_eq]

theorem is_subset : SubsetSpecs.is_subset_spec := by
  intro I h a b ha hb
  rw [← members_eq, ← members_eq]
  exact generic I 32#usize
    ⟨rfl, Or.inr (Or.inr (Or.inl rfl)), h.bits, h.zero, h.clone, h.and, h.eq⟩
    a b (valid_eq a ha) (valid_eq b hb)

theorem is_superset : SubsetSpecs.is_superset_spec := by
  intro I h a b ha hb
  exact is_subset I h b a hb ha

/- Satisfiability witnesses follow the default profile Proofs.Words. -/
def dictionary (t : UScalarTy) (w : Usize) : bit_vec.BitBlock (UScalar t) := {
  coremarkerCopyInst := BuiltinCopy (UScalar t)
  coreopsarithAddInst := { add := fun x y => x + y }
  coreopsarithSubInst := { sub := fun x y => x - y }
  coreopsbitShlSelfUsizeSelfInst := { shl := fun x n => x <<< n }
  coreopsbitShrSelfUsizeSelfInst := { shr := fun x n => x >>> n }
  coreopsbitNotInst := { not := fun x => ok (~~~x) }
  coreopsbitBitAndInst := { bitand := fun x y => ok (x &&& y) }
  coreopsbitBitOrInst := { bitor := fun x y => ok (x ||| y) }
  coreopsbitBitXorInst := { bitxor := fun x y => ok (x ^^^ y) }
  coreopsarithRemInst := { rem := fun x y => x % y }
  coreopsbitBitOrAssignInst := { bitor_assign := fun x y => ok (x ||| y) }
  corecmpEqInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) } }
  corecmpOrdInst := {
    eqInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) } }
    partialOrdInst := { partialEqInst := { eq := fun x y => ok (decide (x = y)), ne := fun x y => ok (decide (x ≠ y)) },
                        partial_cmp := fun x y => ok (some (compare x.val y.val)) }
    cmp := fun x y => ok (compare x.val y.val) }
  corehashHashInst := { hash := fun _ _ h => ok h }
  bits := ok w
  bytes := ok (UScalar.mk (ty := .Usize) (BitVec.ofNat _ (w.val / 8)))
  from_byte := fun b => ok (UScalar.cast t b)
  count_ones := fun x => ok ⟨BitVec.ofNat _ ((List.range t.numBits).filter (fun i => x.val.testBit i)).length⟩
  count_zeros := fun x => ok ⟨BitVec.ofNat _ ((List.range t.numBits).filter (fun i => (~~~x).val.testBit i)).length⟩
  zero := ok (zero t)
  one := ok ⟨1⟩
}
theorem contracts (t : UScalarTy) (w : Usize) (hw : w.val = t.numBits) (hs : Supported w.val) :
    Contract t w := by
  refine ⟨⟨dictionary t w, hw, hs, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro I h a b ha hb
  exact ⟨generic I w h a b ha hb, generic I w h b a hb ha⟩

theorem u8_contracts : Contract .U8 8#usize :=
  contracts _ _ rfl (Or.inl rfl)

theorem u16_contracts : Contract .U16 16#usize :=
  contracts _ _ rfl (Or.inr (Or.inl rfl))

theorem u32_contracts : Contract .U32 32#usize :=
  contracts _ _ rfl (Or.inr (Or.inr (Or.inl rfl)))

theorem u64_contracts : Contract .U64 64#usize :=
  contracts _ _ rfl (Or.inr (Or.inr (Or.inr rfl)))

theorem usize_contracts : ∃ w, Contract .Usize w := by
  rcases System.Platform.numBits_eq with h | h
  · exact ⟨32#usize, contracts _ _ (by rw [UScalarTy.Usize_numBits_eq, h]; rfl)
      (Or.inr (Or.inr (Or.inl rfl)))⟩
  · exact ⟨64#usize, contracts _ _ (by rw [UScalarTy.Usize_numBits_eq, h]; rfl)
      (Or.inr (Or.inr (Or.inr rfl)))⟩

end SubsetProofs
