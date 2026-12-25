import Common
open Aeneas Aeneas.Std Result bit_set WP
namespace CountProofs
variable {t : UScalarTy} (I : bit_vec.BitBlock (UScalar t)) (h : Laws I)

theorem spec_iff_exists {α} {m : Result α} {p : α → Prop} :
    spec m p ↔ ∃ v, m = ok v ∧ p v := by
  cases m <;> simp

variable (sl : Slice (UScalar t))

local notation "blocksIt" => bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator I
local notation "addFn" => set.BitSet.count.closure.Insts.CoreOpsFunctionFnMutPairUsizeBUsize I
local notation "testFn" => bit_vec.BitVec.none.closure.Insts.CoreOpsFunctionFnMutTupleBBool I

theorem exhausted (i : Nat) (he : sl.val.drop i = []) :
    bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next I ⟨⟨sl,i⟩⟩ = ok (none,⟨⟨sl,i⟩⟩) := by
  have hi := Nat.not_lt.mpr (List.drop_eq_nil_iff.mp he)
  simp [
    bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next, core.slice.iter.IteratorSliceIter.next,
    core.option.OptionShared0T.cloned, hi, Aeneas.Std.uncurry]

include h in
theorem consume (i : Nat) (x : UScalar t) (xs : List (UScalar t)) (he : sl.val.drop i = x :: xs) :
    bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next I ⟨⟨sl,i⟩⟩ = ok (some x,⟨⟨sl,i+1⟩⟩) ∧ sl.val.drop (i+1) = xs := by
  have hi : i < sl.val.length := by
    have hh := congrArg List.length he
    simp at hh
    omega
  rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at he
  refine ⟨?_,he.2⟩
  simp [
    bit_vec.Blocks.Insts.CoreIterTraitsIteratorIterator.next, core.slice.iter.IteratorSliceIter.next,
    core.option.OptionShared0T.cloned, hi, Aeneas.Std.uncurry, h.clone]
  exact he.1

include h in
theorem fold (xs : List (UScalar t)) (i : Nat) (he : sl.val.drop i = xs) (a : Usize)
    (hb : a.val + (xs.map pop).sum ≤ Usize.max) :
    ∃ u, core.iter.traits.iterator.Iterator.fold.default_loop blocksIt addFn ⟨⟨sl,i⟩⟩ () a = ok u ∧
      u.val = a.val + (xs.map pop).sum := by
  induction xs generalizing i a with
  | nil =>
    refine ⟨a,?_,by simp⟩
    unfold core.iter.traits.iterator.Iterator.fold.default_loop
    rw [loop.eq_1]
    simp only [core.iter.traits.iterator.Iterator.fold.default_loop.body,
      exhausted I sl i he, Aeneas.Std.uncurry, bind_ok]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := consume I h sl i x xs he
    obtain ⟨u,hu,hv⟩ := h.count x
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc, ← hv] at hb ⊢
    have ha : a.val + u.val ≤ Usize.max := by omega
    obtain ⟨v,had,hav⟩ := spec_iff_exists.1 (Usize.add_spec ha)
    rw [← hav] at hb ⊢
    obtain ⟨c,hc,hcv⟩ := ih _ ht v hb
    refine ⟨c,?_,hcv⟩
    unfold core.iter.traits.iterator.Iterator.fold.default_loop
    rw [loop.eq_1]
    simp only [core.iter.traits.iterator.Iterator.fold.default_loop.body,
      hn, Aeneas.Std.uncurry, bind_ok,
      set.BitSet.count.closure.Insts.CoreOpsFunctionFnMutPairUsizeBUsize.call_mut, hu, had]
    exact hc

include h in
theorem checkAll (xs : List (UScalar t)) (i : Nat) (he : sl.val.drop i = xs) :
    ∃ it, core.iter.traits.iterator.Iterator.all.default blocksIt testFn ⟨⟨sl,i⟩⟩ () =
      ok (xs.all (fun x => decide (x = zero t)), it) := by
  induction xs generalizing i with
  | nil =>
    refine ⟨⟨⟨sl,i⟩⟩,?_⟩
    rw [core.iter.traits.iterator.Iterator.all.default.eq_1]
    simp only [exhausted I sl i he, Aeneas.Std.uncurry, bind_ok, List.all_nil]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := consume I h sl i x xs he
    rw [core.iter.traits.iterator.Iterator.all.default.eq_1]
    simp only [hn, Aeneas.Std.uncurry, bind_ok, List.all_cons,
      bit_vec.BitVec.none.closure.Insts.CoreOpsFunctionFnMutTupleBBool.call_mut, h.zero_op, h.eq]
    by_cases hx : x = zero t
    · simpa [hx] using ih _ ht
    · simp [hx]

end CountProofs
