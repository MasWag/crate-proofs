import Model
open Aeneas Aeneas.Std Result WP
open BitSetModel bit_set
namespace Shrink
theorem ex_of_spec {α} {m : Result α} {p : α → Prop} (h : spec m p) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret r => exact ⟨r, rfl, (spec_ok r).mp h⟩
  | vis i k => exact absurd h (by cases i; simp [spec_vis] )
  | div => exact absurd h (by simp [spec_div])


noncomputable abbrev countFrom (I : bit_vec.BitBlock U32) (s : Slice U32) :=
  bit_set.core.iter.traits.iterator.Iterator.count.default
    (bit_set.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator
      (bit_set.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
        (bit_set.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT U32))
      (set.BitSet.shrink_to_fit.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1BBool I))
    ⟨⟨⟨s,0⟩⟩,(),false⟩

theorem scan (I : bit_vec.BitBlock U32) (hI : LawfulU32 I)
    (s : Slice U32) (l : List U32) (h : s.val.reverse = l) :
    ∃ n, countFrom I s = ok n ∧ n.val ≤ l.length ∧
      (∀ k < n.val, l[k]! = 0#u32) ∧ (n.val < l.length → l[n.val]! ≠ 0#u32) := by
  have hl : l.length ≤ Usize.max := by rw [← h,List.length_reverse]; exact s.property
  induction l generalizing s with
  | nil =>
    refine ⟨0#usize, ?_, by simp, by simp, by simp⟩
    unfold countFrom
    rw [bit_set.core.iter.traits.iterator.Iterator.count.default.eq_1]
    simp [bit_set.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
      Aeneas.Std.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      bit_set.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT,
      bit_set.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back,
      h, Aeneas.Std.uncurry]
  | cons x xs ih =>
    have hx : xs.length ≤ Usize.max := by simp at hl; omega
    let s' := Slice.from xs.reverse (by simpa using hx)
    obtain ⟨n,hn,hnle,hnz,hnn⟩ := ih s' (by simp [s']) hx
    unfold countFrom
    rw [bit_set.core.iter.traits.iterator.Iterator.count.default.eq_1]
    simp only [bit_set.core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next,
      Aeneas.Std.core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      bit_set.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT,
      bit_set.core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back,
      h, Aeneas.Std.uncurry, hx, Nat.zero_le, and_self, _root_.dite_true, bind_ok, ite_false,
      Bool.false_eq_true, set.BitSet.shrink_to_fit.closure.Insts.CoreOpsFunctionFnMutTupleShared0Shared1BBool.call_mut,
      hI.zero,hI.eq]
    by_cases hz : x = 0#u32
    · obtain ⟨m,hm,hmv⟩ := ex_of_spec (Usize.add_spec (x := n) (y := 1#usize)
        (by simp at hl ⊢; omega))
      simp at hmv
      refine ⟨m, ?_, by simp; omega, ?_, ?_⟩
      · simp only [hz, decide_true, ite_true, bind_ok]
        change (do let v ← countFrom I s'; v + 1#usize) = ok m
        rw [hn,bind_ok,hm]
      · intro k hk
        cases k with
        | zero => simpa using hz
        | succ k => simpa using hnz k (by omega)
      · intro hk
        rw [hmv]
        simpa using hnn (by simp at hk; omega)
    · refine ⟨0#usize, ?_, by simp, by simp, by simpa using hz⟩
      simp [hz]
end Shrink
