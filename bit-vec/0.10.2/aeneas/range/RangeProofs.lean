import IterProofs.Get
open Aeneas Aeneas.Std Result
namespace bit_vec.Proofs
open bit_vec.Spec
variable {B : Type} {inst : BitBlock B} (L : LawfulBlock inst)

theorem shared_iter (v : BitVec B) (hv : Valid L v) :
    ∃ it, SharedABitVec.Insts.CoreIterTraitsCollectIntoIteratorBoolIter.into_iter inst v = ok it ∧
      it.bit_vec = v ∧ IterValid L it ∧ iterRemaining L it = model L v :=
  by
    refine ⟨⟨v, ⟨0#usize, v.nbits⟩⟩, ?_, rfl, ⟨hv, le_refl _⟩, ?_⟩
    · simp [SharedABitVec.Insts.CoreIterTraitsCollectIntoIteratorBoolIter.into_iter,
        BitVec.iter, BitVec.ensure_invariant]
    · simp [iterRemaining]

theorem clone_iter (c : core.clone.Clone B) (it : Iter B) :
    Iter.Insts.CoreCloneClone.clone c it = ok it := by
  simp [Iter.Insts.CoreCloneClone.clone, core.clone.impls.CloneShared.clone,
    core.ops.range.Range.Insts.CoreCloneClone.clone]

theorem hint_iter (it : Iter B) (h : IterValid L it) :
    ∃ n, Iter.Insts.CoreIterTraitsIteratorIteratorBool.size_hint inst it = ok (n, some n) ∧
      n.val = (iterRemaining L it).length := by
  refine ⟨_, rfl, ?_⟩
  change it.range.end.val - it.range.start.val = _
  simp [iterRemaining, Nat.min_eq_left h.2]

theorem nth_iter (it : Iter B) (k : Usize) (h : IterValid L it) :
    ∃ r it', Iter.Insts.CoreIterTraitsIteratorIteratorBool.nth inst it k = ok (r, it') ∧
      it'.bit_vec = it.bit_vec ∧ IterValid L it' ∧
      r = (iterRemaining L it)[k.val]? ∧
      iterRemaining L it' = (iterRemaining L it).drop (k.val + 1) := by
  obtain ⟨hv, he⟩ := h
  unfold Iter.Insts.CoreIterTraitsIteratorIteratorBool.nth
    core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.nth
  split
  · rename_i hp
    let p : Usize := ⟨_, lt_trans hp it.range.end.bv.isLt⟩
    let q : Usize := ⟨_, Nat.lt_of_le_of_lt hp it.range.end.bv.isLt⟩
    refine ⟨(model L it.bit_vec)[p.val]?, {it with range := {it.range with start := q}},
      ?_, rfl, ⟨hv,he⟩, ?_, ?_⟩
    · simp [core.option.Option.and_then,
        IteratorIterBool.nth.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionBool.call_once,
        get_ok L _ _ hv, p, q, Aeneas.Std.uncurry]
    · unfold iterRemaining
      rw [List.getElem?_drop, List.getElem?_take, ite_eq_left hp]
      rfl
    · unfold iterRemaining
      rw [List.drop_drop, ← Nat.add_assoc]
      rfl
  · rename_i hp
    refine ⟨none, {it with range := {it.range with start := it.range.end}},
      by simp [core.option.Option.and_then, Aeneas.Std.uncurry], rfl, ⟨hv,he⟩, ?_, ?_⟩
    · rw [List.getElem?_eq_none (by simp [iterRemaining]; omega)]
    · unfold iterRemaining
      rw [List.drop_drop, List.drop_eq_nil_of_le (by simp),
          List.drop_eq_nil_of_le (by simp; omega)]
end bit_vec.Proofs
