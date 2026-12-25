import Math
open Aeneas Aeneas.Std Result
namespace bit_vec.Proofs
open bit_vec.Spec
variable {B : Type} {inst : BitBlock B} (L : LawfulBlock inst)

def remaining (it : Blocks B) : List B := it.iter.slice.val.drop it.iter.i

theorem hint (inst : BitBlock B) (it : Blocks B) :
    ∃ n, Blocks.Insts.CoreIterTraitsIteratorIterator.size_hint inst it = ok (n, some n) ∧
      n.val = (remaining it).length := by
  refine ⟨_, rfl, ?_⟩
  rw [remaining, List.length_drop]
  rfl

-- Same head and tail contract as adapted Proofs/Ops4, with explicit cloning.
include L in
theorem blocks_next_eq (it : Blocks B) :
    ∃ r it', Blocks.Insts.CoreIterTraitsIteratorIterator.next inst it = ok (r, it') ∧
      r = (remaining it).head? ∧ remaining it' = (remaining it).tail := by
  unfold Blocks.Insts.CoreIterTraitsIteratorIterator.next core.slice.iter.IteratorSliceIter.next
  unfold remaining
  split
  · rename_i h
    refine ⟨some (it.iter.slice[it.iter.i]), { iter := { slice := it.iter.slice, i := it.iter.i + 1 } },
      by simp [core.option.OptionShared0T.cloned, L.clone_ok], ?_, ?_⟩
    · rw [List.head?_drop]; simp [List.getElem?_eq_getElem (show it.iter.i < it.iter.slice.val.length from h)]
      rfl
    · simp [List.tail_drop]
  · rename_i h
    refine ⟨none, { iter := it.iter }, by simp [core.option.OptionShared0T.cloned], ?_, ?_⟩
    · have : it.iter.slice.val.length ≤ it.iter.i := by
        have := h; simp only [Slice.len, not_lt] at this; scalar_tac
      simp [List.drop_eq_nil_of_le this]
    · have : it.iter.slice.val.length ≤ it.iter.i := by
        have := h; simp only [Slice.len, not_lt] at this; scalar_tac
      simp [List.drop_eq_nil_of_le this]

end bit_vec.Proofs
