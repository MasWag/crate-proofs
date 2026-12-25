import Cardinality
import Execution
open Aeneas Aeneas.Std Result bit_set
namespace CountProofs
variable {t : UScalarTy} (I : bit_vec.BitBlock (UScalar t)) (h : Laws I)
  (s : set.BitSet (UScalar t)) (hv : Valid s)

include h hv in
theorem count : ∃ c, set.BitSet.count I s = ok c ∧ c.val = (members s).card := by
  have total : (0#usize).val + ((alloc.vec.Vec.deref s.bit_vec.storage).val.map pop).sum =
      (members s).card := by
    simp [alloc.vec.Vec.deref, card s hv]
  obtain ⟨u,hu,hv'⟩ := fold I h (alloc.vec.Vec.deref s.bit_vec.storage) _ 0
    (List.drop_zero) 0#usize (total.le.trans (bound s))
  refine ⟨u, ?_, hv'.trans total⟩
  simp only [set.BitSet.count, bit_vec.BitVec.blocks, core.slice.Slice.iter, bind_ok]
  exact hu

include h hv in
theorem len : ∃ c, set.BitSet.len I s = ok c ∧ c.val = (members s).card :=
  count I h s hv

include h hv in
theorem is_empty : set.BitSet.is_empty I s = ok (decide (members s = ∅)) := by
  obtain ⟨j,hj⟩ := checkAll I h (alloc.vec.Vec.deref s.bit_vec.storage) _ 0 List.drop_zero
  simp only [set.BitSet.is_empty, bit_vec.BitVec.none, bit_vec.BitVec.blocks, core.slice.Slice.iter,
    bind_ok, hj, Aeneas.Std.uncurry]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [all_zero, decide_eq_true_eq, ← Finset.card_eq_zero, card s hv]
  simp [alloc.vec.Vec.deref]

-- Same C15–C16 statements as in the adapted profile, on the release functions.
section
open BitSetModel
variable (J : bit_vec.BitBlock U32) (hj : LawfulU32 J)
  (v : set.BitSet U32) (hv' : BitSetModel.Valid v)
include hj hv'

theorem count32 : ∃ c, set.BitSet.count J v = ok c ∧ c.val = (elems v).card := by
  rw [← members32]
  exact count J (lawful hj) v (valid32 hv')

theorem len32 : ∃ c, set.BitSet.len J v = ok c ∧ c.val = (elems v).card :=
  count32 J hj v hv'

theorem is_empty32 : set.BitSet.is_empty J v = ok (decide (elems v = ∅)) := by
  rw [← members32]
  exact is_empty J (lawful hj) v (valid32 hv')

end
end CountProofs
