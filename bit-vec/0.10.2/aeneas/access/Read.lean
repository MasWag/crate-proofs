import Proofs.Get
open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs
open bit_vec.Spec
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

def InBoundsRead (B : Type u) : Prop :=
  ∀ (s : Slice B) (j : Usize) (h : j.val < s.val.length),
    core.slice.Slice.get_unchecked (core.slice.index.SliceIndexUsizeSlice B) s j =
      ok (s.val[j.val])

theorem read_bounds (v : BitVec B) (i : Usize) (hv : Valid L v) (hi : i.val < v.nbits.val) :
    i.val / L.w < v.storage.val.length ∧ i.val % L.w < L.w := by
  rw [((valid_iff L v).mp hv).1]
  exact ⟨div_lt_blocksFor L _ _ hi, Nat.mod_lt _ (w_pos L)⟩

theorem read_bit (h : InBoundsRead B) (v : BitVec B) (i : Usize)
    (hv : Valid L v) (hi : i.val < v.nbits.val) :
    ∃ b, BitVec.get_unchecked inst v i = ok b ∧ (model L v)[i.val]? = some b := by
  refine ⟨bitAt L v.storage.val i.val, ?_, by rw [model_getElem?, ite_eq_left hi]⟩
  unfold BitVec.get_unchecked BitVec.ensure_invariant
  simp only [bind_ok,bits_eq L]
  have hnz : (bitsU L).val ≠ 0 := by simp [(w_pos L).ne']
  apply eq_ok_of_spec
  step as ⟨w, hw⟩
  step as ⟨b, hb⟩
  obtain ⟨hw',hb'⟩ := read_bounds L v i hv hi
  rw [bitsU_val] at hw hb
  rw [← hw] at hw'
  rw [← hb] at hb'
  have hs := h v.storage.deref w (by simpa [alloc.vec.Vec.deref] using hw')
  have hs' : core.slice.Slice.get_unchecked (core.slice.index.SliceIndexUsizeSlice B)
      v.storage.deref w = ok v.storage.val[w.val] := by simpa [alloc.vec.Vec.deref] using hs
  rw [hs', bind_ok]
  unfold bitAt
  rw [← hw, ← hb, blockVal_of_lt L _ _ hw']
  apply spec_iff_exists.2
  exact ⟨_, get_closure_eq L _ _ hb', rfl⟩
end bit_vec.Proofs
