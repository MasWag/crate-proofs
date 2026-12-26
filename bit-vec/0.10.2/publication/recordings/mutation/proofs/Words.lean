import Bodies
open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs
open bit_vec.Spec
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem after_clear (v : BitVec B) (hv : Valid L v) (st : alloc.vec.Vec B)
    (hs : st.val = v.storage.val.map (fun _ => zeroB L)) :
    Valid L {v with storage := st} ∧
      model L {v with storage := st} = List.replicate v.nbits.val false := by
  obtain ⟨h1,h2⟩ := map_model_nofix L v hv (fun _ => zeroB L) (fun _ => false) rfl
    (by intro x t _; simp) {v with storage := st} hs rfl
  exact ⟨h1, by rw [h2]; simp [List.map_const']⟩

theorem after_set (v : BitVec B) (hv : Valid L v) (st : alloc.vec.Vec B)
    (hs : st.val = v.storage.val.map (fun _ => notB L (zeroB L))) :
    BitVec.fix_last_block inst {v with storage := st} ⦃ v' => Valid L v' ∧
      model L v' = List.replicate v.nbits.val true ⦄ := by
  apply spec_mono (map_fix_model L v hv (fun _ => notB L (zeroB L)) (fun _ => true)
    ?_ {v with storage := st} hs rfl)
  · rintro v' ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]; simp [List.map_const']⟩
  · intro x t ht; rw [testBit_notB]; simp [ht]

theorem clear_spec (v : BitVec B) (hv : Valid L v) :
    ∃ v', BitVec.clear inst v = ok v' ∧ Valid L v' ∧
      model L v' = List.replicate v.nbits.val false := by
  unfold BitVec.clear BitVec.ensure_invariant
  simp only [bind_ok, MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut, Aeneas.Std.uncurry]
  obtain ⟨r,hr,hs⟩ := spec_iff_exists.1 (clear_words L v.storage.slice)
  rw [hr,bind_ok]
  exact ⟨_, rfl, after_clear L v hv _ hs⟩

theorem set_all_spec (v : BitVec B) (hv : Valid L v) :
    ∃ v', BitVec.set_all inst v = ok v' ∧ Valid L v' ∧
      model L v' = List.replicate v.nbits.val true := by
  unfold BitVec.set_all BitVec.ensure_invariant
  simp only [bind_ok, MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut, Aeneas.Std.uncurry]
  obtain ⟨r,hr,hs⟩ := spec_iff_exists.1 (set_all_words L v.storage.slice)
  rw [hr,bind_ok]
  exact spec_iff_exists.1 (after_set L v hv _ hs)

theorem negate_spec (v : BitVec B) (hv : Valid L v) :
    ∃ v', BitVec.negate inst v = ok v' ∧ Valid L v' ∧
      model L v' = (model L v).map not := by
  unfold BitVec.negate BitVec.ensure_invariant
  simp only [bind_ok, MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut, Aeneas.Std.uncurry]
  obtain ⟨r,hr,hs⟩ := spec_iff_exists.1 (negate_words L v.storage.slice)
  rw [hr,bind_ok]
  apply spec_iff_exists.1
  apply map_fix_model L v hv (notB L) not ?_ {v with storage := ⟨r.slice⟩} hs rfl
  intro x t ht; rw [testBit_notB]; simp [ht]

theorem fill_spec (v : BitVec B) (bit : Bool) (hv : Valid L v) :
    ∃ v', BitVec.fill inst v bit = ok v' ∧ Valid L v' ∧
      model L v' = List.replicate v.nbits.val bit := by
  unfold BitVec.fill BitVec.ensure_invariant
  cases bit <;> simp only [bind_ok, MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    alloc.vec.Vec.deref_mut, core.slice.Slice.iter_mut, Aeneas.Std.uncurry,
    Bool.false_eq_true, ite_false, ite_true, zero_eq L, not_eq L]
  · obtain ⟨⟨r,k⟩,hr,hs⟩ := spec_iff_exists.1 (fill_words (zeroB L) v.storage.slice)
    rw [hr,bind_ok]
    exact ⟨_, rfl, after_clear L v hv _ hs⟩
  · obtain ⟨⟨r,k⟩,hr,hs⟩ := spec_iff_exists.1 (fill_words (notB L (zeroB L)) v.storage.slice)
    rw [hr,bind_ok]
    exact spec_iff_exists.1 (after_set L v hv _ hs)
end bit_vec.Proofs
