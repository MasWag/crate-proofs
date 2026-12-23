import Proofs.MapLoop

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem bitAt_map (s : List B) (g : B → B) (k : Nat) (hk : k / L.w < s.length) :
    bitAt L (s.map g) k = (L.toNat (g (s[k / L.w]'hk))).testBit (k % L.w) := by
  unfold bitAt
  rw [blockVal_of_lt L _ _ (by simpa using hk)]
  simp

/-- After mapping every block by `g` and fixing the last block, the model is
    `f` applied pointwise, provided `g` acts bitwise as `f` on in-range bits. -/
theorem map_fix_model (v : BitVec B) (hv : Valid L v) (g : B → B) (f : Bool → Bool)
    (hg : ∀ x t, t < L.w → (L.toNat (g x)).testBit t = f ((L.toNat x).testBit t))
    (v1 : BitVec B) (h1 : v1.storage.val = v.storage.val.map g) (hn1 : v1.nbits = v.nbits) :
    BitVec.fix_last_block inst v1 ⦃ v' => Valid L v' ∧ model L v' = (model L v).map f ⦄ := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have hlen : v1.storage.val.length = blocksFor L.w v1.nbits.val := by
    rw [h1, hn1, List.length_map, hv'.1]
  apply spec_mono (fix_last_block_spec L v1 hlen)
  rintro v' ⟨hn, hl, hb⟩
  have key : ∀ k, k < v.nbits.val → bitAt L v1.storage.val k = f (bitAt L v.storage.val k) := by
    intro k hk
    have hkb : k / L.w < v.storage.val.length := by rw [hv'.1]; exact div_lt_blocksFor L _ _ hk
    rw [h1, bitAt_map L _ _ _ (by simpa using hkb), hg _ _ (Nat.mod_lt _ hw)]
    unfold bitAt; rw [blockVal_of_lt L _ _ hkb]
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by rw [hl, hn, hlen], ?_⟩
    intro k hk
    rw [hb]
    have : ¬ k < v1.nbits.val := by rw [hn] at hk; omega
    simp [this]
  · apply model_ext L v' _ (by simp [hn, hn1])
    intro k hk
    rw [hb]
    have hk1 : k < v1.nbits.val := by rw [← hn]; exact hk
    have hk2 : k < v.nbits.val := by rw [← hn1]; exact hk1
    simp only [hk1, decide_true, Bool.true_and, key k hk2, List.getElem_map, model_getElem]

theorem map_model_nofix (v : BitVec B) (hv : Valid L v) (g : B → B) (f : Bool → Bool)
    (hf : f false = false)
    (hg : ∀ x t, t < L.w → (L.toNat (g x)).testBit t = f ((L.toNat x).testBit t))
    (v1 : BitVec B) (h1 : v1.storage.val = v.storage.val.map g) (hn1 : v1.nbits = v.nbits) :
    Valid L v1 ∧ model L v1 = (model L v).map f := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have key : ∀ k, bitAt L v1.storage.val k = f (bitAt L v.storage.val k) := by
    intro k
    by_cases hkb : k / L.w < v.storage.val.length
    · rw [h1, bitAt_map L _ _ _ (by simpa using hkb), hg _ _ (Nat.mod_lt _ hw)]
      unfold bitAt; rw [blockVal_of_lt L _ _ hkb]
    · unfold bitAt
      rw [blockVal_of_ge L _ _ (by rw [h1]; simp; omega), blockVal_of_ge L _ _ (by omega)]
      simp [hf]
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by rw [h1, hn1, List.length_map, hv'.1], ?_⟩
    intro k hk
    rw [key, hv'.2 k (by rw [hn1] at hk; exact hk), hf]
  · apply model_ext L v1 _ (by simp [hn1])
    intro k hk
    rw [key]
    simp only [List.getElem_map, model_getElem]

theorem fill_loop_step (block : B) (s : BitVec B) (i : Usize) (h : i.val < s.storage.val.length) :
    adapted.BitVec.fill_adapted_loop.body block s i ⦃ r => ∃ i' : Usize, i'.val = i.val + 1 ∧
      r = ControlFlow.cont ({ s with storage := s.storage.set i ((fun _ => block) (s.storage.val[i.val]'h)) }, i') ⦄ := by
  unfold adapted.BitVec.fill_adapted_loop.body
  have hlt : i < alloc.vec.Vec.len s.storage := by scalar_tac
  simp only [hlt, ite_true]
  have h' : i.val < s.storage.length := h
  step as ⟨x, back, _, hback⟩
  step as ⟨i', hi'⟩
  simp [hback, hi']

theorem fill_loop_done (block : B) (s : BitVec B) (i : Usize) (h : s.storage.val.length ≤ i.val) :
    adapted.BitVec.fill_adapted_loop.body block s i = ok (ControlFlow.done (s.storage, s.nbits)) := by
  unfold adapted.BitVec.fill_adapted_loop.body
  have : ¬ i < alloc.vec.Vec.len s.storage := by scalar_tac
  simp [this]

theorem clear_loop_step (s : BitVec B) (i : Usize) (h : i.val < s.storage.val.length) :
    adapted.BitVec.clear_adapted_loop.body inst s i ⦃ r => ∃ i' : Usize, i'.val = i.val + 1 ∧
      r = ControlFlow.cont ({ s with storage := s.storage.set i ((fun _ => zeroB L) (s.storage.val[i.val]'h)) }, i') ⦄ := by
  unfold adapted.BitVec.clear_adapted_loop.body
  have hlt : i < alloc.vec.Vec.len s.storage := by scalar_tac
  simp only [hlt, ite_true, zero_eq L, bind_ok]
  have h' : i.val < s.storage.length := h
  step as ⟨x, back, _, hback⟩
  step as ⟨i', hi'⟩
  simp [hback, hi']

theorem set_all_loop_step (s : BitVec B) (i : Usize) (h : i.val < s.storage.val.length) :
    adapted.BitVec.set_all_adapted_loop.body inst s i ⦃ r => ∃ i' : Usize, i'.val = i.val + 1 ∧
      r = ControlFlow.cont ({ s with storage := s.storage.set i ((fun _ => notB L (zeroB L)) (s.storage.val[i.val]'h)) }, i') ⦄ := by
  unfold adapted.BitVec.set_all_adapted_loop.body
  have hlt : i < alloc.vec.Vec.len s.storage := by scalar_tac
  simp only [hlt, ite_true, zero_eq L, not_eq L, bind_ok]
  have h' : i.val < s.storage.length := h
  step as ⟨x, back, _, hback⟩
  step as ⟨i', hi'⟩
  simp [hback, hi']

theorem negate_loop_step (s : BitVec B) (i : Usize) (h : i.val < s.storage.val.length) :
    adapted.BitVec.negate_adapted_loop.body inst s i ⦃ r => ∃ i' : Usize, i'.val = i.val + 1 ∧
      r = ControlFlow.cont ({ s with storage := s.storage.set i (notB L (s.storage.val[i.val]'h)) }, i') ⦄ := by
  unfold adapted.BitVec.negate_adapted_loop.body
  have hlt : i < alloc.vec.Vec.len s.storage := by scalar_tac
  simp only [hlt, ite_true]
  have h' : i.val < s.storage.length := h
  step as ⟨x, hx⟩
  simp only [not_eq L, bind_ok]
  step as ⟨y, back, _, hback⟩
  step as ⟨i', hi'⟩
  simp [hback, hi', hx]

theorem loop_done_generic {β : Type u} (body : BitVec B → Usize → Result β) (s : BitVec B) (i : Usize) : True := trivial

include L in
theorem clear_loop_done (s : BitVec B) (i : Usize) (h : s.storage.val.length ≤ i.val) :
    adapted.BitVec.clear_adapted_loop.body inst s i = ok (ControlFlow.done (s.storage, s.nbits)) := by
  unfold adapted.BitVec.clear_adapted_loop.body
  have : ¬ i < alloc.vec.Vec.len s.storage := by scalar_tac
  simp [this]

include L in
theorem set_all_loop_done (s : BitVec B) (i : Usize) (h : s.storage.val.length ≤ i.val) :
    adapted.BitVec.set_all_adapted_loop.body inst s i = ok (ControlFlow.done (s.storage, s.nbits)) := by
  unfold adapted.BitVec.set_all_adapted_loop.body
  have : ¬ i < alloc.vec.Vec.len s.storage := by scalar_tac
  simp [this]

include L in
theorem negate_loop_done (s : BitVec B) (i : Usize) (h : s.storage.val.length ≤ i.val) :
    adapted.BitVec.negate_adapted_loop.body inst s i = ok (ControlFlow.done (s.storage, s.nbits)) := by
  unfold adapted.BitVec.negate_adapted_loop.body
  have : ¬ i < alloc.vec.Vec.len s.storage := by scalar_tac
  simp [this]

theorem storage_set_eq (s : BitVec B) : ({ storage := s.storage, nbits := s.nbits } : BitVec B) = s := rfl

theorem fill_spec (v : BitVec B) (bit : Bool) (hv : Valid L v) :
    adapted.BitVec.fill_adapted inst v bit ⦃ v' => Valid L v' ∧ model L v' = List.replicate v.nbits.val bit ⦄ := by
  have hw := w_pos L
  unfold adapted.BitVec.fill_adapted BitVec.ensure_invariant adapted.BitVec.fill_adapted_loop
  simp only [bind_ok]
  split
  · rename_i hb
    simp only [zero_eq L, not_eq L, bind_ok]
    apply spec_bind (map_loop_spec (fun _ => notB L (zeroB L)) _
      (fun s i h => fill_loop_step (notB L (zeroB L)) s i h)
      (fun s i h => fill_loop_done _ s i h) v)
    rintro ⟨st, n⟩ ⟨hst, hn⟩
    simp only [hb, ite_true]
    apply spec_mono (map_fix_model L v hv (fun _ => notB L (zeroB L)) (fun _ => true) ?_ _ hst hn)
    · rintro v' ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h2]; simp [List.map_const']
    · intro x t ht; rw [testBit_notB]; simp [ht]
  · rename_i hb
    simp only [zero_eq L, bind_ok]
    apply spec_bind (map_loop_spec (fun _ => zeroB L) _
      (fun s i h => fill_loop_step (zeroB L) s i h)
      (fun s i h => fill_loop_done _ s i h) v)
    rintro ⟨st, n⟩ ⟨hst, hn⟩
    simp only [hb]
    apply (spec_ok _).mpr
    obtain ⟨h1, h2⟩ := map_model_nofix L v hv (fun _ => zeroB L) (fun _ => false) rfl
      (by intro x t _; simp) { storage := st, nbits := n } hst hn
    refine ⟨h1, ?_⟩
    rw [h2]; simp [List.map_const']

end
end bit_vec.Proofs
