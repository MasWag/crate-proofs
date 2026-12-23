import Proofs.Insert

/-! # `remove` (adapted) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

include L in
theorem vec_pop_spec (s : alloc.vec.Vec B) (h : 0 < s.val.length) :
    adapted.vec_pop_adapted inst s ⦃ r => r.val = s.val.take (s.val.length - 1) ⦄ := by
  unfold adapted.vec_pop_adapted
  have hpos : alloc.vec.Vec.len s > 0#usize := by scalar_tac
  simp only [hpos, ite_true, zero_eq L, bind_ok]
  step as ⟨j, hj⟩
  apply spec_mono (alloc.vec.Vec.resize_spec _ s j (zeroB L) (L.clone_ok _))
  intro r hr
  rw [hr]
  have : j.val ≤ s.val.length := by scalar_tac
  have hj' : j.val = s.val.length - 1 := by scalar_tac
  simp [List.resize, this, hj']

/-- The descending carry loop of `remove`: blocks from `i0` on take bit `k + 1`. -/
theorem remove_loop_spec (bits : Usize) (hbits : bits.val = L.w) (S : alloc.vec.Vec B) (ba : Usize)
    (hba : ba.val < S.val.length) :
    adapted.BitVec.remove_adapted_loop inst bits (oneB L) S ba (zeroB L) (alloc.vec.Vec.len S) ⦃ r =>
      r.1.val.length = S.val.length ∧
      (∀ k, k / L.w ≤ ba.val → bitAt L r.1.val k = bitAt L S.val k) ∧
      (∀ k, ba.val < k / L.w → bitAt L r.1.val k = bitAt L S.val (k + 1)) ∧
      (∀ t, (L.toNat r.2).testBit t = (decide (t = 0) && bitAt L S.val ((ba.val + 1) * L.w))) ⦄ := by
  have hw := w_pos L
  unfold adapted.BitVec.remove_adapted_loop
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec B × B × Usize) => x.2.2.val)
    (fun x => ba.val + 1 ≤ x.2.2.val ∧ x.2.2.val ≤ S.val.length ∧ x.1.val.length = S.val.length ∧
      (∀ k, k / L.w < x.2.2.val → bitAt L x.1.val k = bitAt L S.val k) ∧
      (∀ k, x.2.2.val ≤ k / L.w → bitAt L x.1.val k = bitAt L S.val (k + 1)) ∧
      (∀ t, (L.toNat x.2.1).testBit t = (decide (t = 0) && bitAt L S.val (x.2.2.val * L.w))))
  · intro x hx
    obtain ⟨c, cy, i⟩ := x
    simp only at hx
    obtain ⟨hi0, hil, hcl, hlow, hhigh, hcy⟩ := hx
    unfold adapted.BitVec.remove_adapted_loop.body
    step as ⟨i2, hi2⟩
    by_cases hgt : i > i2
    · simp only [hgt, ite_true]
      have hgt' : ba.val + 1 < i.val := by scalar_tac
      step as ⟨i3, hi3⟩
      have hi3l : i3.val < c.length := by show i3.val < c.val.length; omega
      step as ⟨blk, hblk⟩
      have hold : ∀ u, u < L.w → (L.toNat blk).testBit u = bitAt L S.val (i3.val * L.w + u) := by
        intro u hu
        rw [hblk, block_bit L _ _ (by omega) u hu, hlow _ (by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hu]; omega)]
      simp only [and_eq L, bind_ok]
      have h1 : (1#usize).val < L.w := by have := L.w_cases; simp; rcases this with h|h|h|h <;> omega
      obtain ⟨t2, ht2, ht2v⟩ := L.shr_ok blk 1#usize h1
      rw [ht2]; simp only [bind_ok]
      step as ⟨i4, hi4⟩
      have hi4w : i4.val < L.w := by omega
      obtain ⟨t3, ht3, ht3v⟩ := L.shl_ok cy i4 hi4w
      rw [ht3]; simp only [bind_ok, or_eq L]
      step as ⟨o, back, _, hback⟩
      have hset : (back (orB L t2 t3)).val = c.val.set i3.val (orB L t2 t3) := by rw [hback]; simp
      refine ⟨by omega, by omega, by rw [hset]; simp [hcl], ?_, ?_, ?_, by omega⟩
      · intro k hk
        rw [hset, bitAt_set L _ _ _ (by omega), if_neg (by omega)]
        exact hlow k (by omega)
      · intro k hk
        rw [hset, bitAt_set L _ _ _ (by omega)]
        split
        · rename_i hkj
          have hkm : k % L.w < L.w := Nat.mod_lt _ hw
          have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
          rw [toNat_orB, Nat.testBit_or, ht2v, Nat.testBit_shiftRight, ht3v, Nat.testBit_mod_two_pow,
            Nat.testBit_shiftLeft, hcy, hi4, hbits]
          simp only [show (1#usize).val = 1 by rfl]
          by_cases htop : k % L.w + 1 < L.w
          · rw [Nat.add_comm 1, hold _ htop]
            have : ¬ L.w - 1 ≤ k % L.w := by omega
            simp [this]
            congr 1; rw [← hkj]; omega
          · rw [Nat.add_comm 1, testBit_ge_w L _ _ (by omega)]
            have h2 : L.w - 1 ≤ k % L.w := by omega
            have hi : i.val = i3.val + 1 := by omega
            have hk' : k = i3.val * L.w + (L.w - 1) := by rw [← hkj]; omega
            simp [hkm, h2, show k % L.w - (L.w - 1) = 0 by omega]
            rw [hi, Nat.add_mul, Nat.one_mul]; congr 1; omega
        · rename_i hkj; exact hhigh k (by omega)
      · intro t
        rw [toNat_andB, Nat.testBit_and, toNat_oneB, show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
        by_cases ht : t = 0
        · subst ht; rw [hold 0 hw]; simp
        · simp [Ne.symm ht, ht]
    · simp only [hgt, ite_false]
      apply (spec_ok _).mpr
      have : i.val = ba.val + 1 := by scalar_tac
      refine ⟨hcl, fun k hk => hlow k (by omega), fun k hk => hhigh k (by omega), ?_⟩
      intro t; rw [hcy, this]
  · have hSl : S.length = S.val.length := rfl
    simp only [alloc.vec.Vec.len_val, hSl]
    refine ⟨by omega, le_refl _, trivial, fun k hk => trivial, ?_, ?_⟩
    · intro k hk
      have := (Nat.le_div_iff_mul_le hw).1 hk
      rw [bitAt_ge_len L _ _ this, bitAt_ge_len L _ _ (by omega)]
    · intro t
      rw [toNat_zeroB, Nat.zero_testBit, bitAt_ge_len L _ _ (by simp)]; simp

theorem bitAt_take (s : List B) (m k : Nat) :
    bitAt L (s.take m) k = (decide (k / L.w < m) && bitAt L s k) := by
  unfold bitAt blockVal
  rw [List.getElem?_take]
  by_cases h : k / L.w < m <;> simp [h]

theorem remove_eq (v : BitVec B) (hv : Valid L v) (at_ : Usize) (hat : at_.val < v.nbits.val) :
    ∃ b v', adapted.BitVec.remove_adapted inst v at_ = ok (b, v') ∧
      (model L v)[at_.val]? = some b ∧ Valid L v' ∧ model L v' = (model L v).eraseIdx at_.val := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  suffices hs : spec (adapted.BitVec.remove_adapted inst v at_) (fun (p : Bool × BitVec B) =>
      (model L v)[at_.val]? = some p.1 ∧ Valid L p.2 ∧ model L p.2 = (model L v).eraseIdx at_.val) by
    obtain ⟨⟨b, v'⟩, h1, h2⟩ := spec_iff_exists.1 hs
    exact ⟨b, v', h1, h2⟩
  unfold adapted.BitVec.remove_adapted BitVec.ensure_invariant
  have hatlt : at_ < v.nbits := by scalar_tac
  simp only [massert, hatlt, decide_true, ite_true, bind_ok]
  step as ⟨n1, hn1⟩
  simp only [bits_eq L, bind_ok]
  have hbnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  have hbw : (bitsU L).val = L.w := bitsU_val L
  step as ⟨lbb, hlbb⟩
  step as ⟨ba, hba⟩
  step as ⟨bt, hbt⟩
  have hbav : ba.val = at_.val / L.w := by rw [hba, hbw]
  have hbtv : bt.val = at_.val % L.w := by rw [hbt, hbw]
  have hbtw : bt.val < L.w := by rw [hbtv]; exact Nat.mod_lt _ hw
  have hat2 : at_.val = ba.val * L.w + bt.val := by
    rw [hbav, hbtv, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  simp only [one_eq L, bind_ok]
  obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok (oneB L) bt hbtw
  rw [ht1]; simp only [bind_ok]
  have ht1' := shl_one_toNat L bt hbtw t1 ht1v
  obtain ⟨msk, hmsk, hmskv⟩ := L.sub_ok t1 (oneB L) (by rw [ht1', toNat_oneB]; exact Nat.one_le_two_pow)
  rw [hmsk]; simp only [bind_ok, zero_eq L]
  have hmskv' : L.toNat msk = 2 ^ bt.val - 1 := by rw [hmskv, ht1', toNat_oneB]
  have hbal : ba.val < v.storage.val.length := by rw [hv'.1, hbav]; exact div_lt_blocksFor L _ _ hat
  have hbal2 : ba < alloc.vec.Vec.len v.storage := by
    have := hbal; clear hat2 hbav hbtv hba hbt; scalar_tac
  rw [if_pos hbal2]; simp only [bind_ok]
  apply spec_bind (remove_loop_spec L (bitsU L) hbw v.storage ba hbal)
  rintro ⟨r1, c1⟩ ⟨hrl, hrlow, hrhigh, hc1⟩
  simp only at hrl hrlow hrhigh hc1
  have hbal3 : ba.val < r1.length := by show ba.val < r1.val.length; omega
  step as ⟨t2, ht2⟩
  have ht2b : ∀ u, u < L.w → (L.toNat t2).testBit u = bitAt L v.storage.val (ba.val * L.w + u) := by
    intro u hu
    rw [ht2, block_bit L _ _ (by omega) u hu, hrlow _ (by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hu]; simp)]
  obtain ⟨t3, ht3, ht3v⟩ := L.shr_ok t2 bt hbtw
  rw [ht3]; simp only [bind_ok, and_eq L, eq_eq L, not_eq L]
  have h1 : (1#usize).val < L.w := by have := L.w_cases; simp; rcases this with h|h|h|h <;> omega
  obtain ⟨t7, ht7, ht7v⟩ := L.shl_ok (notB L msk) 1#usize h1
  rw [ht7]; simp only [bind_ok]
  obtain ⟨t9, ht9, ht9v⟩ := L.shr_ok (andB L t2 t7) 1#usize h1
  rw [ht9]; simp only [bind_ok, or_eq L]
  step as ⟨i4, hi4⟩
  have hi4w : i4.val < L.w := by omega
  obtain ⟨t11, ht11, ht11v⟩ := L.shl_ok c1 i4 hi4w
  rw [ht11]; simp only [bind_ok, or_eq L]
  step as ⟨o, back, _, hback⟩
  -- the removed bit
  have hres : (model L v)[at_.val]? = some (decide (L.toNat (andB L t3 (oneB L)) = L.toNat (oneB L))) := by
    rw [model_getElem? L v at_.val, if_pos hat]
    congr 1
    rw [toNat_andB, toNat_oneB, ht3v, Nat.and_one_is_mod]
    have h0 := Nat.testBit_zero (L.toNat t2 >>> bt.val)
    rw [Nat.testBit_shiftRight, Nat.add_zero, ht2b _ hbtw, ← hat2] at h0
    exact h0
  -- the new block
  have hnewb : ∀ u, u < L.w → (L.toNat (orB L (orB L (andB L t2 msk) t9) t11)).testBit u =
      (if ba.val * L.w + u < at_.val then bitAt L v.storage.val (ba.val * L.w + u)
       else bitAt L v.storage.val (ba.val * L.w + u + 1)) := by
    intro u hu
    rw [toNat_orB, Nat.testBit_or, toNat_orB, Nat.testBit_or, toNat_andB, Nat.testBit_and, hmskv',
      testBit_low_ones, ht9v, Nat.testBit_shiftRight, toNat_andB, Nat.testBit_and, ht7v,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, testBit_notB, hmskv', testBit_low_ones, ht11v,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hc1, hi4, hbw]
    simp only [show (1#usize).val = 1 by rfl]
    by_cases hlt : u < bt.val
    · have h2 : ba.val * L.w + u < at_.val := by omega
      simp [hlt, hu, h2, ht2b u hu, show ¬ L.w - 1 ≤ u by omega]
    · have h2 : ¬ ba.val * L.w + u < at_.val := by omega
      by_cases htop : u + 1 < L.w
      · simp [hlt, hu, h2, htop, show 1 + u = u + 1 by omega, ht2b (u + 1) htop, show ¬ L.w - 1 ≤ u by omega,
          show ba.val * L.w + (u + 1) = ba.val * L.w + u + 1 by omega]
      · have hu' : u = L.w - 1 := by omega
        simp [hlt, hu, h2, htop, show L.w - 1 ≤ u by omega, show u - (L.w - 1) = 0 by omega]
        have e1 : ¬ (1 + u < L.w) := by omega
        have e2 : (ba.val + 1) * L.w = ba.val * L.w + u + 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp [e1, e2]
  have hn1v : n1.val = v.nbits.val - 1 := by rw [hn1]
  have hset : (back (orB L (orB L (andB L t2 msk) t9) t11)).val =
      r1.val.set ba.val (orB L (orB L (andB L t2 msk) t9) t11) := by rw [hback]; simp
  have hbitsS : ∀ k, k / L.w < v.storage.val.length →
      bitAt L (back (orB L (orB L (andB L t2 msk) t9) t11)).val k =
        (if k < at_.val then bitAt L v.storage.val k else bitAt L v.storage.val (k + 1)) := by
    intro k hk
    rw [hset, bitAt_set L _ _ _ (by omega)]
    have hkm : k % L.w < L.w := Nat.mod_lt _ hw
    have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
    split
    · rename_i hkb
      rw [hnewb _ hkm, ← hkb, hkk]
    · rename_i hkb
      by_cases hlow : k / L.w < ba.val
      · have : k < at_.val := by have := (Nat.div_lt_iff_lt_mul hw).1 hlow; omega
        rw [hrlow k (by omega), if_pos this]
      · have : ¬ k < at_.val := by
          have : (ba.val + 1) * L.w ≤ k := (Nat.le_div_iff_mul_le hw).1 (by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [hrhigh k (by omega), if_neg this]
  have hlenS : (back (orB L (orB L (andB L t2 msk) t9) t11)).val.length = v.storage.val.length := by
    rw [hset]; simp [hrl]
  have hfin : ∀ (S : alloc.vec.Vec B), S.val.length = blocksFor L.w n1.val →
      (∀ k, k < n1.val → bitAt L S.val k = if k < at_.val then bitAt L v.storage.val k else bitAt L v.storage.val (k + 1)) →
      (∀ k, n1.val ≤ k → bitAt L S.val k = false) →
      Valid L { storage := S, nbits := n1 } ∧ model L { storage := S, nbits := n1 } = (model L v).eraseIdx at_.val := by
    intro S hSl hSb hSz
    refine ⟨(valid_iff L _).2 ⟨hSl, hSz⟩, ?_⟩
    apply model_ext L _ _ (by simp [List.length_eraseIdx, hat, hn1v])
    intro k hk
    rw [hSb k hk, List.getElem_eraseIdx]
    by_cases h : k < at_.val <;> simp [h, model_getElem]
  have hzero : ∀ k, n1.val ≤ k → k / L.w < v.storage.val.length →
      bitAt L (back (orB L (orB L (andB L t2 msk) t9) t11)).val k = false := by
    intro k hk hkl
    rw [hbitsS k hkl, if_neg (by omega)]
    exact hv'.2 _ (by omega)
  split
  · rename_i h0
    have h0' : n1.val % L.w = 0 := by
      have := congrArg UScalar.val h0; simp at this; rw [hlbb, hbw] at this; exact this
    have hpos : 0 < (back (orB L (orB L (andB L t2 msk) t9) t11)).val.length := by rw [hlenS]; omega
    apply spec_bind (vec_pop_spec L _ hpos)
    intro v2 hv2
    apply (spec_ok _).mpr
    have hbl : v.storage.val.length - 1 = blocksFor L.w n1.val := by
      rw [hv'.1, hn1v]; unfold blocksFor; rw [hn1v] at h0'
      rcases L.w_cases with h|h|h|h <;> rw [h] at h0' ⊢ <;> omega
    refine ⟨hres, hfin v2 (by rw [hv2, hlenS]; simp; omega) ?_ ?_⟩
    · intro k hk
      rw [hv2, bitAt_take, hlenS]
      have : k / L.w < v.storage.val.length - 1 := by rw [hbl]; exact div_lt_blocksFor L _ _ hk
      rw [decide_eq_true this, Bool.true_and, hbitsS k (by omega)]
    · intro k hk
      rw [hv2, bitAt_take, hlenS]
      by_cases hkl : k / L.w < v.storage.val.length - 1
      · rw [hzero k hk (by omega)]; simp
      · simp [hkl]
  · rename_i h0
    have h0' : n1.val % L.w ≠ 0 := by
      intro h; apply h0; apply UScalar.eq_of_val_eq; rw [hlbb, hbw]; simpa using h
    apply (spec_ok _).mpr
    have hbl : v.storage.val.length = blocksFor L.w n1.val := by
      rw [hv'.1, hn1v]; unfold blocksFor; rw [hn1v] at h0'
      rcases L.w_cases with h|h|h|h <;> rw [h] at h0' ⊢ <;> omega
    refine ⟨hres, hfin _ (by rw [hlenS, hbl]) ?_ ?_⟩
    · intro k hk
      exact hbitsS k (by rw [hbl]; exact div_lt_blocksFor L _ _ hk)
    · intro k hk
      by_cases hkl : k / L.w < v.storage.val.length
      · exact hzero k hk hkl
      · exact bitAt_ge_len L _ _ (by rw [hlenS]; have := (Nat.le_div_iff_mul_le hw).1 (by omega : v.storage.val.length ≤ k / L.w); omega)

end
end bit_vec.Proofs
