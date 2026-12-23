import Proofs.Remove

/-! # `append` (adapted) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem append_loop0_spec (src acc : alloc.vec.Vec B) (h : acc.val.length + src.val.length ≤ Usize.max) :
    adapted.BitVec.append_adapted_loop0 acc src 0#usize ⦃ r => r.val = acc.val ++ src.val ⦄ := by
  unfold adapted.BitVec.append_adapted_loop0
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec B × Usize) => src.val.length - x.2.val)
    (fun x => x.2.val ≤ src.val.length ∧ x.1.val = acc.val ++ src.val.take x.2.val)
  · intro x hx
    obtain ⟨a, i⟩ := x
    simp only at hx
    obtain ⟨hi, ha⟩ := hx
    unfold adapted.BitVec.append_adapted_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len src
    · simp only [hlt, ite_true]
      have hlt' : i.val < src.val.length := by scalar_tac
      have hlt'' : i.val < src.length := hlt'
      step as ⟨t, ht⟩
      have : a.val.length < Usize.max := by rw [ha]; simp; omega
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ha1, ha, hi1, List.take_succ_eq_append_getElem hlt', ht, List.append_assoc]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : i.val = src.val.length := by scalar_tac
      show a.val = _
      rw [ha, this, List.take_length]
  · exact ⟨by simp, by simp⟩

/-- Concatenated bit function: `s` below `n`, then `t` shifted by `n`. -/
def catBit (s t : List B) (n k : Nat) : Bool :=
  if k < n then bitAt L s k else bitAt L t (k - n)

theorem append_loop1_spec (bits : Usize) (hbits : bits.val = L.w) (S O : alloc.vec.Vec B)
    (n : Nat) (b : Usize) (hb0 : 0 < b.val) (hbw : b.val < L.w)
    (hSl : 0 < S.val.length) (hn : n = (S.val.length - 1) * L.w + b.val)
    (hSz : ∀ k, n ≤ k → bitAt L S.val k = false)
    (hmax : S.val.length + O.val.length ≤ Usize.max) :
    adapted.BitVec.append_adapted_loop1 inst bits S O b 0#usize ⦃ r =>
      r.val.length = S.val.length + O.val.length ∧
      ∀ k, bitAt L r.val k = (decide (k < n + O.val.length * L.w) && catBit L S.val O.val n k) ⦄ := by
  have hw := w_pos L
  unfold adapted.BitVec.append_adapted_loop1
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec B × Usize) => O.val.length - x.2.val)
    (fun x => x.2.val ≤ O.val.length ∧ x.1.val.length = S.val.length + x.2.val ∧
      ∀ k, bitAt L x.1.val k = (decide (k < n + x.2.val * L.w) && catBit L S.val O.val n k))
  · intro x hx
    obtain ⟨a, i⟩ := x
    simp only at hx
    obtain ⟨hi, hal, hab⟩ := hx
    unfold adapted.BitVec.append_adapted_loop1.body
    by_cases hlt : i < alloc.vec.Vec.len O
    · simp only [hlt, ite_true]
      have hlt' : i.val < O.val.length := by scalar_tac
      have hlt'' : i.val < O.length := hlt'
      step as ⟨blk, hblk⟩
      have hob : ∀ u, u < L.w → (L.toNat blk).testBit u = bitAt L O.val (i.val * L.w + u) := by
        intro u hu; rw [hblk, block_bit L _ _ hlt' u hu]
      step as ⟨j, hj⟩
      have hjv : j.val = S.val.length + i.val - 1 := by rw [hj]; simp [hal]
      have hjl : j.val < a.length := by show j.val < a.val.length; omega
      step as ⟨last, back, hlast, hback⟩
      obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok blk b hbw
      rw [ht1]; simp only [bind_ok]
      obtain ⟨t2, ht2, ht2v⟩ := L.bitor_assign_ok last t1
      rw [ht2]; simp only [bind_ok]
      step as ⟨i4, hi4⟩
      have hi4w : i4.val < L.w := by omega
      obtain ⟨t3, ht3, ht3v⟩ := L.shr_ok blk i4 hi4w
      rw [ht3]; simp only [bind_ok]
      have hpl : (back t2).val.length < Usize.max := by rw [hback]; simp; omega
      step as ⟨a3, ha3⟩
      step as ⟨i5, hi5⟩
      have hlen2 : (back t2).val.length = S.val.length + i.val := by rw [hback]; simp [hal]
      have hpos : n + i.val * L.w = j.val * L.w + b.val := by
        rw [hn, hjv]
        have : S.val.length + i.val - 1 = (S.val.length - 1) + i.val := by omega
        rw [this, Nat.add_mul]; omega
      have hsucc : (i.val + 1) * L.w = i.val * L.w + L.w := Nat.succ_mul _ _
      have hjsucc : (j.val + 1) * L.w = j.val * L.w + L.w := Nat.succ_mul _ _
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [ha3, hback]; simp [hal, hi5]; omega
      · intro k
        have hkm : k % L.w < L.w := Nat.mod_lt _ hw
        have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
        rw [ha3, hi5]
        by_cases hk1 : k / L.w < S.val.length + i.val
        · rw [bitAt_append_of_lt L _ _ _ (by omega), hback]
          simp only [alloc.vec.Vec.set_val_eq]
          rw [bitAt_set L _ _ _ (by omega)]
          split
          · rename_i hkj
            have hk' : k = j.val * L.w + k % L.w := by rw [← hkj]; omega
            rw [ht2v, Nat.testBit_or, ht1v, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hlast,
              block_bit L _ _ hjl _ hkm, ← hk', hab k]
            unfold catBit
            by_cases hkb : k % L.w < b.val
            · have h1 : k < n + i.val * L.w := by omega
              have h2 : k < n + (i.val + 1) * L.w := by omega
              simp [hkm, hkb, h1, h2]
            · have h1 : ¬ k < n + i.val * L.w := by omega
              have h2 : k < n + (i.val + 1) * L.w := by omega
              have h3 : ¬ k < n := by omega
              rw [hob _ (by omega)]
              simp [hkm, h1, h2, h3, show b.val ≤ k % L.w by omega]
              congr 1; omega
          · rename_i hkj
            rw [hab k]
            have hklt : k / L.w < j.val := by omega
            have := (Nat.div_lt_iff_lt_mul hw).1 hklt
            have h1 : k < n + i.val * L.w := by omega
            have h2 : k < n + (i.val + 1) * L.w := by omega
            simp [h1, h2]
        · have hge : (back t2).val.length ≤ k / L.w := by rw [hlen2]; omega
          unfold bitAt blockVal
          rw [List.getElem?_append_right hge]
          rcases (show k / L.w = j.val + 1 ∨ j.val + 1 < k / L.w by omega) with hkj | hkj
          · rw [hlen2, show k / L.w - (S.val.length + i.val) = 0 by omega]
            simp only [List.getElem?_cons_zero]
            rw [ht3v, Nat.testBit_shiftRight, hi4, hbits]
            have hk' : k = j.val * L.w + L.w + k % L.w := by
              have : k / L.w * L.w = (j.val + 1) * L.w := by rw [hkj]
              omega
            have h3 : ¬ k < n := by omega
            unfold catBit
            by_cases hkb : k % L.w < b.val
            · have h2 : k < n + (i.val + 1) * L.w := by omega
              rw [hob _ (by omega)]
              simp [h3, h2]
              congr 1; omega
            · have h2 : ¬ k < n + (i.val + 1) * L.w := by omega
              rw [testBit_ge_w L _ _ (by omega)]; simp [h2]
          · rw [List.getElem?_eq_none (by simp; omega)]
            have : (j.val + 2) * L.w ≤ k := (Nat.le_div_iff_mul_le hw).1 (by omega)
            have h2 : ¬ k < n + (i.val + 1) * L.w := by
              rw [show (j.val + 2) * L.w = j.val * L.w + L.w + L.w by ring] at this; omega
            simp [h2]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : i.val = O.val.length := by scalar_tac
      exact ⟨hal ▸ by rw [this], by intro k; rw [hab k, this]⟩
  · refine ⟨by simp, by simp, ?_⟩
    intro k
    unfold catBit
    simp only [Nat.zero_mul, Nat.add_zero]
    by_cases hk : k < n
    · simp [hk]
    · simp [hk, hSz k (by omega)]

theorem bitAt_append_right (s t : List B) (k : Nat) (hk : s.length * L.w ≤ k) :
    bitAt L (s ++ t) k = bitAt L t (k - s.length * L.w) := by
  have hw := w_pos L
  obtain ⟨d, rfl⟩ : ∃ d, k = s.length * L.w + d := ⟨k - s.length * L.w, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have h2 : (s.length * L.w + d) / L.w = s.length + d / L.w := by
    rw [Nat.mul_comm, Nat.mul_add_div hw]
  have h3 : (s.length * L.w + d) % L.w = d % L.w := by rw [Nat.mul_comm, Nat.mul_add_mod]
  unfold bitAt blockVal
  rw [h2, h3, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem append_eq (v o : BitVec B) (hv : Valid L v) (ho : Valid L o)
    (hmax : v.nbits.val + o.nbits.val ≤ Usize.max) :
    ∃ v' o', adapted.BitVec.append_adapted inst v o = ok (v', o') ∧
      Valid L v' ∧ Valid L o' ∧ model L v' = model L v ++ model L o ∧ model L o' = [] := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have ho' := (valid_iff L o).1 ho
  suffices hs : spec (adapted.BitVec.append_adapted inst v o) (fun (p : BitVec B × BitVec B) =>
      Valid L p.1 ∧ Valid L p.2 ∧ model L p.1 = model L v ++ model L o ∧ model L p.2 = []) by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := spec_iff_exists.1 hs
    exact ⟨a, b, h1, h2⟩
  unfold adapted.BitVec.append_adapted BitVec.ensure_invariant
  simp only [bind_ok, is_last_block_fixed_valid L o ho, massert, ite_true, len_eq, bits_eq L]
  have hbnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  have hbw : (bitsU L).val = L.w := bitsU_val L
  step as ⟨b1, hb1⟩
  step as ⟨om, hom⟩
  have hb1v : b1.val = v.nbits.val % L.w := by rw [hb1, hbw]
  have homv : om.val = o.nbits.val % L.w := by rw [hom, hbw]
  have hb1w : b1.val < L.w := by rw [hb1v]; exact Nat.mod_lt _ hw
  have homw : om.val < L.w := by rw [homv]; exact Nat.mod_lt _ hw
  have hU : 128 ≤ Usize.max := by
    rcases Usize.bounds_eq with hm|hm <;> rw [hm] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have := w_le L
  step as ⟨i3, hi3⟩
  apply spec_bind (Pₘ := fun (wo : Bool) => wo = decide (L.w < b1.val + om.val ∨ (om.val = 0 ∧ b1.val ≠ 0)))
  · split
    · rename_i h; apply (spec_ok _).mpr
      have : L.w < b1.val + om.val := by rw [← hbw, ← hi3]; scalar_tac
      symm; simp only [decide_eq_true_eq]; omega
    · rename_i h
      have hn : ¬ L.w < b1.val + om.val := by rw [← hbw, ← hi3]; scalar_tac
      split
      · rename_i h2; apply (spec_ok _).mpr
        have hz : om.val = 0 := by scalar_tac
        by_cases hb : b1.val = 0
        · have hb' : b1 = 0#usize := UScalar.eq_of_val_eq (by simpa using hb)
          have : (b1 != 0#usize) = false := by simp [hb']
          rw [this]; symm; simp only [decide_eq_false_iff_not]; omega
        · have hb' : b1 ≠ 0#usize := by intro h'; apply hb; rw [h']; rfl
          have : (b1 != 0#usize) = true := by simpa using hb'
          rw [this]; symm; simp only [decide_eq_true_eq]; omega
      · rename_i h2; apply (spec_ok _).mpr
        have : om.val ≠ 0 := by intro h'; apply h2; scalar_tac
        symm; simp only [decide_eq_false_iff_not]; omega
  intro wo hwo
  step as ⟨n2, hn2⟩
  have hO0 : ∀ (r : alloc.vec.Vec B), r.val = [] → Valid L { storage := r, nbits := 0#usize } ∧
      model L { storage := r, nbits := 0#usize } = [] := fun r hr => empty_valid L _ hr (by simp)
  have hcat : ∀ k, n2.val ≤ k → catBit L v.storage.val o.storage.val v.nbits.val k = false := by
    intro k hk; unfold catBit; rw [if_neg (by omega)]; exact ho'.2 _ (by omega)
  have hcatmodel : ∀ (w' : BitVec B), w'.nbits = n2 →
      (∀ k, k < n2.val → bitAt L w'.storage.val k = catBit L v.storage.val o.storage.val v.nbits.val k) →
      model L w' = model L v ++ model L o := by
    intro w' hwn hb
    apply model_ext L w' _ (by simp [hwn, hn2])
    intro k hk
    rw [hwn] at hk
    rw [hb k hk, List.getElem_append]
    unfold catBit
    by_cases h : k < v.nbits.val
    · simp [h, model_getElem]
    · simp [h, model_getElem]
  have hn2v : n2.val = v.nbits.val + o.nbits.val := hn2
  have hmo : o.nbits.val ≤ o.storage.val.length * L.w := by rw [ho'.1]; exact blocksFor_mul_le L _
  split
  · rename_i hb0
    have hb0' : v.nbits.val % L.w = 0 := by
      have := congrArg UScalar.val hb0; rw [hb1v] at this; simpa using this
    have hlenS : v.storage.val.length * L.w = v.nbits.val := by rw [hv'.1]; exact blocksFor_of_mod_zero L _ hb0'
    have hLs : v.storage.val.length ≤ v.nbits.val := by
      have : v.storage.val.length ≤ v.storage.val.length * L.w := Nat.le_mul_of_pos_right _ hw
      omega
    have hLo : o.storage.val.length ≤ o.nbits.val + 1 := by
      rw [ho'.1]; unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
    apply spec_bind (append_loop0_spec o.storage v.storage (by
      rcases Nat.eq_zero_or_pos o.nbits.val with h0 | h0
      · have : o.storage.val.length = 0 := by rw [ho'.1, h0]; unfold blocksFor; exact Nat.div_eq_of_lt (by omega)
        omega
      · have : o.storage.val.length ≤ o.nbits.val := by
          rw [ho'.1]; unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
        omega))
    intro S hS
    simp only [zero_eq L, bind_ok]
    apply spec_bind (alloc.vec.Vec.resize_spec _ o.storage 0#usize (zeroB L) (L.clone_ok _))
    intro st hst
    apply (spec_ok _).mpr
    have hO := hO0 st (by simp [hst, List.resize])
    have hSb : ∀ k, bitAt L S.val k = catBit L v.storage.val o.storage.val v.nbits.val k := by
      intro k; rw [hS]; unfold catBit
      by_cases hk : k < v.nbits.val
      · rw [if_pos hk, bitAt_append_of_lt L _ _ _ (by rw [hv'.1]; exact div_lt_blocksFor L _ _ hk)]
      · rw [if_neg hk, bitAt_append_right L _ _ _ (by omega), hlenS]
    refine ⟨?_, hO.1, hcatmodel _ rfl (fun k _ => hSb k), hO.2⟩
    rw [valid_iff]
    refine ⟨?_, fun k hk => by rw [hSb]; exact hcat k hk⟩
    simp only []
    rw [hS, List.length_append, hv'.1, ho'.1, hn2v]
    unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] at hb0' ⊢ <;> omega
  · rename_i hb0
    have hb0' : 0 < v.nbits.val % L.w := by
      rw [← hb1v]; rcases Nat.eq_zero_or_pos b1.val with h | h
      · exfalso; apply hb0; exact UScalar.eq_of_val_eq (by simpa using h)
      · exact h
    have hLs : v.storage.val.length = v.nbits.val / L.w + 1 := by rw [hv'.1]; exact blocksFor_of_mod_pos L _ hb0'
    have hnS : v.nbits.val = (v.storage.val.length - 1) * L.w + b1.val := by
      rw [hLs, hb1v, Nat.add_sub_cancel, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    have hcnt : v.storage.val.length + o.storage.val.length ≤ Usize.max := by
      rw [hv'.1, ho'.1]; unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
    apply spec_bind (append_loop1_spec L (bitsU L) hbw v.storage o.storage v.nbits.val b1
      (by rw [hb1v]; exact hb0') hb1w (by rw [hLs]; exact Nat.succ_pos _) hnS hv'.2 hcnt)
    intro r ⟨hrl, hrb⟩
    simp only [zero_eq L, bind_ok]
    apply spec_bind (alloc.vec.Vec.resize_spec _ o.storage 0#usize (zeroB L) (L.clone_ok _))
    intro st hst
    have hO := hO0 st (by simp [hst, List.resize])
    have hrb' : ∀ k, bitAt L r.val k = (decide (k < n2.val) && catBit L v.storage.val o.storage.val v.nbits.val k) := by
      intro k; rw [hrb k]
      by_cases hk : k < n2.val
      · simp [hk, show k < v.nbits.val + o.storage.val.length * L.w by omega]
      · rw [hcat k (by omega)]; simp
    split
    · rename_i hwt
      apply (spec_ok _).mpr
      have hwt' : L.w < b1.val + om.val ∨ (om.val = 0 ∧ b1.val ≠ 0) := by simpa [hwt] using hwo
      refine ⟨?_, hO.1, hcatmodel _ rfl (fun k hk => by rw [hrb']; simp [hk]), hO.2⟩
      rw [valid_iff]
      refine ⟨?_, fun k hk => by rw [hrb']; simp [show ¬ k < n2.val by simpa using hk]⟩
      simp only []
      rw [hrl, hv'.1, ho'.1, hn2v]
      rw [hb1v, homv] at hwt'
      unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] at hwt' hb0' ⊢ <;> omega
    · rename_i hwt
      have hwt' : ¬ (L.w < b1.val + om.val ∨ (om.val = 0 ∧ b1.val ≠ 0)) := by simpa [hwt] using hwo
      have hrpos : 0 < r.val.length := by rw [hrl, hLs]; exact Nat.add_pos_left (Nat.succ_pos _) _
      apply spec_bind (vec_pop_spec L r hrpos)
      intro r2 hr2
      apply (spec_ok _).mpr
      have hbl : r.val.length - 1 = blocksFor L.w n2.val := by
        rw [hrl, hv'.1, ho'.1, hn2v]
        rw [hb1v, homv] at hwt'
        unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] at hwt' hb0' ⊢ <;> omega
      have hr2b : ∀ k, bitAt L r2.val k = (decide (k < n2.val) && catBit L v.storage.val o.storage.val v.nbits.val k) := by
        intro k; rw [hr2, bitAt_take, hrb']
        by_cases hk : k < n2.val
        · have : k / L.w < r.val.length - 1 := by rw [hbl]; exact div_lt_blocksFor L _ _ hk
          simp [this]
        · simp [hk]
      refine ⟨?_, hO.1, hcatmodel _ rfl (fun k hk => by rw [hr2b]; simp [hk]), hO.2⟩
      rw [valid_iff]
      refine ⟨by simp only []; rw [hr2]; simp [hbl]; omega, fun k hk => by rw [hr2b]; simp [show ¬ k < n2.val by simpa using hk]⟩

end
end bit_vec.Proofs
