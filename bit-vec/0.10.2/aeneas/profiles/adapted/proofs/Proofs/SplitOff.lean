import Proofs.Append

/-! # `split_off` (adapted) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem bitAt_drop (s : List B) (m k : Nat) : bitAt L (s.drop m) k = bitAt L s (m * L.w + k) := by
  have hw := w_pos L
  have h2 : (m * L.w + k) / L.w = m + k / L.w := by rw [Nat.mul_comm, Nat.mul_add_div hw]
  have h3 : (m * L.w + k) % L.w = k % L.w := by rw [Nat.mul_comm, Nat.mul_add_mod]
  unfold bitAt blockVal
  rw [h2, h3, List.getElem?_drop, Nat.add_comm m]

theorem bitAt_append_single (a : List B) (x : B) (k : Nat) (hk : k / L.w = a.length) :
    bitAt L (a ++ [x]) k = (L.toNat x).testBit (k % L.w) := by
  unfold bitAt blockVal; rw [List.getElem?_append_right (by omega), hk, Nat.sub_self]; simp

theorem split_loop0_spec (src acc : alloc.vec.Vec B) (w : Usize) (hacc : acc.val = []) (hw : w.val ≤ src.val.length) :
    adapted.BitVec.split_off_adapted_loop0 src acc w ⦃ r => r.val = src.val.drop w.val ⦄ := by
  unfold adapted.BitVec.split_off_adapted_loop0
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec B × Usize) => src.val.length - x.2.val)
    (fun x => w.val ≤ x.2.val ∧ x.2.val ≤ src.val.length ∧ x.1.val = (src.val.drop w.val).take (x.2.val - w.val))
  · intro x hx
    obtain ⟨a, i⟩ := x
    simp only at hx
    obtain ⟨hi0, hi, ha⟩ := hx
    unfold adapted.BitVec.split_off_adapted_loop0.body
    by_cases hlt : i < alloc.vec.Vec.len src
    · simp only [hlt, ite_true]
      have hlt' : i.val < src.val.length := by scalar_tac
      have hlt'' : i.val < src.length := hlt'
      step as ⟨t, ht⟩
      have : a.val.length < Usize.max := by
        have := src.property
        rw [ha]; simp; omega
      step as ⟨a1, ha1⟩
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      rw [ha1, ha, hi1, show i.val + 1 - w.val = (i.val - w.val) + 1 by omega,
        List.take_succ_eq_append_getElem (by simp; omega), ht]
      simp [show w.val + (i.val - w.val) = i.val by omega]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : i.val = src.val.length := by scalar_tac
      show a.val = _
      rw [ha, this, List.take_of_length_le (by simp)]
  · refine ⟨le_refl _, hw, ?_⟩
    show acc.val = (src.val.drop w.val).take (w.val - w.val)
    rw [Nat.sub_self, List.take_zero]; exact hacc

theorem split_loop1_spec (bits : Usize) (hbits : bits.val = L.w) (S acc : alloc.vec.Vec B) (b : Usize)
    (hb0 : 0 < b.val) (hbw : b.val < L.w) (w : Nat) (hacc : acc.val = [])
    (olen : Usize) (holen : olen.val = S.val.length) (hwl : w < S.val.length)
    (i : Usize) (hi : i.val = w + 1) :
    adapted.BitVec.split_off_adapted_loop1 inst bits S acc b olen (S.val[w]'hwl) i ⦃ r =>
      r.1.val.length = S.val.length - w - 1 ∧ r.2 = S.val[S.val.length - 1]'(by omega) ∧
      ∀ k, k / L.w < r.1.val.length → bitAt L r.1.val k = bitAt L S.val (w * L.w + b.val + k) ⦄ := by
  have hw := w_pos L
  unfold adapted.BitVec.split_off_adapted_loop1
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec B × B × Usize) => S.val.length - x.2.2.val)
    (fun x => w + 1 ≤ x.2.2.val ∧ x.2.2.val ≤ S.val.length ∧ x.1.val.length = x.2.2.val - w - 1 ∧
      S.val[x.2.2.val - 1]? = some x.2.1 ∧
      ∀ k, k / L.w < x.1.val.length → bitAt L x.1.val k = bitAt L S.val (w * L.w + b.val + k))
  · intro x hx
    obtain ⟨a, last, j⟩ := x
    simp only at hx
    obtain ⟨hj0, hjl, hal, hlast, hab⟩ := hx
    unfold adapted.BitVec.split_off_adapted_loop1.body
    by_cases hlt : j < olen
    · simp only [hlt, ite_true]
      have hlt' : j.val < S.val.length := by scalar_tac
      have hlt'' : j.val < S.length := hlt'
      step as ⟨cur, hcur⟩
      obtain ⟨t, ht, htv⟩ := L.shr_ok last b hbw
      rw [ht]; simp only [bind_ok]
      step as ⟨i2, hi2⟩
      have hi2w : i2.val < L.w := by omega
      obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok cur i2 hi2w
      rw [ht1]; simp only [bind_ok, or_eq L]
      have hpush : a.val.length < Usize.max := by have := S.property; omega
      step as ⟨a2, ha2⟩
      step as ⟨j3, hj3⟩
      have hlastv : last = S.val[j.val - 1]'(by omega) := by
        rw [List.getElem?_eq_getElem (by omega)] at hlast; exact (Option.some_inj.1 hlast).symm
      refine ⟨by omega, by omega, by rw [ha2]; simp [hal]; omega, ?_, ?_, by omega⟩
      · rw [hj3, show j.val + 1 - 1 = j.val by omega, List.getElem?_eq_getElem hlt', hcur]
      · intro k hk
        rw [ha2] at hk ⊢
        have hkm : k % L.w < L.w := Nat.mod_lt _ hw
        have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
        by_cases hk1 : k / L.w < a.val.length
        · rw [bitAt_append_of_lt L _ _ _ hk1]; exact hab k hk1
        · have hkj : k / L.w = a.val.length := by simp at hk; omega
          rw [bitAt_append_single L _ _ _ hkj]
          rw [toNat_orB, Nat.testBit_or, htv, Nat.testBit_shiftRight, ht1v, Nat.testBit_mod_two_pow,
            Nat.testBit_shiftLeft, hi2, hbits, hlastv, hcur]
          have hkw : k / L.w * L.w = a.val.length * L.w := by rw [hkj]
          have hjw : (j.val - w - 1) * L.w + w * L.w = (j.val - 1) * L.w := by
            rw [← Nat.add_mul]; congr 1; omega
          have hjw2 : (j.val - 1) * L.w + L.w = j.val * L.w := by
            rw [← Nat.succ_mul, show (j.val - 1).succ = j.val by omega]
          have hal' : a.val.length * L.w = (j.val - w - 1) * L.w := by rw [hal]
          have hpos : w * L.w + b.val + k = (j.val - 1) * L.w + (b.val + k % L.w) := by omega
          rw [hpos]
          by_cases hlow : b.val + k % L.w < L.w
          · rw [← block_bit L S.val (j.val - 1) (by omega) (b.val + k % L.w) hlow]
            have : ¬ (L.w - b.val ≤ k % L.w) := by omega
            simp [hkm, this]
          · rw [testBit_ge_w L (S.val[j.val - 1]'(by omega)) (b.val + k % L.w) (by omega), Bool.false_or]
            have e : (j.val - 1) * L.w + (b.val + k % L.w) = j.val * L.w + (k % L.w - (L.w - b.val)) := by omega
            rw [e, ← block_bit L S.val j.val hlt' (k % L.w - (L.w - b.val)) (by omega)]
            simp [hkm, show L.w - b.val ≤ k % L.w by omega]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have hjS : j.val = S.val.length := by scalar_tac
      refine ⟨by rw [hal, hjS], ?_, hab⟩
      rw [hjS, List.getElem?_eq_getElem (l := S.val) (i := S.val.length - 1) (by omega)] at hlast
      exact (Option.some_inj.1 hlast).symm
  · simp only []
    refine ⟨by omega, by omega, by simp [hacc]; omega, ?_, fun k hk => by simp [hacc] at hk⟩
    show S.val[i.val - 1]? = some (S.val[w]'hwl)
    rw [hi, Nat.add_sub_cancel, List.getElem?_eq_getElem hwl]

theorem split_off_eq (v : BitVec B) (hv : Valid L v) (at_ : Usize) (hat : at_.val ≤ v.nbits.val) :
    ∃ r v', adapted.BitVec.split_off_adapted inst v at_ = ok (r, v') ∧
      Valid L r ∧ Valid L v' ∧
      model L v' = (model L v).take at_.val ∧ model L r = (model L v).drop at_.val := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  suffices hs : spec (adapted.BitVec.split_off_adapted inst v at_) (fun (p : BitVec B × BitVec B) =>
      Valid L p.1 ∧ Valid L p.2 ∧ model L p.2 = (model L v).take at_.val ∧ model L p.1 = (model L v).drop at_.val) by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := spec_iff_exists.1 hs
    exact ⟨a, b, h1, h2⟩
  have hlenm : (model L v).length = v.nbits.val := by simp
  have hE := empty_valid L ({ storage := alloc.vec.Vec.new B, nbits := 0#usize } : BitVec B) (by simp [alloc.vec.Vec.new]) (by simp)
  unfold adapted.BitVec.split_off_adapted BitVec.ensure_invariant BitVec.Insts.CoreDefaultDefault.default
  have hatle : at_ ≤ v.nbits := by scalar_tac
  simp only [bind_ok, len_eq, massert, hatle, decide_true, ite_true]
  split
  · rename_i h0
    have h0' : at_.val = 0 := by rw [h0]; rfl
    apply (spec_ok _).mpr
    simp only [core.mem.swap]
    refine ⟨hv, hE.1, ?_, ?_⟩
    · rw [hE.2, h0']; simp
    · rw [h0']; simp
  split
  · rename_i h0 hn
    have hn' : at_.val = v.nbits.val := by rw [hn]
    apply (spec_ok _).mpr
    refine ⟨hE.1, hv, ?_, ?_⟩
    · rw [hn', ← hlenm, List.take_length]
    · rw [hE.2, hn', ← hlenm, List.drop_length]
  rename_i h0 hn
  have h0' : at_.val ≠ 0 := by intro h; apply h0; exact UScalar.eq_of_val_eq (by simpa using h)
  have hn' : at_.val < v.nbits.val := by
    rcases Nat.lt_or_eq_of_le hat with h | h
    · exact h
    · exfalso; apply hn; exact UScalar.eq_of_val_eq h
  simp only [bits_eq L, bind_ok]
  have hbnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  have hbw : (bitsU L).val = L.w := bitsU_val L
  step as ⟨wq, hwq⟩
  step as ⟨b, hb⟩
  step as ⟨i2, hi2⟩
  have hwqv : wq.val = at_.val / L.w := by rw [hwq, hbw]
  have hbv : b.val = at_.val % L.w := by rw [hb, hbw]
  have hbw' : b.val < L.w := by rw [hbv]; exact Nat.mod_lt _ hw
  have hatwb : at_.val = wq.val * L.w + b.val := by
    rw [hwqv, hbv, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have hwl : wq.val < v.storage.val.length := by
    rw [hv'.1, hwqv]; exact div_lt_blocksFor L _ _ hn'
  have hwl' : wq ≤ alloc.vec.Vec.len v.storage := by
    have := hwl; clear hatwb hwqv hbv hwq hb; scalar_tac
  have hi2v : i2.val = v.nbits.val - at_.val := hi2
  have hdropmodel : ∀ (r : BitVec B), r.nbits = i2 →
      (∀ k, k < i2.val → bitAt L r.storage.val k = bitAt L v.storage.val (at_.val + k)) →
      model L r = (model L v).drop at_.val := by
    intro r hrn hrb
    apply model_ext L r _ (by simp [hrn, hi2v])
    intro k hk
    rw [hrn] at hk
    rw [hrb k hk, List.getElem_drop, model_getElem]
  have htakemodel : ∀ (s : BitVec B), s.nbits = at_ →
      (∀ k, k < at_.val → bitAt L s.storage.val k = bitAt L v.storage.val k) →
      model L s = (model L v).take at_.val := by
    intro s hsn hsb
    apply model_ext L s _ (by simp [hsn]; omega)
    intro k hk
    rw [hsn] at hk
    rw [hsb k hk, List.getElem_take, model_getElem]
  have hm : (decide ¬b = 0#usize || decide (wq ≤ alloc.vec.Vec.len v.storage)) = true := by simp [hwl']
  rw [if_pos hm]; simp only [bind_ok]
  split
  · rename_i hb0
    have hb0' : b.val = 0 := by rw [hb0]; rfl
    apply spec_bind (split_loop0_spec v.storage (alloc.vec.Vec.new B) wq (by simp [alloc.vec.Vec.new]) (by omega))
    intro r hr
    simp only [zero_eq L, bind_ok]
    apply spec_bind (alloc.vec.Vec.resize_spec _ v.storage wq (zeroB L) (L.clone_ok _))
    intro st hst
    apply (spec_ok _).mpr
    have hst' : st.val = v.storage.val.take wq.val := by rw [hst]; simp [List.resize, show wq.val ≤ v.storage.val.length by omega]
    have hrb : ∀ k, bitAt L r.val k = bitAt L v.storage.val (at_.val + k) := by
      intro k; rw [hr, bitAt_drop, hatwb, hb0']; rfl
    have hsb : ∀ k, bitAt L st.val k = (decide (k / L.w < wq.val) && bitAt L v.storage.val k) := by
      intro k; rw [hst', bitAt_take]
    have hatw : at_.val = wq.val * L.w := by omega
    refine ⟨?_, ?_, htakemodel _ rfl (fun k hk => by
        rw [hsb]; have : k / L.w < wq.val := (Nat.div_lt_iff_lt_mul hw).2 (by omega); simp [this]),
      hdropmodel _ rfl (fun k _ => hrb k)⟩
    · rw [valid_iff]
      refine ⟨?_, fun k hk => by rw [hrb]; exact hv'.2 _ (by simp at hk; omega)⟩
      simp only []
      rw [hr, List.length_drop, hv'.1, hi2v, hatw]
      unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
    · rw [valid_iff]
      refine ⟨?_, fun k hk => ?_⟩
      · simp only []; rw [hst']; simp [show wq.val ≤ v.storage.val.length by omega, hatw]
        unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
      · simp only [] at hk
        rw [hsb]
        have : ¬ k / L.w < wq.val := by
          intro h; have := (Nat.div_lt_iff_lt_mul hw).1 h; omega
        simp [this]
  · rename_i hb0
    have hb0' : 0 < b.val := by
      rcases Nat.eq_zero_or_pos b.val with h | h
      · exfalso; apply hb0; exact UScalar.eq_of_val_eq (show b.val = (0#usize).val by simpa using h)
      · exact h
    have hwl'' : wq.val < v.storage.length := hwl
    step as ⟨last, hlast⟩
    step as ⟨i4, hi4⟩
    rw [hlast]
    apply spec_bind (split_loop1_spec L (bitsU L) hbw v.storage (alloc.vec.Vec.new B) b hb0' hbw' wq.val
      (by simp [alloc.vec.Vec.new]) (alloc.vec.Vec.len v.storage) (by simp) hwl i4 hi4)
    rintro ⟨r, l1⟩ ⟨hrl, hl1, hrb⟩
    simp only at hrl hl1 hrb
    simp only [← hatwb] at hrb
    step as ⟨i5, hi5⟩
    apply spec_bind (blocks_for_bits_spec L i2); intro i6 hi6
    have hbf : v.storage.val.length - wq.val - 1 ≤ blocksFor L.w i2.val ∧
        blocksFor L.w i2.val ≤ v.storage.val.length - wq.val := by
      rw [hi2v, hv'.1, hwqv]; rw [hbv] at hb0'
      unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] at hb0' ⊢ <;> omega
    have hgeS : ∀ k, v.storage.val.length * L.w ≤ at_.val + k → bitAt L v.storage.val (at_.val + k) = false :=
      fun k hk => bitAt_ge_len L _ _ hk
    apply spec_bind (Pₘ := fun (v1 : alloc.vec.Vec B) => v1.val.length = blocksFor L.w i2.val ∧
      ∀ k, k / L.w < v1.val.length → bitAt L v1.val k = bitAt L v.storage.val (at_.val + k))
    · split
      · rename_i hle
        have hle' : v.storage.val.length - wq.val ≤ blocksFor L.w i2.val := by
          have : i5.val ≤ i6.val := hle
          rw [hi5, hi6] at this; simpa using this
        obtain ⟨t, ht, htv⟩ := L.shr_ok l1 b hbw'
        rw [ht]; simp only [bind_ok]
        have hpush : r.val.length < Usize.max := by have := v.storage.property; omega
        step as ⟨v1, hv1⟩
        refine ⟨by rw [hv1]; simp [hrl]; omega, ?_⟩
        intro k hk
        rw [hv1] at hk ⊢
        by_cases hk1 : k / L.w < r.val.length
        · rw [bitAt_append_of_lt L _ _ _ hk1]; exact hrb k hk1
        · have hkj : k / L.w = r.val.length := by simp at hk; omega
          rw [bitAt_append_single L _ _ _ hkj, htv, Nat.testBit_shiftRight, hl1]
          have hkm : k % L.w < L.w := Nat.mod_lt _ hw
          have hkw : k / L.w * L.w = r.val.length * L.w := by rw [hkj]
          have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
          have hrl' : r.val.length * L.w + wq.val * L.w + L.w = v.storage.val.length * L.w := by
            rw [hrl, ← Nat.add_mul, ← Nat.succ_mul]; congr 1; omega
          have hlast1 : (v.storage.val.length - 1) * L.w + L.w = v.storage.val.length * L.w := by
            rw [← Nat.succ_mul, show (v.storage.val.length - 1).succ = v.storage.val.length by omega]
          by_cases hlow : b.val + k % L.w < L.w
          · rw [block_bit L _ _ (by omega) _ hlow]
            congr 1; omega
          · rw [testBit_ge_w L _ _ (by omega), hgeS k (by omega)]
      · rename_i hle
        have hle' : ¬ v.storage.val.length - wq.val ≤ blocksFor L.w i2.val := by
          intro h; apply hle
          have : i5.val ≤ i6.val := by rw [hi5, hi6]; simpa using h
          exact this
        apply (spec_ok _).mpr
        exact ⟨by rw [hrl]; omega, hrb⟩
    intro v1 ⟨hv1l, hv1b⟩
    step as ⟨i7, hi7⟩
    apply spec_bind (vec_truncate_spec L v.storage i7); intro v2 hv2
    have hv2l : v2.val.length = blocksFor L.w at_.val := by
      rw [hv2, List.length_take, hi7]
      have : blocksFor L.w at_.val = wq.val + 1 := by rw [hwqv]; exact blocksFor_of_mod_pos L _ (by rw [← hbv]; exact hb0')
      rw [this]; omega
    apply spec_bind (fix_last_block_spec L { storage := v2, nbits := at_ } hv2l)
    intro s' ⟨hsn, hsl, hsb⟩
    apply (spec_ok _).mpr
    simp only at hsn hsl hsb
    have hv1b' : ∀ k, bitAt L v1.val k = bitAt L v.storage.val (at_.val + k) := by
      intro k
      by_cases hk : k / L.w < v1.val.length
      · exact hv1b k hk
      · rw [bitAt_ge_len L _ _ (by have := (Nat.le_div_iff_mul_le hw).1 (by omega : v1.val.length ≤ k / L.w); omega)]
        symm; apply hv'.2
        have : blocksFor L.w i2.val * L.w ≤ k := by
          have := (Nat.le_div_iff_mul_le hw).1 (by omega : v1.val.length ≤ k / L.w); rw [hv1l] at this; exact this
        have := blocksFor_mul_le L i2.val
        omega
    have hsb' : ∀ k, bitAt L s'.storage.val k = (decide (k < at_.val) && bitAt L v.storage.val k) := by
      intro k; rw [hsb, hv2, bitAt_take, hi7]
      by_cases hk : k < at_.val
      · have : k / L.w < wq.val + 1 := by
          have := div_lt_blocksFor L _ _ hk
          rw [blocksFor_of_mod_pos L _ (by rw [← hbv]; exact hb0'), ← hwqv] at this; exact this
        simp [hk, this]
      · simp [hk]
    refine ⟨?_, ?_, htakemodel s' hsn (fun k hk => by rw [hsb']; simp [hk]),
      hdropmodel _ rfl (fun k _ => hv1b' k)⟩
    · rw [valid_iff]
      exact ⟨hv1l, fun k hk => by rw [hv1b']; exact hv'.2 _ (by simp at hk; omega)⟩
    · rw [valid_iff]
      exact ⟨by rw [hsl, hsn, hv2l], fun k hk => by rw [hsb']; simp [show ¬ k < at_.val by rw [hsn] at hk; omega]⟩

end
end bit_vec.Proofs
