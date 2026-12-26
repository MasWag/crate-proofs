import Split
open Aeneas Aeneas.Std Result WP
namespace bit_vec.Proofs.Partition
open bit_vec.Spec
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem split_vec (v : alloc.vec.Vec B) (w : Usize) (hw : w.val ≤ v.val.length) :
    alloc.vec.Vec.split_off core.clone.CloneGlobal v w ⦃ r =>
      r.1.val = v.val.drop w.val ∧ r.2.val = v.val.take w.val ⦄ := by
  simp [alloc.vec.Vec.split_off,hw,spec_ok]

theorem shorten_vec (v : alloc.vec.Vec B) (w : Usize) :
    alloc.vec.Vec.truncate alloc.alloc.Global v w ⦃ r => r.val = v.val.take w.val ⦄ := by
  simp [alloc.vec.Vec.truncate,spec_ok]

theorem split_off_eq (v : BitVec B) (hv : Valid L v) (at_ : Usize) (hat : at_.val ≤ v.nbits.val) :
    ∃ r v', BitVec.split_off inst v at_ = ok (r, v') ∧
      Valid L r ∧ Valid L v' ∧
      model L v' = (model L v).take at_.val ∧ model L r = (model L v).drop at_.val := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  suffices hs : spec (BitVec.split_off inst v at_) (fun (p : BitVec B × BitVec B) =>
      Valid L p.1 ∧ Valid L p.2 ∧ model L p.2 = (model L v).take at_.val ∧ model L p.1 = (model L v).drop at_.val) by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := spec_iff_exists.1 hs
    exact ⟨a, b, h1, h2⟩
  have hlenm : (model L v).length = v.nbits.val := by simp
  have hE := empty_valid L ({ storage := alloc.vec.Vec.new B, nbits := 0#usize } : BitVec B) (by simp [alloc.vec.Vec.new]) (by simp)
  unfold BitVec.split_off BitVec.ensure_invariant BitVec.Insts.CoreDefaultDefault.default
  have hatle : at_ ≤ v.nbits := by scalar_tac
  simp only [bind_ok, len_eq, massert, hatle, ite_true]
  split
  · rename_i h0
    have h0' : at_.val = 0 := by rw [h0]; rfl
    apply (spec_ok _).mpr
    simp only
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
  split
  · rename_i hb0
    have hb0' : b.val = 0 := by rw [hb0]; rfl
    apply spec_bind (split_vec v.storage wq (by omega))
    rintro ⟨r,st⟩ ⟨hr,hst'⟩
    simp only at hr hst'
    apply (spec_ok _).mpr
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
    step as ⟨i3, hi3⟩
    simp only [alloc.vec.Vec.reserve, bind_ok]
    step as ⟨slice, hs, hsl⟩
    simp only [core.slice.Slice.iter, bind_ok]
    obtain ⟨it,he,ht⟩ := next_eq (⟨slice,0⟩ : core.slice.iter.Iter B)
    have hr : rest (⟨slice,0⟩ : core.slice.iter.Iter B) = v.storage.val.drop wq.val := by
      simp [rest, hs]
    rw [hr, List.head?_drop, List.getElem?_eq_getElem hwl] at he
    rw [hr,List.tail_drop] at ht
    obtain ⟨⟨r,l1⟩, hlo, hrl, hl1, hrb⟩ := spec_iff_exists.1
      (split_loop1_spec L (bitsU L) hbw v.storage (alloc.vec.Vec.new B) b hb0' hbw' wq.val
      (by simp [alloc.vec.Vec.new]) hwl it ht)
    simp only at hrl hl1 hrb
    simp only [← hatwb] at hrb
    simp only [he,bind_ok,core.option.Option.unwrap]
    change spec (do
      let last ← (ok (v.storage.val[wq.val]'hwl) : Result B)
      let (v1,last1) ← BitVec.split_off_loop inst (bitsU L) it (alloc.vec.Vec.new B) b last
      let i4 ← v.storage.len - wq
      let i5 ← blocks_for_bits inst i2
      let v2 ← if i4 ≤ i5 then do
        let t ← inst.coreopsbitShrSelfUsizeSelfInst.shr last1 b
        alloc.vec.Vec.push v1 t
        else ok v1
      let i6 ← wq + 1#usize
      let v3 ← alloc.vec.Vec.truncate alloc.alloc.Global v.storage i6
      let self1 ← BitVec.fix_last_block inst { storage := v3, nbits := at_ }
      ok (({ storage := v2, nbits := i2 } : BitVec B), self1)) _
    rw [bind_ok]
    simp only [hlo, bind_ok]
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
    apply spec_bind (shorten_vec v.storage i7); intro v2 hv2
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

def split_off_release_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v : BitVec B) (at_ : Usize),
    (Valid L v → at_.val ≤ v.nbits.val →
      ∃ r v', BitVec.split_off inst v at_ = ok (r, v') ∧
        Valid L r ∧ Valid L v' ∧
        model L v' = (model L v).take at_.val ∧ model L r = (model L v).drop at_.val) ∧
    (v.nbits.val < at_.val →
      ∃ e, BitVec.split_off inst v at_ = fail e)

theorem api_split_off_release : split_off_release_contract.{u} := by
  intro B inst L v at_
  refine ⟨fun hv hat => split_off_eq L v hv at_ hat, fun h => ⟨Error.assertionFailure, ?_⟩⟩
  unfold BitVec.split_off BitVec.ensure_invariant
  have : ¬ at_.val ≤ v.nbits.val := by omega
  simp [massert, len_eq, this]

end bit_vec.Proofs.Partition
