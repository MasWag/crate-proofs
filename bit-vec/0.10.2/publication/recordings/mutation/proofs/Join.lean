import Insert

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs.Join
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem bitAt_take (s : List B) (m k : Nat) :
    bitAt L (s.take m) k = (decide (k / L.w < m) && bitAt L s k) := by
  unfold bitAt blockVal
  rw [List.getElem?_take]
  by_cases h : k / L.w < m <;> simp [h]

theorem is_last_block_fixed_valid (s : BitVec B) (hs : Valid L s) :
    BitVec.is_last_block_fixed inst s = ok true := by
  have hw := w_pos L
  have hs' := (valid_iff L s).1 hs
  unfold BitVec.is_last_block_fixed BitVec.last_block_with_mask
  simp only [len_eq, bits_eq L, one_eq L, bind_ok]
  apply eq_ok_of_spec
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  step as ⟨e, he⟩
  have ee : e.val = s.nbits.val % L.w := by rw [he, bitsU_val]
  split
  · rename_i hpos
    have hel : e.val < L.w := by rw [ee]; exact Nat.mod_lt _ hw
    have hep : 0 < e.val := by scalar_tac
    obtain ⟨f, hf, hfv⟩ := L.shl_ok (oneB L) e hel
    have hf2 := shl_one_toNat L e hel f hfv
    have h1 : L.toNat (oneB L) ≤ L.toNat f := by rw [hf2, toNat_oneB]; exact Nat.one_le_two_pow
    obtain ⟨m, hm, hmv⟩ := L.sub_ok f (oneB L) h1
    simp only [hf, hm, bind_ok]
    have hblk := blocksFor_of_mod_pos L s.nbits.val (by rw [← ee]; exact hep)
    have hlpos : 0 < s.storage.val.length := by rw [hs'.1, hblk]; exact Nat.succ_pos _
    step as ⟨j, hj⟩
    have hjv : j = s.storage.val.length - 1 := by scalar_tac
    have hjl : j < s.storage.length := by
      have : j < s.storage.val.length := by omega
      exact this
    step as ⟨lb, hlb⟩
    simp only [not_eq L, and_eq L, zero_eq L, eq_eq L, bind_ok, toNat_andB, toNat_notB,
      toNat_zeroB, spec_ok]
    simp only [decide_eq_true_eq]
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.testBit_and, testBit_two_pow_sub_one_sub _ _ _ (by rw [hmv, hf2, toNat_oneB]; omega),
      hmv, hf2, toNat_oneB, Nat.testBit_two_pow_sub_one, Nat.zero_testBit, hlb]
    have hjj : j = s.nbits.val / L.w := by rw [hjv, hs'.1, hblk]; simp
    by_cases ht : t < L.w
    · by_cases hte : t < e.val
      · simp [hte]
      · have := hs'.2 (j * L.w + t) (by
          rw [hjj]; have := Nat.div_add_mod s.nbits.val L.w
          rw [ee] at hte; nlinarith [Nat.mul_comm (s.nbits.val / L.w) L.w])
        rw [bitAt_div_mod L _ _ _ ht, blockVal_of_lt L _ _ (by omega)] at this
        simp [this]
    · simp [ht]
  · simp


set_option maxHeartbeats 3000000
/-- Concatenated bit function: `s` below `n`, then `t` shifted by `n`. -/
def catBit (s t : List B) (n k : Nat) : Bool :=
  if k < n then bitAt L s k else bitAt L t (k - n)

theorem append_loop1_spec (bits : Usize) (hbits : bits.val = L.w) (S O : alloc.vec.Vec B)
    (n : Nat) (b : Usize) (hb0 : 0 < b.val) (hbw : b.val < L.w)
    (hSl : 0 < S.val.length) (hn : n = (S.val.length - 1) * L.w + b.val)
    (hSz : ∀ k, n ≤ k → bitAt L S.val k = false)
    (hmax : S.val.length + O.val.length ≤ Usize.max) :
    BitVec.append_loop inst bits ⟨O,0⟩ S b ⦃ r =>
      r.val.length = S.val.length + O.val.length ∧
      ∀ k, bitAt L r.val k = (decide (k < n + O.val.length * L.w) && catBit L S.val O.val n k) ⦄ := by
  have hw := w_pos L
  unfold BitVec.append_loop
  apply loop.spec_decr_nat (fun (x : alloc.vec.drain.Drain B alloc.alloc.Global × alloc.vec.Vec B) => O.val.length - x.1.i)
    (fun x => x.1.src = O ∧ x.1.i ≤ O.val.length ∧ x.2.val.length = S.val.length + x.1.i ∧
      ∀ k, bitAt L x.2.val k = (decide (k < n + x.1.i * L.w) && catBit L S.val O.val n k))
  · rintro ⟨⟨src,i⟩,a⟩ ⟨hs,hi,hal,hab⟩
    simp only at hs hi hal hab
    subst src
    unfold BitVec.append_loop.body
    simp only [alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next]
    by_cases hlt' : i < O.val.length
    · let blk := O.val[i]
      have hblk : blk = O.val[i] := rfl
      have hob : ∀ u, u < L.w → (L.toNat blk).testBit u = bitAt L O.val (i * L.w + u) := by
        intro u hu; rw [hblk, block_bit L _ _ hlt' u hu]
      let j := a.val.length - 1
      have hjv : j = S.val.length + i - 1 := by simp [j,hal]
      have hjl : j < a.val.length := by omega
      let last := a.val[j]
      have hlast : last = a.val[j] := rfl
      have hl : a.slice.val.getLast? = some last := by
        rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem hjl
      let back := fun x => Aeneas.Std.alloc.vec.Vec.from (a.val.set j x) (by simp)
      have hback : ∀ x, (back x).val = a.val.set j x := by simp [back]
      simp only [dite_eq_left hlt', bind_ok, lift, Aeneas.Std.alloc.vec.Vec.deref_mut,
        core.slice.Slice.last_mut, core.option.Option.unwrap]
      change (do
        let (last, unwrap_back) ← core.option.Option.unwrap (MutLast.mk a.slice.val.getLast?)
        let t ← inst.coreopsbitShlSelfUsizeSelfInst.shl blk b
        let last1 ← inst.coreopsbitBitOrAssignInst.bitor_assign last t
        let v1 : alloc.vec.Vec B := ⟨match unwrap_back last1 with | none => a.slice | some x => a.slice.setAtNat j x⟩
        let i1 ← bits - b
        let t1 ← inst.coreopsbitShrSelfUsizeSelfInst.shr blk i1
        let v2 ← Aeneas.Std.alloc.vec.Vec.push v1 t1
        ok (ControlFlow.cont (β := alloc.vec.Vec B) ((⟨O,i+1⟩ : alloc.vec.drain.Drain B alloc.alloc.Global),v2))) ⦃ x => _ ⦄
      have huu : core.option.Option.unwrap (MutLast.mk (some last)) = ok (last, fun x : B => some x) := rfl
      rw [hl, huu, bind_ok]
      obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok blk b hbw
      change (do
        let t ← inst.coreopsbitShlSelfUsizeSelfInst.shl blk b
        let last1 ← inst.coreopsbitBitOrAssignInst.bitor_assign last t
        let v1 : alloc.vec.Vec B := back last1
        let i1 ← bits - b
        let t1 ← inst.coreopsbitShrSelfUsizeSelfInst.shr blk i1
        let v2 ← Aeneas.Std.alloc.vec.Vec.push v1 t1
        ok (ControlFlow.cont (β := alloc.vec.Vec B) ((⟨O,i+1⟩ : alloc.vec.drain.Drain B alloc.alloc.Global),v2))) ⦃ x => _ ⦄
      rw [ht1]; simp only [bind_ok]
      obtain ⟨t2, ht2, ht2v⟩ := L.bitor_assign_ok last t1
      rw [ht2]; simp only [bind_ok]
      step as ⟨i4, hi4⟩
      have hi4w : i4.val < L.w := by omega
      obtain ⟨t3, ht3, ht3v⟩ := L.shr_ok blk i4 hi4w
      rw [ht3]; simp only [bind_ok]
      have hpl : (back t2).val.length < Usize.max := by rw [hback]; simp; omega
      step as ⟨a3, ha3⟩

      have hlen2 : (back t2).val.length = S.val.length + i := by rw [hback]; simp [hal]
      have hpos : n + i * L.w = j * L.w + b.val := by
        rw [hn, hjv]
        have : S.val.length + i - 1 = (S.val.length - 1) + i := by omega
        rw [this, Nat.add_mul]; omega
      have hsucc : (i + 1) * L.w = i * L.w + L.w := Nat.succ_mul _ _
      have hjsucc : (j + 1) * L.w = j * L.w + L.w := Nat.succ_mul _ _
      refine ⟨by omega, ?_, ?_, by omega⟩
      · rw [ha3, hback]; simp [hal]; omega
      · intro k
        have hkm : k % L.w < L.w := Nat.mod_lt _ hw
        have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
        rw [ha3]
        by_cases hk1 : k / L.w < S.val.length + i
        · rw [bitAt_append_of_lt L _ _ _ (by omega), hback]
          rw [bitAt_set L _ _ _ (by omega)]
          split
          · rename_i hkj
            have hk' : k = j * L.w + k % L.w := by rw [← hkj]; omega
            rw [ht2v, Nat.testBit_or, ht1v, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hlast,
              block_bit L _ _ hjl _ hkm, ← hk', hab k]
            unfold catBit
            by_cases hkb : k % L.w < b.val
            · have h1 : k < n + i * L.w := by omega
              have h2 : k < n + (i + 1) * L.w := by omega
              simp [hkm, hkb, h1, h2]
            · have h1 : ¬ k < n + i * L.w := by omega
              have h2 : k < n + (i + 1) * L.w := by omega
              have h3 : ¬ k < n := by omega
              rw [hob _ (by omega)]
              simp [hkm, h1, h2, h3, show b.val ≤ k % L.w by omega]
              congr 1; omega
          · rename_i hkj
            rw [hab k]
            have hklt : k / L.w < j := by omega
            have := (Nat.div_lt_iff_lt_mul hw).1 hklt
            have h1 : k < n + i * L.w := by omega
            have h2 : k < n + (i + 1) * L.w := by omega
            simp [h1, h2]
        · have hge : (back t2).val.length ≤ k / L.w := by rw [hlen2]; omega
          unfold bitAt blockVal
          rw [List.getElem?_append_right hge]
          rcases (show k / L.w = j + 1 ∨ j + 1 < k / L.w by omega) with hkj | hkj
          · rw [hlen2, show k / L.w - (S.val.length + i) = 0 by omega]
            simp only [List.getElem?_cons_zero]
            rw [ht3v, Nat.testBit_shiftRight, hi4, hbits]
            have hk' : k = j * L.w + L.w + k % L.w := by
              have : k / L.w * L.w = (j + 1) * L.w := by rw [hkj]
              omega
            have h3 : ¬ k < n := by omega
            unfold catBit
            by_cases hkb : k % L.w < b.val
            · have h2 : k < n + (i + 1) * L.w := by omega
              rw [hob _ (by omega)]
              simp [h3, h2]
              congr 1; omega
            · have h2 : ¬ k < n + (i + 1) * L.w := by omega
              rw [testBit_ge_w L _ _ (by omega)]; simp [h2]
          · rw [List.getElem?_eq_none (by simp; omega)]
            have : (j + 2) * L.w ≤ k := (Nat.le_div_iff_mul_le hw).1 (by omega)
            have h2 : ¬ k < n + (i + 1) * L.w := by
              rw [show (j + 2) * L.w = j * L.w + L.w + L.w by ring] at this; omega
            simp [h2]
    · simp only [dite_eq_right hlt', bind_ok]
      apply (spec_ok _).mpr
      have : i = O.val.length := by omega
      exact ⟨hal ▸ by rw [this], by intro k; rw [hab k, this]⟩
  · refine ⟨rfl, by simp, by simp, ?_⟩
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
    ∃ v' o', BitVec.append inst v o = ok (v', o') ∧
      Valid L v' ∧ Valid L o' ∧ model L v' = model L v ++ model L o ∧ model L o' = [] := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have ho' := (valid_iff L o).1 ho
  suffices hs : spec (BitVec.append inst v o) (fun (p : BitVec B × BitVec B) =>
      Valid L p.1 ∧ Valid L p.2 ∧ model L p.1 = model L v ++ model L o ∧ model L p.2 = []) by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := spec_iff_exists.1 hs
    exact ⟨a, b, h1, h2⟩
  unfold BitVec.append BitVec.ensure_invariant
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
    intro k hk; unfold catBit; rw [ite_eq_right (by omega)]; exact ho'.2 _ (by omega)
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
    have hc : (v.storage.val ++ o.storage.val).length ≤ Usize.max := by
      rw [List.length_append, hv'.1, ho'.1]; unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
    let S := alloc.vec.Vec.from (v.storage.val ++ o.storage.val) hc
    have hS : S.val = v.storage.val ++ o.storage.val := by simp [S]
    simp only [alloc.vec.Vec.append, dite_eq_left hc, bind_ok]
    apply (spec_ok _).mpr
    have hO := hO0 (alloc.vec.Vec.new B) rfl
    have hSb : ∀ k, bitAt L S.val k = catBit L v.storage.val o.storage.val v.nbits.val k := by
      intro k; rw [hS]; unfold catBit
      by_cases hk : k < v.nbits.val
      · rw [ite_eq_left hk, bitAt_append_of_lt L _ _ _ (by rw [hv'.1]; exact div_lt_blocksFor L _ _ hk)]
      · rw [ite_eq_right hk, bitAt_append_right L _ _ _ (by omega), hlenS]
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
    simp only [alloc.vec.Vec.reserve, alloc.vec.Vec.drain, bind_ok]
    apply spec_bind (append_loop1_spec L (bitsU L) hbw v.storage o.storage v.nbits.val b1
      (by rw [hb1v]; exact hb0') hb1w (by rw [hLs]; exact Nat.succ_pos _) hnS hv'.2 hcnt)
    intro r ⟨hrl, hrb⟩
    have hO := hO0 (alloc.vec.Vec.new B) rfl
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
      let r2 := alloc.vec.Vec.from r.val.dropLast (by rw [List.length_dropLast]; exact le_trans (Nat.sub_le _ _) r.property)
      have hr2 : r2.val = r.val.take (r.val.length-1) := by simp [r2, List.dropLast_eq_take]
      simp only [alloc.vec.Vec.pop, bind_ok]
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
universe u
def append_release_contract : Prop :=
  ∀ {B : Type u} (inst : BitBlock B) (L : LawfulBlock inst) (v o : BitVec B),
    Valid L v → Valid L o →
    (v.nbits.val + o.nbits.val ≤ Usize.max →
      ∃ v' o', BitVec.append inst v o = ok (v', o') ∧
        Valid L v' ∧ Valid L o' ∧
        model L v' = model L v ++ model L o ∧ model L o' = []) ∧
    (Usize.max < v.nbits.val + o.nbits.val →
      ∃ e, BitVec.append inst v o = fail e)

theorem append_overflow {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst) (v o : BitVec B)
    (ho : Valid L o) (h : Usize.max < v.nbits.val + o.nbits.val) :
    ∃ e, BitVec.append inst v o = fail e := by
  have hw := w_pos L
  refine ⟨Error.integerOverflow, ?_⟩
  unfold BitVec.append BitVec.ensure_invariant
  simp only [bind_ok, is_last_block_fixed_valid L o ho, massert, ite_true, len_eq, bits_eq L]
  have hbnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  obtain ⟨b1, hb1, hb1v⟩ := spec_iff_exists.1 (Usize.rem_spec v.nbits hbnz)
  rw [hb1]; simp only [bind_ok]
  obtain ⟨om, hom, homv⟩ := spec_iff_exists.1 (Usize.rem_spec o.nbits hbnz)
  rw [hom]; simp only [bind_ok]
  have hb1w : b1.val < L.w := by rw [hb1v, bitsU_val]; exact Nat.mod_lt _ hw
  have homw : om.val < L.w := by rw [homv, bitsU_val]; exact Nat.mod_lt _ hw
  have hU : 128 ≤ Usize.max := by
    rcases Usize.bounds_eq with hm|hm <;> rw [hm] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have := w_le L
  obtain ⟨i3, hi3, _⟩ := spec_iff_exists.1 (Usize.add_spec (x := b1) (y := om) (by omega))
  rw [hi3]; simp only [bind_ok]
  rw [usize_add_overflow _ _ h]
  split <;> (try split) <;> simp

theorem api_append_release : append_release_contract.{u} := by
  intro B inst L v o hv ho
  exact ⟨fun hmax => append_eq L v o hv ho hmax, fun h => append_overflow L v o ho h⟩

end bit_vec.Proofs.Join
