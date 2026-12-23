import Proofs.Ops4

/-! # Binary block operations through `process_adapted` -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

theorem getElem_of_eq {α : Type _} {l l' : List α} (h : l = l') (j : Nat) (hj : j < l.length) :
    l[j]'hj = l'[j]'(h ▸ hj) := by subst h; rfl

theorem saturating_sub_val (x y : Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have hx := x.hBounds
  have : x.val - y.val < 2 ^ UScalarTy.Usize.numBits := by omega
  show (BitVec.ofNat _ (Max.max 0 (x.val - y.val))).toNat = x.val - y.val
  rw [BitVec.toNat_ofNat, Nat.max_eq_right (Nat.zero_le _), Nat.mod_eq_of_lt this]

section
universe u v
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

/-- The block list after updating the first `i` blocks of `s` with `g`. -/
def headMap (g : B → B → B) (s t : List B) (i : Nat) : List B :=
  (List.zipWith g s t).take i ++ s.drop i

theorem headMap_length (g : B → B → B) (s t : List B) (i : Nat) (hst : s.length = t.length)
    (hi : i ≤ s.length) : (headMap g s t i).length = s.length := by
  simp [headMap, hst]; omega

theorem headMap_getElem_lt (g : B → B → B) (s t : List B) (i j : Nat) (hst : s.length = t.length)
    (hi : i ≤ s.length) (hj : j < i) :
    (headMap g s t i)[j]'(by rw [headMap_length g s t i hst hi]; omega) =
      g (s[j]'(by omega)) (t[j]'(by omega)) := by
  unfold headMap
  rw [List.getElem_append_left (by simp; omega)]
  simp

theorem headMap_getElem_ge (g : B → B → B) (s t : List B) (i j : Nat) (hst : s.length = t.length)
    (hi : i ≤ s.length) (hj : i ≤ j) (hj2 : j < s.length) :
    (headMap g s t i)[j]'(by rw [headMap_length g s t i hst hi]; omega) = s[j] := by
  unfold headMap
  rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
  congr 1; simp; omega

theorem headMap_succ (g : B → B → B) (s t : List B) (i : Nat) (hst : s.length = t.length)
    (hi : i < s.length) :
    (headMap g s t i).set i (g (s[i]) (t[i]'(by omega))) = headMap g s t (i + 1) := by
  apply List.ext_getElem
  · simp [headMap_length g s t i hst (by omega), headMap_length g s t (i + 1) hst (by omega)]
  · intro j h1 h2
    rw [List.getElem_set]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, headMap_getElem_lt g s t (i + 1) i hst (by omega) (by omega)]
    · rw [if_neg hij]
      by_cases hj : j < i
      · rw [headMap_getElem_lt g s t i j hst (by omega) hj,
          headMap_getElem_lt g s t (i + 1) j hst (by omega) (by omega)]
      · rw [headMap_getElem_ge g s t i j hst (by omega) (by omega) (by simp [headMap_length g s t i hst (by omega)] at h1; omega),
          headMap_getElem_ge g s t (i + 1) j hst (by omega) (by omega) (by simp [headMap_length g s t i hst (by omega)] at h1; omega)]

theorem process_loop_spec {F : Type v} (fm : core.ops.function.FnMut F (B × B) B) (g : B → B → B)
    (hop : ∀ c a b, fm.call_mut c (a, b) = ok (g a b, c))
    (s t : alloc.vec.Vec B) (op : F) (full : Usize)
    (hst : s.val.length = t.val.length) (hfull : full.val ≤ s.val.length) :
    adapted.BitVec.process_adapted_loop inst fm s t op (zeroB L) full 0#usize ⦃ res =>
      res.1.val = headMap g s.val t.val full.val ∧ res.2.1 = op ∧
      (L.toNat res.2.2 = 0 ↔ ∀ j (h1 : j < s.val.length) (h2 : j < t.val.length), j < full.val →
        L.toNat (s.val[j]) = L.toNat (g (s.val[j]) (t.val[j]))) ⦄ := by
  unfold adapted.BitVec.process_adapted_loop
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec B × F × B × Usize) => full.val - x.2.2.2.val)
    (fun x => x.2.2.2.val ≤ full.val ∧ x.1.val = headMap g s.val t.val x.2.2.2.val ∧ x.2.1 = op ∧
      (L.toNat x.2.2.1 = 0 ↔ ∀ j (h1 : j < s.val.length) (h2 : j < t.val.length), j < x.2.2.2.val →
        L.toNat (s.val[j]) = L.toNat (g (s.val[j]) (t.val[j]))))
  · intro x hx
    obtain ⟨v2, op1, ch, i⟩ := x
    simp only at hx
    obtain ⟨hi, hv2, hop1, hch⟩ := hx
    unfold adapted.BitVec.process_adapted_loop.body
    by_cases hlt : i < full
    · simp only [hlt, ite_true]
      have hlt' : i.val < full.val := by scalar_tac
      have hl2 : v2.val.length = s.val.length := by rw [hv2, headMap_length g _ _ _ hst (by omega)]
      have ha : i.val < v2.length := by
        have : i.val < v2.val.length := by omega
        exact this
      have hb : i.val < t.length := by
        have : i.val < t.val.length := by omega
        exact this
      step as ⟨a, ha'⟩
      step as ⟨b, hb'⟩
      have hai : a = s.val[i.val]'(by omega) := by
        rw [ha']; simp only [hv2]; exact headMap_getElem_ge g _ _ _ _ hst (by omega) (le_refl _) (by omega)
      simp only [hop, bind_ok, xor_eq L, or_assign_eq L]
      step as ⟨x, back, _, hback⟩
      step as ⟨i', hi'⟩
      refine ⟨by omega, ?_, hop1, ?_, by omega⟩
      · simp only [hback, alloc.vec.Vec.set_val_eq, hv2, hai, hb', hi']
        exact headMap_succ g _ _ _ hst (by omega)
      · rw [toNat_orAsB, Nat.or_eq_zero_iff, hch, toNat_xorB, Nat.xor_eq_zero_iff, hai, hb']
        constructor
        · rintro ⟨h1, h2⟩ j hj1 hj2 hj
          by_cases hji : j < i.val
          · exact h1 j hj1 hj2 hji
          · have : j = i.val := by omega
            subst this; exact h2
        · intro h
          exact ⟨fun j hj1 hj2 hj => h j hj1 hj2 (by omega), h i.val (by omega) (by omega) (by omega)⟩
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : i.val = full.val := by scalar_tac
      simp only []
      rw [← this]
      exact ⟨hv2, hop1, hch⟩
  · refine ⟨by simp, ?_, rfl, ?_⟩
    · simp [headMap]
    · simp only [toNat_zeroB, true_iff]
      intro j _ _ h; simp at h

theorem headMap_full (g : B → B → B) (s t : List B) (hst : s.length = t.length) :
    headMap g s t s.length = List.zipWith g s t := by
  simp [headMap, hst]

/-- Bit `k` of the final storage, expressed blockwise. -/
theorem bitAt_of_blocks (F s : List B) (k : Nat) (hF : k / L.w < F.length) :
    bitAt L F k = (L.toNat (F[k / L.w])).testBit (k % L.w) := by
  unfold bitAt; rw [blockVal_of_lt L _ _ hF]

theorem process_final (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) (hn : v.nbits = o.nbits)
    (h : Bool → Bool → Bool) (Fs : List B) (ch : B)
    (hFlen : Fs.length = v.storage.val.length)
    (hbits : ∀ k, k < v.nbits.val → bitAt L Fs k = h (bitAt L v.storage.val k) (bitAt L o.storage.val k))
    (hpad : ∀ k, v.nbits.val ≤ k → bitAt L Fs k = false)
    (hch : L.toNat ch = 0 ↔ ∀ j (h1 : j < v.storage.val.length) (h2 : j < Fs.length),
      L.toNat (v.storage.val[j]) = L.toNat (Fs[j]))
    (st : alloc.vec.Vec B) (hst : st.val = Fs) :
    Valid L { storage := st, nbits := v.nbits } ∧
      model L { storage := st, nbits := v.nbits } = List.zipWith h (model L v) (model L o) ∧
      (!decide (L.toNat ch = 0)) = decide (model L { storage := st, nbits := v.nbits } ≠ model L v) := by
  have hv' := (valid_iff L v).1 hv
  have hval : Valid L { storage := st, nbits := v.nbits } := by
    rw [valid_iff]
    refine ⟨by simp [hst, hFlen, hv'.1], ?_⟩
    intro k hk; simp only [hst]; exact hpad k hk
  refine ⟨hval, ?_, ?_⟩
  · apply model_ext L _ _ (by simp [hn])
    intro k hk
    simp only [hst] at *
    rw [hbits k hk, List.getElem_zipWith, model_getElem, model_getElem]
  · have heq := blocks_eq_iff_model L { storage := st, nbits := v.nbits } v hval hv rfl
    by_cases hc : L.toNat ch = 0
    · have hall := hch.1 hc
      have : model L { storage := st, nbits := v.nbits } = model L v := by
        apply heq.1
        intro j h1 h2
        simp only [hst] at h1 ⊢
        exact (hall j h2 h1).symm
      simp [hc, this]
    · have : model L { storage := st, nbits := v.nbits } ≠ model L v := by
        intro hm
        apply hc
        apply hch.2
        intro j h1 h2
        have := (heq.2 hm) j (by simp [hst]; exact h2) h1
        simp only [hst] at this
        exact this.symm
      simp [hc, this]

theorem process_spec {F : Type v} (fm : core.ops.function.FnMut F (B × B) B) (g : B → B → B)
    (h : Bool → Bool → Bool)
    (hop : ∀ c a b, fm.call_mut c (a, b) = ok (g a b, c))
    (hg : ∀ x y t, t < L.w → (L.toNat (g x y)).testBit t = h ((L.toNat x).testBit t) ((L.toNat y).testBit t))
    (tail : Bool) (htail : tail = false → h false false = false)
    (v o : BitVec B) (hv : Valid L v) (ho : Valid L o) (hn : v.nbits = o.nbits) (op : F) :
    adapted.BitVec.process_adapted inst fm v o op tail ⦃ c v' =>
      Valid L v' ∧ model L v' = List.zipWith h (model L v) (model L o) ∧
      c = decide (model L v' ≠ model L v) ⦄ := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  have ho' := (valid_iff L o).1 ho
  have hlen : v.storage.val.length = o.storage.val.length := by rw [hv'.1, ho'.1, hn]
  unfold adapted.BitVec.process_adapted
  have hlenU : alloc.vec.Vec.len v.storage = alloc.vec.Vec.len o.storage := by
    apply UScalar.eq_of_val_eq; simpa using hlen
  simp only [len_eq, bind_ok, massert, hn, hlenU, ite_true, decide_true, zero_eq L, bits_eq L]
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  step as ⟨e, he⟩
  have ee : e.val = o.nbits.val % L.w := by rw [he, bitsU_val]
  have hblkv : v.storage.val.length = blocksFor L.w o.nbits.val := by rw [hv'.1, hn]
  -- bits of `g` blocks
  have hgbit : ∀ k (hk : k / L.w < v.storage.val.length),
      (L.toNat (g (v.storage.val[k / L.w]'hk) (o.storage.val[k / L.w]'(by omega)))).testBit (k % L.w) =
        h (bitAt L v.storage.val k) (bitAt L o.storage.val k) := by
    intro k hk
    rw [hg _ _ _ (Nat.mod_lt _ hw)]
    unfold bitAt; rw [blockVal_of_lt L _ _ hk, blockVal_of_lt L _ _ (by omega)]
  by_cases hB : tail = true ∧ e.val ≠ 0
  · -- the last block is masked separately
    obtain ⟨htl, he0⟩ := hB
    have hne : (e != 0#usize) = true := by
      rw [bne_iff_ne]; intro h0; apply he0; rw [h0]; rfl
    simp only [htl, hne, ite_true, bind_ok, lift]
    have hep : 0 < o.nbits.val % L.w := by omega
    have hL : v.storage.val.length = o.nbits.val / L.w + 1 := by rw [hblkv, blocksFor_of_mod_pos L _ hep]
    have hLpos : 0 < v.storage.val.length := by rw [hL]; exact Nat.succ_pos _
    have hfull : (core.num.Usize.saturating_sub o.storage.len 1#usize).val = v.storage.val.length - 1 := by
      rw [saturating_sub_val]; simp [hlen]
    have hle : core.num.Usize.saturating_sub o.storage.len 1#usize ≤ o.storage.len := by
      have : (core.num.Usize.saturating_sub o.storage.len 1#usize).val ≤ (o.storage.len).val := by
        rw [hfull]; simp [hlen]
      scalar_tac
    simp only [hle, ite_true, bind_ok]
    apply spec_bind (process_loop_spec L fm g hop v.storage o.storage op _ hlen (by rw [hfull]; omega))
    rintro ⟨v2, op1, ch1⟩ ⟨hv2, hop1, hch1⟩
    simp only at hv2 hop1 hch1
    subst hop1
    have hv2l : v2.val.length = v.storage.val.length := by
      rw [hv2, headMap_length g _ _ _ hlen (by rw [hfull]; omega)]
    step as ⟨i4, hi4⟩
    have hv2len : (alloc.vec.Vec.len v2).val = v.storage.val.length := by simp [hv2l]
    have hi41 : i4 = 1#usize := by
      apply UScalar.eq_of_val_eq; rw [hi4, hv2len, hfull]; simp; omega
    simp only [hi41, ite_true, one_eq L]
    have hel : e.val < L.w := by rw [ee]; exact Nat.mod_lt _ hw
    obtain ⟨f, hf, hfv⟩ := L.shl_ok (oneB L) e hel
    have hf2 := shl_one_toNat L e hel f hfv
    have h1 : L.toNat (oneB L) ≤ L.toNat f := by rw [hf2, toNat_oneB]; exact Nat.one_le_two_pow
    obtain ⟨m, hm, hmv⟩ := L.sub_ok f (oneB L) h1
    simp only [hf, hm, bind_ok]
    set full := core.num.Usize.saturating_sub o.storage.len 1#usize with hfulldef
    have hfl : full.val < v2.length := by
      have : full.val < v2.val.length := by rw [hv2l, hfull]; omega
      exact this
    have hfl2 : full.val < o.storage.length := by
      have : full.val < o.storage.val.length := by rw [← hlen, hfull]; omega
      exact this
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hai : a = v.storage.val[full.val]'(by rw [hfull]; omega) := by
      rw [ha]; simp only [hv2]
      exact headMap_getElem_ge g _ _ _ _ hlen (by rw [hfull]; omega) (le_refl _) (by rw [hfull]; omega)
    simp only [hop, bind_ok, and_eq L, xor_eq L, or_assign_eq L]
    step as ⟨pr, hh1, hback⟩
    obtain ⟨x, back⟩ := pr
    simp only at hback
    simp only [ne_eq L, bind_ok, spec_ok, uncurry'_pair]
    apply spec_bind (Pₘ := fun p => p = (back (andB L (g a b) m), orAsB L ch1 (xorB L a (andB L (g a b) m))))
    · exact (spec_ok _).mpr rfl
    rintro _ rfl
    refine (spec_ok _).mpr ?_
    simp only [uncurry'_pair, toNat_zeroB]
    rw [← hn]
    apply process_final L v o hv ho hn h (v2.val.set full.val (andB L (g a b) m)) _ (by simp [hv2l])
    · -- bits below `nbits`
      intro k hk
      have hkj : k / L.w < v.storage.val.length := by rw [hblkv, ← hn]; exact div_lt_blocksFor L _ _ hk
      rw [bitAt_of_blocks L _ v.storage.val k (by simp [hv2l]; exact hkj), List.getElem_set]
      split
      · rename_i hj
        rw [toNat_andB, Nat.testBit_and, hmv, hf2, toNat_oneB, Nat.testBit_two_pow_sub_one, hai, hb]
        simp only [hj]
        rw [hgbit _ (by rw [← hj]; omega)]
        have : k % L.w < e.val := by
          rw [ee, ← hn]
          have h3 := Nat.div_add_mod k L.w
          have h4 := Nat.div_add_mod v.nbits.val L.w
          rw [hfull, hL, ← hn] at hj
          simp at hj
          nlinarith [Nat.mul_comm L.w (k / L.w), Nat.mul_comm L.w (v.nbits.val / L.w)]
        simp [this]
      · rename_i hj
        rw [getElem_of_eq hv2, headMap_getElem_lt g _ _ _ _ hlen (by rw [hfull]; omega) (by rw [hfull]; omega)]
        exact hgbit k hkj
    · -- padding bits
      intro k hk
      by_cases hkj : k / L.w < v.storage.val.length
      · rw [bitAt_of_blocks L _ v.storage.val k (by simp [hv2l]; exact hkj), List.getElem_set]
        have hj : full.val = k / L.w := by
          rw [hfull, hL]
          have : v.nbits.val / L.w ≤ k / L.w := Nat.div_le_div_right hk
          rw [hn] at this; omega
        rw [if_pos hj, toNat_andB, Nat.testBit_and, hmv, hf2, toNat_oneB, Nat.testBit_two_pow_sub_one]
        have : ¬ k % L.w < e.val := by
          rw [ee, ← hn]
          have h3 := Nat.div_add_mod k L.w
          have h4 := Nat.div_add_mod v.nbits.val L.w
          have : k / L.w = v.nbits.val / L.w := by rw [← hj, hfull, hL, hn]; simp
          intro hlt
          rw [this] at h3
          omega
        simp [this]
      · unfold bitAt; rw [blockVal_of_ge L _ _ (by simp [hv2l]; omega)]; simp
    · -- changed flag
      rw [toNat_orAsB, Nat.or_eq_zero_iff, hch1, toNat_xorB, Nat.xor_eq_zero_iff]
      constructor
      · rintro ⟨hA, hB'⟩ j hj1 hj2
        rw [List.getElem_set]
        split
        · rename_i hj; subst hj; rw [← hai]; exact hB'
        · rename_i hj
          rw [getElem_of_eq hv2, headMap_getElem_lt g _ _ _ _ hlen (by rw [hfull]; omega) (by simp [hv2l] at hj2; omega)]
          exact hA j hj1 (by omega) (by simp [hv2l] at hj2; omega)
      · intro hall
        refine ⟨?_, ?_⟩
        · intro j hj1 hj2 hjf
          have := hall j hj1 (by simp [hv2l]; omega)
          rw [List.getElem_set, if_neg (by omega), getElem_of_eq hv2,
            headMap_getElem_lt g _ _ _ _ hlen (by rw [hfull]; omega) hjf] at this
          exact this
        · have := hall full.val (by rw [hfull]; omega) (by simp [hv2l]; omega)
          rw [List.getElem_set, if_pos rfl] at this
          rw [hai] at this ⊢; exact this
    · simp [hback]
  · -- no separately masked block
    have hd : (if tail = true then if (e != 0#usize) = true then ok 1#usize else ok 0#usize else ok 0#usize)
        = (ok 0#usize : Result Usize) := by
      by_cases htl : tail = true
      · have : e.val = 0 := by tauto
        have : (e != 0#usize) = false := by simp; apply UScalar.eq_of_val_eq; simp [this]
        simp [htl, this]
      · simp [htl]
    rw [hd]
    simp only [bind_ok, lift]
    have hfull : (core.num.Usize.saturating_sub o.storage.len 0#usize).val = v.storage.val.length := by
      rw [saturating_sub_val]; simp [hlen]
    have hle : core.num.Usize.saturating_sub o.storage.len 0#usize ≤ o.storage.len := by
      have : (core.num.Usize.saturating_sub o.storage.len 0#usize).val ≤ (o.storage.len).val := by
        rw [hfull]; simp [hlen]
      scalar_tac
    simp only [hle, ite_true, bind_ok]
    apply spec_bind (process_loop_spec L fm g hop v.storage o.storage op _ hlen (by rw [hfull]))
    rintro ⟨v2, op1, ch1⟩ ⟨hv2, hop1, hch1⟩
    simp only at hv2 hop1 hch1
    rw [hfull, headMap_full g _ _ hlen] at hv2
    have hv2l : v2.val.length = v.storage.val.length := by rw [hv2]; simp [hlen]
    step as ⟨i4, hi4⟩
    have hi40 : ¬ i4 = 1#usize := by
      intro h1; have := congrArg UScalar.val h1; simp at this; rw [hfull] at hi4; simp at hi4; omega
    simp only [hi40, ite_false, bind_ok, ne_eq L, spec_ok, uncurry'_pair]
    refine (spec_ok _).mpr ?_
    simp only [uncurry'_pair, toNat_zeroB]
    rw [← hn]
    have hgf : ∀ j (hj : j < v.storage.val.length),
        (List.zipWith g v.storage.val o.storage.val)[j]'(by simp [hlen]; omega) =
          g (v.storage.val[j]) (o.storage.val[j]'(by omega)) := by
      intro j hj; simp
    apply process_final L v o hv ho hn h v2.val _ hv2l
    · intro k hk
      have hkj : k / L.w < v.storage.val.length := by rw [hblkv, ← hn]; exact div_lt_blocksFor L _ _ hk
      rw [bitAt_of_blocks L _ v.storage.val k (by simp [hv2l]; exact hkj)]
      simp only [hv2]
      rw [hgf _ hkj]
      exact hgbit k hkj
    · intro k hk
      by_cases hkj : k / L.w < v.storage.val.length
      · rw [bitAt_of_blocks L _ v.storage.val k (by simp [hv2l]; exact hkj)]
        simp only [hv2]
        rw [hgf _ hkj, hgbit k hkj, hv'.2 k hk,
          ho'.2 k (by rw [← hn]; exact hk)]
        by_cases htl : tail = true
        · exfalso
          have he0 : e.val = 0 := by tauto
          have hm : v.nbits.val % L.w = 0 := by rw [hn, ← ee]; exact he0
          have hb := blocksFor_of_mod_zero L _ hm
          rw [hblkv, ← hn] at hkj
          have h3 := Nat.div_add_mod k L.w
          rcases L.w_cases with hw'|hw'|hw'|hw' <;> rw [hw'] at hb hkj h3 <;> omega
        · exact htail (by simpa using htl)
      · unfold bitAt; rw [blockVal_of_ge L _ _ (by simp [hv2l]; omega)]; simp
    · rw [hch1]
      constructor
      · intro hA j hj1 hj2
        simp only [hv2] at hj2 ⊢
        rw [hgf j hj1]
        exact hA j hj1 (by omega) (by rw [hfull]; exact hj1)
      · intro hall j hj1 hj2 _
        have := hall j hj1 (by simp [hv2l]; exact hj1)
        simp only [hv2] at this
        rw [hgf j hj1] at this
        exact this
    · rfl

end
end bit_vec.Proofs
