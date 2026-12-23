import Proofs.Mutation

/-!
# Fork A: in-place set operations (`other_op`) and `is_subset` (`adapted` profile)
-/

open Aeneas Aeneas.Std Result WP
open BitSetModel BitSetSpecs

namespace BitSetProofs.Mut
open bit_set

/-- The Boolean operation of an `OpAdapted` on single bits. -/
def opB : adapted.OpAdapted → Bool → Bool → Bool
  | .Or, x, y => x || y
  | .And, x, y => x && y
  | .AndNot, x, y => x && !y
  | .Xor, x, y => xor x y

theorem opB_ff (op : adapted.OpAdapted) : opB op false false = false := by
  cases op <;> rfl

theorem tb_merge (op : adapted.OpAdapted) (x y : U32) (j : Nat) (hj : j < 32) :
    (mergeOp op x y).val.testBit j = opB op (x.val.testBit j) (y.val.testBit j) := by
  cases op <;> simp only [mergeOp, opB, tb_or, tb_and, tb_xor, tb_not _ _ hj]

theorem apply_op_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (op : adapted.OpAdapted) (x y : U32) :
    adapted.apply_op_adapted I op x y = ok (mergeOp op x y) := by
  cases op <;> simp [adapted.apply_op_adapted, h.or, h.and, h.not, h.xor, mergeOp]

theorem shr_zero_of_high (x : U32) (r : Nat) (hx : ∀ j, r ≤ j → x.val.testBit j = false) :
    x.val >>> r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, hx _ (by omega)]
  simp

/-- The loop of `other_op`, over the (grown) left operand `g` and the right operand `o`. -/
theorem other_loop_spec (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (op : adapted.OpAdapted)
    (g o : bit_vec.BitVec U32) (hg : Inv g) (ho : Inv o) (hge : o.nbits.val ≤ g.nbits.val)
    (blen n : Usize) (hblen : blen.val = o.storage.val.length) (hn : n.val = g.storage.val.length) :
    adapted.other_op_adapted_loop I op g o blen n 0#usize ⦃ r => r.nbits = g.nbits ∧
      r.storage.val.length = g.storage.val.length ∧
      ∀ k, k / 32 < g.storage.val.length →
        bitAt r.storage.val k = opB op (bitAt g.storage.val k) (bitAt o.storage.val k) ⦄ := by
  unfold adapted.other_op_adapted_loop
  have hgL := hg.len
  have hoL := ho.len
  have hLb : o.storage.val.length ≤ g.storage.val.length := by rw [hgL, hoL]; omega
  apply loop.spec_decr_nat (fun p : bit_vec.BitVec U32 × Usize => n.val - p.2.val)
    (fun p => p.2.val ≤ n.val ∧ p.1.nbits = g.nbits ∧ p.1.storage.val.length = g.storage.val.length ∧
      ∀ k, k / 32 < g.storage.val.length →
        bitAt p.1.storage.val k = if k / 32 < p.2.val then opB op (bitAt g.storage.val k) (bitAt o.storage.val k)
          else bitAt g.storage.val k)
  · rintro ⟨c, j⟩ ⟨hj, hcn, hcl, hcb⟩
    simp only at hj hcn hcl hcb
    simp only [adapted.other_op_adapted_loop.body]
    have hmax : g.storage.val.length ≤ Usize.max := by scalar_tac
    split
    · rename_i hlt
      have hlt' : j.val < g.storage.val.length := by have : j.val < n.val := hlt; omega
      have hltc : j.val < c.storage.val.length := by omega
      simp only [storage_eq, bind_ok]
      -- the right block, padded with zero
      obtain ⟨w, hw, hwv⟩ : ∃ w : U32, (if j < blen then Slice.index_usize (alloc.vec.Vec.deref o.storage) j
          else I.zero) = ok w ∧
          ∀ q, q < 32 → w.val.testBit q = bitAt o.storage.val (32 * j.val + q) := by
        by_cases hjb : j < blen
        · have hjb' : j.val < o.storage.val.length := by have : j.val < blen.val := hjb; omega
          refine ⟨o.storage.val[j.val], ?_, ?_⟩
          · simp only [hjb, ite_true]
            rw [sidx _ _ (by rw [deref_val]; exact hjb')]; simp [deref_val]
          · intro q hq
            rw [bitAt_of_lt _ _ (by have : (32 * j.val + q) / 32 = j.val := by omega
                                    rw [this]; exact hjb')]
            have e1 : (32 * j.val + q) / 32 = j.val := by omega
            have e2 : (32 * j.val + q) % 32 = q := by omega
            simp only [e1, e2]
        · refine ⟨0#u32, by simp [hjb, h.zero], ?_⟩
          intro q hq
          have : ¬ j.val < blen.val := hjb
          rw [bitAt_of_ge _ _ (by omega)]; simp
      simp only [hw, bind_ok]
      rw [sidx _ _ (by rw [deref_val]; exact hltc)]
      simp only [bind_ok, deref_val, apply_op_eq I h, storage_mut_eq, vidxm _ _ hltc, uncurry_apply_pair]
      set nb := mergeOp op c.storage.val[j.val] w with hnb
      -- bits of the new block
      have hnbits : ∀ q, q < 32 → nb.val.testBit q =
          opB op (bitAt g.storage.val (32 * j.val + q)) (bitAt o.storage.val (32 * j.val + q)) := by
        intro q hq
        rw [hnb, tb_merge _ _ _ _ hq, hwv q hq]
        have e1 : (32 * j.val + q) / 32 = j.val := by omega
        have e2 : (32 * j.val + q) % 32 = q := by omega
        have := hcb (32 * j.val + q) (by omega)
        rw [bitAt_of_lt _ _ (by rw [e1]; exact hltc)] at this
        simp only [e1, e2, lt_irrefl, ite_false] at this
        rw [this]
      have hsetl : (alloc.vec.Vec.deref (c.storage.set j nb)).val.length = g.storage.val.length := by
        rw [deref_val, alloc.vec.Vec.set_val_eq, List.length_set, hcl]
      obtain ⟨l1, hl1, hl1v⟩ := usub (Slice.len (alloc.vec.Vec.deref (c.storage.set j nb))) 1#usize
        (by rw [slen_val, hsetl, one_val]; omega)
      have hl1' : l1.val = g.storage.val.length - 1 := by rw [hl1v, slen_val, hsetl, one_val]
      simp only [hl1, bind_ok]
      -- the debug assertion on the last block
      have hassert : (if j = l1 then (do
            let i5 ← bit_vec.BitVec.len { c with storage := c.storage.set j nb }
            let i6 ← I.bits
            let i7 ← i5 % i6
            if i7 > 0#usize then do
              let i8 ← i5 % i6
              let t3 ← I.coreopsbitShrSelfUsizeSelfInst.shr nb i8
              let t4 ← I.zero
              let b ← I.corecmpEqInst.partialEqInst.eq t3 t4
              massert (b = true)
            else ok ())
          else ok ()) = ok () := by
        by_cases hjl : j = l1
        · simp only [hjl, ite_true, len_eq, h.bits, bind_ok]
          obtain ⟨r, hr, hrv⟩ := rem32 c.nbits
          simp only [hr, bind_ok]
          by_cases hr0 : r > 0#usize
          · have hr0' : 0 < r.val := hr0
            have hr32 : r.val < 32 := by omega
            obtain ⟨z, hz, hzv, _⟩ := ok_of_spec (U32.ShiftRight_spec nb r hr32)
            simp only [hr0, ite_true, h.shr, hz, h.zero, h.eq, bind_ok]
            have hz0 : z = 0#u32 := by
              rw [u32_eq_iff, hzv]
              have : nb.val >>> r.val = 0 := by
                apply shr_zero_of_high
                intro q hq
                by_cases hq32 : q < 32
                · rw [hnbits q hq32]
                  have hjv : j.val = g.storage.val.length - 1 := by rw [← hl1', hjl]
                  have hk : g.nbits.val ≤ 32 * j.val + q := by
                    rw [hjv, hgL]; rw [hcn] at hrv; omega
                  rw [hg.tail _ hk, ho.tail _ (by omega), opB_ff]
                · exact tb_hi _ _ (by omega)
              rw [this]; simp
            simp [hz0, massert]
          · simp [hr0]
        · simp [hjl]
      rw [hassert, bind_ok]
      obtain ⟨j2, hj2, hj2v⟩ := uadd j 1#usize (by simp; omega)
      have hj2' : j2.val = j.val + 1 := by rw [hj2v]; simp
      simp only [hj2, bind_ok, spec_ok]
      refine ⟨⟨by omega, by simp [hcn], by simp [hcl], ?_⟩, by omega⟩
      intro k hk
      rw [alloc.vec.Vec.set_val_eq, bitAt_set _ _ _ hltc]
      by_cases hkj : k / 32 = j.val
      · rw [if_pos hkj, if_pos (by omega)]
        have := hnbits (k % 32) (by omega)
        have e : 32 * j.val + k % 32 = k := by omega
        rw [e] at this; exact this
      · rw [if_neg hkj, hcb k hk]
        by_cases hkl : k / 32 < j.val
        · rw [if_pos hkl, if_pos (by omega)]
        · rw [if_neg hkl, if_neg (by omega)]
    · rename_i hge'
      have : j.val = n.val := by have : ¬ j.val < n.val := hge'; omega
      simp only [spec_ok]
      refine ⟨hcn, hcl, ?_⟩
      intro k hk
      rw [hcb k hk]
      simp only [show k / 32 < j.val by omega, ite_true]
  · refine ⟨by simp, rfl, rfl, ?_⟩
    intro k hk
    simp

/-- `other_op` on valid sets: the result's bits are `op` of the operands' bits everywhere. -/
theorem other_op_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (a b : set.BitSet U32)
    (ha : Valid a) (hb : Valid b) (op : adapted.OpAdapted) :
    ∃ a', adapted.other_op_adapted I a b op = ok a' ∧ Valid a' ∧
      (∀ k, bitAt a'.bit_vec.storage.val k = opB op (bitAt a.bit_vec.storage.val k) (bitAt b.bit_vec.storage.val k)) ∧
      nbits a' = max (nbits a) (nbits b) ∧ nblocks a' = max (nblocks a) (nblocks b) := by
  unfold adapted.other_op_adapted
  simp only [len_eq, bind_ok]
  obtain ⟨g, hgeq, hgi, hgn, hgb⟩ : ∃ g, (if a.bit_vec.nbits < b.bit_vec.nbits then (do
        let i2 ← b.bit_vec.nbits - a.bit_vec.nbits
        adapted.grow_adapted I a.bit_vec i2 false) else ok a.bit_vec) = ok g ∧ Inv g ∧
      g.nbits.val = max a.bit_vec.nbits.val b.bit_vec.nbits.val ∧
      ∀ k, bitAt g.storage.val k = bitAt a.bit_vec.storage.val k := by
    by_cases hlt : a.bit_vec.nbits < b.bit_vec.nbits
    · have hlt' : a.bit_vec.nbits.val < b.bit_vec.nbits.val := hlt
      obtain ⟨d, hd, hdv⟩ := usub b.bit_vec.nbits a.bit_vec.nbits (by omega)
      obtain ⟨g, hg, hgn, hgi, hgb⟩ := grow_false_eq I h a.bit_vec ha d
        (by rw [hdv]; have := nbits_le_max b; omega)
      refine ⟨g, by simp [hlt, hd, hg], hgi, by rw [hgn, hdv]; omega, hgb⟩
    · have : ¬ a.bit_vec.nbits.val < b.bit_vec.nbits.val := hlt
      exact ⟨a.bit_vec, by simp [hlt], ha, by omega, fun _ => rfl⟩
  rw [hgeq]
  simp only [bind_ok, storage_eq]
  have hgL := hgi.len
  have hbL := hb.len
  have hLb : b.bit_vec.storage.val.length ≤ g.storage.val.length := by rw [hgL, hbL]; omega
  have hn : (if Slice.len (alloc.vec.Vec.deref g.storage) < Slice.len (alloc.vec.Vec.deref b.bit_vec.storage)
      then ok (Slice.len (alloc.vec.Vec.deref b.bit_vec.storage))
      else ok (Slice.len (alloc.vec.Vec.deref g.storage)) : Result Usize) =
      ok (Slice.len (alloc.vec.Vec.deref g.storage)) := by
    have : ¬ Slice.len (alloc.vec.Vec.deref g.storage) < Slice.len (alloc.vec.Vec.deref b.bit_vec.storage) := by
      have e1 := slen_val (alloc.vec.Vec.deref g.storage)
      have e2 := slen_val (alloc.vec.Vec.deref b.bit_vec.storage)
      rw [deref_val] at e1 e2
      scalar_tac
    simp [this]
  rw [hn, bind_ok]
  have hge : b.bit_vec.nbits.val ≤ g.nbits.val := by rw [hgn]; omega
  have hmass : massert (g.nbits ≥ b.bit_vec.nbits) = ok () := by
    have : g.nbits ≥ b.bit_vec.nbits := hge
    simp [massert, this]
  rw [hmass, bind_ok]
  obtain ⟨r, hr, hrn, hrl, hrb⟩ := ok_of_spec (other_loop_spec I h op g b.bit_vec hgi hb hge
    (Slice.len (alloc.vec.Vec.deref b.bit_vec.storage)) (Slice.len (alloc.vec.Vec.deref g.storage))
    (by rw [slen_val, deref_val]) (by rw [slen_val, deref_val]))
  rw [hr, bind_ok]
  have hall : ∀ k, bitAt r.storage.val k = opB op (bitAt a.bit_vec.storage.val k) (bitAt b.bit_vec.storage.val k) := by
    intro k
    by_cases hk : k / 32 < g.storage.val.length
    · rw [hrb k hk, hgb]
    · rw [bitAt_of_ge _ _ (by omega), ← hgb, bitAt_of_ge _ _ (by omega),
        bitAt_of_ge _ _ (by omega), opB_ff]
  refine ⟨_, rfl, ⟨by rw [hrl, hrn]; exact hgL, ?_⟩, hall, ?_, ?_⟩
  · intro i hi
    simp only at hi ⊢
    rw [hrn, hgn] at hi
    rw [hall, ha.tail i (by omega), hb.tail i (by omega), opB_ff]
  · simp only [nbits, hrn]; rw [hgn]
  · simp only [nblocks, hrl, hgL, hgn, ha.len, hb.len]; omega

theorem elems_op (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (a b a' : set.BitSet U32)
    (ha : Valid a) (hb : Valid b) (ha' : Valid a') (op : adapted.OpAdapted)
    (hbits : ∀ k, bitAt a'.bit_vec.storage.val k = opB op (bitAt a.bit_vec.storage.val k) (bitAt b.bit_vec.storage.val k))
    (k : Nat) : k ∈ elems a' ↔ opB op (decide (k ∈ elems a)) (decide (k ∈ elems b)) = true := by
  rw [mem_elems_inv a' ha', hbits]
  have e1 : decide (k ∈ elems a) = bitAt a.bit_vec.storage.val k := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_elems_inv a ha]
  have e2 : decide (k ∈ elems b) = bitAt b.bit_vec.storage.val k := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_elems_inv b hb]
  rw [e1, e2]

end BitSetProofs.Mut

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem union_with : BitSetSpecs.union_with_spec := by
  intro I h a b ha hb
  obtain ⟨a', he, hv', hbits, hn, hl⟩ := other_op_eq I h a b ha hb .Or
  refine ⟨a', he, hv', ?_, hn, hl⟩
  ext k; rw [elems_op I h a b a' ha hb hv' .Or hbits, Finset.mem_union]; simp [opB]

theorem intersect_with : BitSetSpecs.intersect_with_spec := by
  intro I h a b ha hb
  obtain ⟨a', he, hv', hbits, hn, hl⟩ := other_op_eq I h a b ha hb .And
  refine ⟨a', he, hv', ?_, hn, hl⟩
  ext k; rw [elems_op I h a b a' ha hb hv' .And hbits, Finset.mem_inter]; simp [opB]

theorem difference_with : BitSetSpecs.difference_with_spec := by
  intro I h a b ha hb
  obtain ⟨a', he, hv', hbits, hn, hl⟩ := other_op_eq I h a b ha hb .AndNot
  refine ⟨a', he, hv', ?_, hn, hl⟩
  ext k; rw [elems_op I h a b a' ha hb hv' .AndNot hbits, Finset.mem_sdiff]; simp [opB]

theorem symmetric_difference_with : BitSetSpecs.symmetric_difference_with_spec := by
  intro I h a b ha hb
  obtain ⟨a', he, hv', hbits, hn, hl⟩ := other_op_eq I h a b ha hb .Xor
  refine ⟨a', he, hv', ?_, hn, hl⟩
  ext k; rw [elems_op I h a b a' ha hb hv' .Xor hbits, Finset.mem_symmDiff]
  by_cases h1 : k ∈ elems a <;> by_cases h2 : k ∈ elems b <;> simp [opB, h1, h2]

end BitSetProofs

namespace BitSetProofs.Mut
open bit_set

theorem subset_zip_spec (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (sa sb : Slice U32) :
    adapted.is_subset_zip_adapted_loop I sa sb 0#usize ⦃ b => (b = true ↔ ∀ j, (h1 : j < sa.val.length) →
      (h2 : j < sb.val.length) → sa.val[j] &&& sb.val[j] = sa.val[j]) ⦄ := by
  unfold adapted.is_subset_zip_adapted_loop
  apply loop.spec_decr_nat (fun j : Usize => sa.val.length - j.val)
    (fun j => j.val ≤ sa.val.length ∧ ∀ k, k < j.val → (h1 : k < sa.val.length) →
      (h2 : k < sb.val.length) → sa.val[k] &&& sb.val[k] = sa.val[k])
  · rintro j ⟨hj, hall⟩
    simp only [adapted.is_subset_zip_adapted_loop.body]
    have hsl : sa.val.length ≤ Usize.max := by scalar_tac
    by_cases ha : j.val < sa.val.length
    · have ha' : j < Slice.len sa := by have := slen_val sa; scalar_tac
      simp only [ha', ite_true]
      by_cases hb : j.val < sb.val.length
      · have hb' : j < Slice.len sb := by have := slen_val sb; scalar_tac
        simp only [hb', ite_true]
        rw [sidx _ _ ha, sidx _ _ hb]
        simp only [h.and, h.eq, bind_ok]
        by_cases he : sa.val[j.val] &&& sb.val[j.val] = sa.val[j.val]
        · rw [if_pos (by simp only [decide_eq_true_eq]; exact he)]
          obtain ⟨j2, hj2, hj2v⟩ := uadd j 1#usize (by simp; omega)
          have hj2' : j2.val = j.val + 1 := by rw [hj2v]; simp
          simp only [hj2, bind_ok, spec_ok]
          refine ⟨⟨by omega, ?_⟩, by omega⟩
          intro k hk h1 h2
          by_cases hkj : k = j.val
          · subst hkj; exact he
          · exact hall k (by omega) h1 h2
        · rw [if_neg (by simp only [decide_eq_true_eq]; exact he)]
          simp only [spec_ok]
          exact ⟨fun h' => absurd h' (by decide), fun hall' => absurd (hall' _ ha hb) he⟩
      · have hb' : ¬ j < Slice.len sb := by have := slen_val sb; scalar_tac
        simp only [hb', ite_false, spec_ok, true_iff]
        intro k h1 h2
        exact hall k (by omega) h1 h2
    · have ha' : ¬ j < Slice.len sa := by have := slen_val sa; scalar_tac
      simp only [ha', ite_false, spec_ok, true_iff]
      intro k h1 h2
      exact hall k (by omega) h1 h2
  · exact ⟨by simp, fun k hk => absurd hk (by simp)⟩

theorem subset_skip_spec (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (sa : Slice U32) (j0 : Usize) :
    adapted.is_subset_skip_adapted_loop I sa j0 ⦃ b => (b = true ↔ ∀ j, j0.val ≤ j → (h1 : j < sa.val.length) →
      sa.val[j] = 0#u32) ⦄ := by
  unfold adapted.is_subset_skip_adapted_loop
  apply loop.spec_decr_nat (fun j : Usize => sa.val.length - j.val)
    (fun j => j0.val ≤ j.val ∧ ∀ k, j0.val ≤ k → k < j.val → sa.val[k]? = some 0#u32)
  · rintro j ⟨hj, hall⟩
    simp only [adapted.is_subset_skip_adapted_loop.body]
    have hsl : sa.val.length ≤ Usize.max := by scalar_tac
    by_cases ha : j.val < sa.val.length
    · have ha' : j < Slice.len sa := by have := slen_val sa; scalar_tac
      simp only [ha', ite_true]
      rw [sidx _ _ ha]
      simp only [h.zero, h.eq, bind_ok]
      by_cases hz : sa.val[j.val] = 0#u32
      · rw [if_pos (by simp only [decide_eq_true_eq]; exact hz)]
        obtain ⟨j2, hj2, hj2v⟩ := uadd j 1#usize (by simp; omega)
        have hj2' : j2.val = j.val + 1 := by rw [hj2v]; simp
        simp only [hj2, bind_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro k hk1 hk2
        by_cases hkj : k = j.val
        · subst hkj; rw [List.getElem?_eq_getElem ha]; exact congrArg some hz
        · exact hall k hk1 (by omega)
      · rw [if_neg (by simp only [decide_eq_true_eq]; exact hz)]
        simp only [spec_ok]
        exact ⟨fun h' => absurd h' (by decide), fun hall' => absurd (hall' _ hj ha) hz⟩
    · have ha' : ¬ j < Slice.len sa := by have := slen_val sa; scalar_tac
      simp only [ha', ite_false, spec_ok, true_iff]
      intro k hk1 hk2
      have := hall k hk1 (by omega)
      rw [List.getElem?_eq_getElem hk2] at this
      exact Option.some.inj this
  · exact ⟨le_refl _, fun k hk1 hk2 => absurd hk2 (by omega)⟩

theorem subset_iff_bits (a b : set.BitSet U32) (ha : Valid a) (hb : Valid b) :
    elems a ⊆ elems b ↔
      ((∀ j, (h1 : j < a.bit_vec.storage.val.length) → (h2 : j < b.bit_vec.storage.val.length) →
        a.bit_vec.storage.val[j] &&& b.bit_vec.storage.val[j] = a.bit_vec.storage.val[j]) ∧
       (∀ j, b.bit_vec.storage.val.length ≤ j → (h1 : j < a.bit_vec.storage.val.length) →
        a.bit_vec.storage.val[j] = 0#u32)) := by
  set sa := a.bit_vec.storage.val
  set sb := b.bit_vec.storage.val
  have hbits : elems a ⊆ elems b ↔ ∀ k, bitAt sa k = true → bitAt sb k = true := by
    constructor
    · intro hs k hk
      have := hs ((mem_elems_inv a ha k).mpr hk)
      exact (mem_elems_inv b hb k).mp this
    · intro hk k hka
      exact (mem_elems_inv b hb k).mpr (hk k ((mem_elems_inv a ha k).mp hka))
  rw [hbits]
  have e1 : ∀ j q, q < 32 → (32 * j + q) / 32 = j := by intros; omega
  have e2 : ∀ j q, q < 32 → (32 * j + q) % 32 = q := by intros; omega
  constructor
  · intro hk
    constructor
    · intro j h1 h2
      apply u32_ext
      intro q hq
      rw [tb_and]
      have := hk (32 * j + q)
      rw [bitAt_of_lt _ _ (by rw [e1 j q hq]; exact h1), bitAt_of_lt _ _ (by rw [e1 j q hq]; exact h2)] at this
      simp only [e1 j q hq, e2 j q hq] at this
      cases hx : sa[j].val.testBit q <;> simp_all
    · intro j hj h1
      rw [u32_eq_zero_iff]
      intro q hq
      have := hk (32 * j + q)
      rw [bitAt_of_lt _ _ (by rw [e1 j q hq]; exact h1), bitAt_of_ge _ _ (by rw [e1 j q hq]; exact hj)] at this
      simp only [e1 j q hq, e2 j q hq] at this
      cases hx : sa[j].val.testBit q <;> simp_all
  · rintro ⟨hz, hs⟩ k hka
    have hj : k / 32 < sa.length := by
      by_contra hc; rw [bitAt_of_ge _ _ (by omega)] at hka; exact Bool.false_ne_true hka
    rw [bitAt_of_lt _ _ hj] at hka
    by_cases hjb : k / 32 < sb.length
    · rw [bitAt_of_lt _ _ hjb]
      have := congrArg (fun x : U32 => x.val.testBit (k % 32)) (hz (k / 32) hj hjb)
      simp only [tb_and, hka] at this
      simpa using this
    · rw [hs (k / 32) (by omega) hj] at hka; simp at hka

end BitSetProofs.Mut

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem is_subset : BitSetSpecs.is_subset_spec := by
  intro I h a b ha hb
  unfold adapted.is_subset_adapted adapted.is_subset_zip_adapted adapted.is_subset_skip_adapted
  simp only [storage_eq, len_eq, bind_ok]
  obtain ⟨ob, hob, hobv⟩ := blocks_for_bits_eq I h b.bit_vec.nbits
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (subset_zip_spec I h (alloc.vec.Vec.deref a.bit_vec.storage)
    (alloc.vec.Vec.deref b.bit_vec.storage))
  simp only [hob, hz, bind_ok]
  simp only [deref_val] at hzv
  have hobL : ob.val = b.bit_vec.storage.val.length := by rw [hobv, hb.len]
  cases z
  · simp only [Bool.false_eq_true, ite_false]
    congr 1
    symm
    rw [decide_eq_false_iff_not, subset_iff_bits a b ha hb]
    intro ⟨h1, _⟩
    exact Bool.false_ne_true (hzv.mpr h1)
  · simp only [ite_true]
    obtain ⟨y, hy, hyv⟩ := ok_of_spec (subset_skip_spec I h (alloc.vec.Vec.deref a.bit_vec.storage) ob)
    rw [hy]
    congr 1
    simp only [deref_val, hobL] at hyv
    have hzz := hzv.mp rfl
    cases y
    · symm; rw [decide_eq_false_iff_not, subset_iff_bits a b ha hb]
      intro ⟨_, h2⟩; exact Bool.false_ne_true (hyv.mpr h2)
    · symm; rw [decide_eq_true_iff, subset_iff_bits a b ha hb]
      exact ⟨hzz, hyv.mp rfl⟩

theorem is_superset : BitSetSpecs.is_superset_spec := by
  intro I h a b ha hb
  unfold adapted.is_superset_adapted
  exact is_subset I h b a hb ha

end BitSetProofs

namespace BitSetProofs.Mut
open bit_set

/-! ## `clone_from` -/

theorem last_block_fixed_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (bv : bit_vec.BitVec U32) (hv : Inv bv) :
    adapted.is_last_block_fixed_adapted I bv = ok true := by
  unfold adapted.is_last_block_fixed_adapted
  simp only [len_eq, h.bits, h.one, h.shl, h.sub, h.not, h.and, h.zero, h.eq, storage_eq, bind_ok]
  obtain ⟨r, hr, hrv⟩ := rem32 bv.nbits
  simp only [hr, bind_ok]
  by_cases hpos : r > 0#usize
  · have hpos' : 0 < r.val := hpos
    simp only [hpos, ite_true]
    have hr32 : r.val < 32 := by omega
    obtain ⟨t, ht, htv⟩ := shl_one r hr32
    obtain ⟨m, hm, hmv⟩ := u32sub t 1#u32 (by rw [htv, u32_one_val]; exact Nat.one_le_two_pow)
    have hL := hv.len
    have hL1 : 1 ≤ bv.storage.val.length := by rw [hL]; omega
    have hsl : (alloc.vec.Vec.deref bv.storage).val.length = bv.storage.val.length := by rw [deref_val]
    obtain ⟨j, hj, hjv⟩ := usub (Slice.len (alloc.vec.Vec.deref bv.storage)) 1#usize
      (by rw [slen_val, hsl, one_val]; exact hL1)
    have hjv' : j.val = bv.storage.val.length - 1 := by rw [hjv, slen_val, hsl, one_val]
    have hjl : j.val < (alloc.vec.Vec.deref bv.storage).val.length := by rw [hsl, hjv']; omega
    simp only [ht, hm, hj, bind_ok, sidx _ _ hjl]
    congr 1
    rw [decide_eq_true_iff]
    rw [u32_eq_zero_iff]
    intro q hq
    rw [tb_and, tb_not _ _ hq, tb_low_mask m.val r.val (by rw [hmv, htv, u32_one_val]) q]
    by_cases hqr : q < r.val
    · simp [hqr]
    · simp only [hqr, decide_false, Bool.not_false, Bool.and_true]
      have := hv.tail (32 * j.val + q) (by rw [hjv', hL]; omega)
      rw [bitAt_of_lt _ _ (by have : (32 * j.val + q) / 32 = j.val := by omega
                              rw [this, hjv']; omega)] at this
      have e1 : (32 * j.val + q) / 32 = j.val := by omega
      have e2 : (32 * j.val + q) % 32 = q := by omega
      simp only [e1, e2] at this
      simpa [deref_val] using this
  · simp [hpos]

theorem bv_clone_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (bv : bit_vec.BitVec U32) :
    bit_vec.BitVec.Insts.CoreCloneClone.clone I bv = ok bv := by
  unfold bit_vec.BitVec.Insts.CoreCloneClone.clone bit_vec.BitVec.ensure_invariant alloc.vec.CloneVec.clone
  obtain ⟨s', hs', hss⟩ := ok_of_spec (Slice.clone_spec (clone := I.coremarkerCopyInst.cloneInst.clone)
    (s := bv.storage.slice) (fun x _ => h.clone x))
  simp only [bind_ok, hs']
  subst hss
  simp only [bind_ok, bind_tc_ok]

end BitSetProofs.Mut

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem clone_from : BitSetSpecs.clone_from_spec := by
  intro I h d s hv
  unfold adapted.clone_from_adapted
  simp only [last_block_fixed_eq I h s.bit_vec hv, massert, decide_true, ite_true, bind_ok,
    bv_clone_eq I h]

end BitSetProofs

namespace BitSetProofs.Mut
open bit_set

/-! ## `Extend` / `FromIterator` over a slice -/

theorem insert_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (s : set.BitSet U32) (hv : Valid s)
    (x : Usize) (hx : x.val < Usize.max) :
    ∃ r s', adapted.insert_adapted I s x = ok (r, s') ∧ Valid s' ∧
      elems s' = insert x.val (elems s) ∧ nbits s' = max (nbits s) (x.val + 1) := by
  by_cases hin : x.val ∈ elems s
  · refine ⟨false, s, BitSetProofs.insert_present I h s hv x hin, hv, by simp [hin], ?_⟩
    have := ((mem_elems s x.val).mp hin).1
    simp only [nbits]; omega
  · obtain ⟨s', he, hv', hel, hn⟩ := BitSetProofs.insert_absent I h s hv x hin hx
    exact ⟨true, s', he, hv', hel, hn⟩

theorem extend_loop_spec (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (s : set.BitSet U32) (hv : Valid s)
    (xs : Slice Usize) (hxs : ∀ x ∈ xs.val, x.val < Usize.max) :
    adapted.extend_adapted_loop I s xs 0#usize ⦃ s' => Valid s' ∧
      elems s' = elems s ∪ (xs.val.map (·.val)).toFinset ∧ nbits s' = nbitsAfter (nbits s) xs.val ⦄ := by
  unfold adapted.extend_adapted_loop
  apply loop.spec_decr_nat (fun p : set.BitSet U32 × Usize => xs.val.length - p.2.val)
    (fun p => p.2.val ≤ xs.val.length ∧ Valid p.1 ∧
      elems p.1 = elems s ∪ ((xs.val.take p.2.val).map (·.val)).toFinset ∧
      nbits p.1 = nbitsAfter (nbits s) (xs.val.take p.2.val))
  · rintro ⟨c, j⟩ ⟨hj, hcv, hce, hcn⟩
    simp only at hj hcv hce hcn
    simp only [adapted.extend_adapted_loop.body]
    have hsl : xs.val.length ≤ Usize.max := by scalar_tac
    by_cases hlt : j.val < xs.val.length
    · have hlt' : j < Slice.len xs := by have := slen_val xs; scalar_tac
      simp only [hlt', ite_true]
      obtain ⟨x, hxe, hxv⟩ := ok_of_spec (Slice.index_usize_spec xs j hlt)
      rw [hxe]
      have hx : x.val < Usize.max := by rw [hxv]; exact hxs _ (List.getElem_mem hlt)
      obtain ⟨r, c', hi, hcv', hce', hcn'⟩ := insert_eq I h c hcv _ hx
      obtain ⟨j2, hj2, hj2v⟩ := uadd j 1#usize (by simp; omega)
      have hj2' : j2.val = j.val + 1 := by rw [hj2v]; simp
      simp only [bind_ok, hi, uncurry_apply_pair, hj2, spec_ok]
      have htake : xs.val.take (j.val + 1) = xs.val.take j.val ++ [x] := by
        rw [List.take_succ, List.getElem?_eq_getElem hlt, hxv]; rfl
      refine ⟨⟨by omega, hcv', ?_, ?_⟩, by omega⟩
      · rw [hce', hce, hj2', htake]
        ext k; simp
      · rw [hcn', hcn, hj2', htake, nbitsAfter, nbitsAfter, List.foldl_append]
        simp
    · have hlt' : ¬ j < Slice.len xs := by have := slen_val xs; scalar_tac
      have : j.val = xs.val.length := by omega
      simp only [hlt', ite_false, spec_ok]
      rw [this, List.take_length] at hce hcn
      exact ⟨hcv, hce, hcn⟩
  · refine ⟨by simp, hv, by simp, by simp [nbitsAfter]⟩

theorem extend_loop_fail (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (xs : Slice Usize) (m : Nat)
    (hm : m < xs.val.length) (hmax : (xs.val[m]).val = Usize.max)
    (hbefore : ∀ k, (hk : k < m) → (xs.val[k]'(by omega)).val < Usize.max) :
    ∀ d (c : set.BitSet U32) (j : Usize), Valid c → j.val ≤ m → m - j.val = d →
      ∃ e, adapted.extend_adapted_loop I c xs j = fail e := by
  have hsl : xs.val.length ≤ Usize.max := by scalar_tac
  intro d
  induction d with
  | zero =>
    intro c j hc hjm hd
    have hjm' : j.val = m := by omega
    unfold adapted.extend_adapted_loop
    rw [loop.eq_1]
    simp only [adapted.extend_adapted_loop.body]
    have hlt' : j < Slice.len xs := by have := slen_val xs; scalar_tac
    simp only [hlt', ite_true]
    obtain ⟨x, hxe, hxv⟩ := ok_of_spec (Slice.index_usize_spec xs j (show j.val < xs.val.length by omega))
    rw [hxe]
    obtain ⟨e, he⟩ := BitSetProofs.insert_max I h c hc x (by rw [hxv]; simp only [hjm']; exact hmax)
    simp only [bind_ok, he, bind_fail]
    exact ⟨e, rfl⟩
  | succ d ih =>
    intro c j hc hjm hd
    have hjm' : j.val < m := by omega
    unfold adapted.extend_adapted_loop
    rw [loop.eq_1]
    simp only [adapted.extend_adapted_loop.body]
    have hlt' : j < Slice.len xs := by have := slen_val xs; scalar_tac
    simp only [hlt', ite_true]
    obtain ⟨x, hxe, hxv⟩ := ok_of_spec (Slice.index_usize_spec xs j (show j.val < xs.val.length by omega))
    rw [hxe]
    obtain ⟨r, c', hi, hcv', _, _⟩ := insert_eq I h c hc x (by rw [hxv]; exact hbefore j.val hjm')
    obtain ⟨j2, hj2, hj2v⟩ := uadd j 1#usize (by simp; omega)
    have hj2' : j2.val = j.val + 1 := by rw [hj2v]; simp
    simp only [bind_ok, hi, uncurry_apply_pair, hj2]
    obtain ⟨e, he⟩ := ih c' j2 hcv' (by omega) (by omega)
    unfold adapted.extend_adapted_loop at he
    exact ⟨e, he⟩

end BitSetProofs.Mut

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem extend : BitSetSpecs.extend_spec := by
  intro I h s hv xs hxs
  unfold adapted.extend_adapted
  exact ok_of_spec (extend_loop_spec I h s hv xs hxs)

theorem extend_max : BitSetSpecs.extend_max_spec := by
  intro I h s hv xs hex
  unfold adapted.extend_adapted
  classical
  have hP : ∃ m, ∃ hm : m < xs.val.length, (xs.val[m]).val = Usize.max := by
    obtain ⟨x, hx, hxm⟩ := hex
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
    exact ⟨m, hm, hxm⟩
  let m := Nat.find hP
  obtain ⟨hm, hmax⟩ := Nat.find_spec hP
  have hbefore : ∀ k, (hk : k < m) → (xs.val[k]'(by omega)).val < Usize.max := by
    intro k hk
    have hk' := Nat.find_min hP hk
    have : (xs.val[k]'(by omega)).val ≤ Usize.max := by scalar_tac
    by_contra hc
    exact hk' ⟨by omega, by omega⟩
  exact extend_loop_fail I h xs m hm hmax hbefore (m - 0) s 0#usize hv (by simp) (by simp)

theorem from_iter : BitSetSpecs.from_iter_spec := by
  intro I h xs hxs
  unfold adapted.from_iter_adapted adapted.extend_adapted set.BitSet.Insts.CoreDefaultDefault.default
    bit_vec.BitVec.Insts.CoreDefaultDefault.default
  simp only [bind_ok]
  have hv0 : Valid ({ bit_vec := { storage := alloc.vec.Vec.new U32, nbits := 0#usize } } : set.BitSet U32) :=
    ⟨by simp, fun i _ => by simp [bitAt]⟩
  obtain ⟨s', he, hv', hel, hn⟩ := ok_of_spec (extend_loop_spec I h _ hv0 xs hxs)
  refine ⟨s', he, hv', ?_, ?_⟩
  · rw [hel]; ext k; simp [elems, elemsBV]
  · rw [hn]; simp [nbits]

end BitSetProofs
