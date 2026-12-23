import Proofs.MutBase

/-!
# Fork A: mutation and query API theorems (`adapted` profile)
-/

open Aeneas Aeneas.Std Result WP
open BitSetModel BitSetSpecs

namespace BitSetProofs.Mut
open bit_set

theorem uadd_fail (x y : Usize) (h : Usize.max < x.val + y.val) : x + y = fail .integerOverflow := by
  have e : x + y = UScalar.add x y := rfl
  rw [e, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt]
  split
  · rename_i hc
    have := UScalar.check_bounds_imp_inBounds hc
    simp [UScalar.inBounds] at this
    scalar_tac
  · rfl

theorem nbits_le_max (s : set.BitSet U32) : s.bit_vec.nbits.val ≤ Usize.max := by scalar_tac

/-! ## `insert` -/

theorem insert_absent_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (s : set.BitSet U32) (hv : Valid s)
    (v : Usize) (hni : v.val ∉ elems s) (hmax : v.val < Usize.max) :
    ∃ s', adapted.insert_adapted I s v = ok (true, s') ∧ Valid s' ∧
      (∀ k, bitAt s'.bit_vec.storage.val k = if k = v.val then true else bitAt s.bit_vec.storage.val k) ∧
      s'.bit_vec.nbits.val = max s.bit_vec.nbits.val (v.val + 1) := by
  unfold adapted.insert_adapted
  rw [contains_eq I h s hv v]
  simp only [hni, decide_false, Bool.false_eq_true, ite_false, bind_ok, len_eq]
  -- after an optional `grow`, `set(v, true)`
  have after : ∀ bv1 : bit_vec.BitVec U32, Inv bv1 → v.val < bv1.nbits.val →
      (∀ k, bitAt bv1.storage.val k = bitAt s.bit_vec.storage.val k) →
      bv1.nbits.val = max s.bit_vec.nbits.val (v.val + 1) →
      ∃ s', (do let bv2 ← adapted.set_adapted I bv1 v true; ok (true, ({ bit_vec := bv2 } : set.BitSet U32)))
        = ok (true, s') ∧ Valid s' ∧
        (∀ k, bitAt s'.bit_vec.storage.val k = if k = v.val then true else bitAt s.bit_vec.storage.val k) ∧
        s'.bit_vec.nbits.val = max s.bit_vec.nbits.val (v.val + 1) := by
    intro bv1 hi1 hlt hb1 hn1
    obtain ⟨bv2, hset, hn2, hl2, hb2⟩ := set_eq I h bv1 hi1.len v hlt true
    refine ⟨{ bit_vec := bv2 }, by rw [hset, bind_ok], ⟨by rw [hl2, hn2]; exact hi1.len, ?_⟩, ?_, by rw [hn2]; exact hn1⟩
    · intro i hi
      simp only at hi ⊢
      rw [hn2] at hi
      rw [hb2, if_neg (by omega)]
      exact hi1.tail i hi
    · intro k; simp only; rw [hb2, hb1]
  by_cases hge : v ≥ s.bit_vec.nbits
  · have hge' : s.bit_vec.nbits.val ≤ v.val := hge
    simp only [hge, ite_true]
    obtain ⟨d, hd, hdv⟩ := usub v s.bit_vec.nbits hge'
    obtain ⟨e, he, hev⟩ := uadd d 1#usize (by rw [hdv, one_val]; omega)
    obtain ⟨bv1, hg, hn1, hi1, hb1⟩ := grow_false_eq I h s.bit_vec hv e
      (by rw [hev, hdv, one_val]; omega)
    simp only [hd, he, hg, bind_ok]
    exact after bv1 hi1 (by rw [hn1, hev, hdv, one_val]; omega) hb1
      (by rw [hn1, hev, hdv, one_val]; omega)
  · have hlt : v.val < s.bit_vec.nbits.val := by have : ¬ s.bit_vec.nbits.val ≤ v.val := hge; omega
    simp only [hge, ite_false, bind_ok]
    exact after s.bit_vec hv hlt (fun _ => rfl) (by omega)

end BitSetProofs.Mut

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem contains : BitSetSpecs.contains_spec := by
  intro I h s hv v
  exact contains_eq I h s hv v

theorem remove : BitSetSpecs.remove_spec := by
  intro I h s hv v
  unfold adapted.remove_adapted
  rw [contains_eq I h s hv v]
  simp only [bind_ok]
  by_cases hin : v.val ∈ elems s
  · simp only [hin, decide_true, ite_true]
    have hlt := ((mem_elems s v.val).mp hin).1
    obtain ⟨bv, hset, hn, hl, hb⟩ := set_eq I h s.bit_vec hv.len v hlt false
    rw [hset, bind_ok]
    refine ⟨true, _, rfl, by simp [hin], ⟨by simp only; rw [hl, hn]; exact hv.len, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only at hi ⊢
      rw [hn] at hi
      rw [hb]; split
      · rfl
      · exact hv.tail i hi
    · ext k
      have hv' : Valid ({ bit_vec := bv } : set.BitSet U32) := ⟨by simp only; rw [hl, hn]; exact hv.len,
        fun i hi => by simp only at hi ⊢; rw [hn] at hi; rw [hb]; split; rfl; exact hv.tail i hi⟩
      rw [mem_elems_inv _ hv', Finset.mem_erase, mem_elems_inv s hv]
      simp only [hb]
      by_cases hk : k = v.val <;> simp [hk]
    · simp [nbits, hn]
    · simp [nblocks, hl]
    · intro hn'; simp at hn'
  · simp only [hin, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨false, s, rfl, by simp [hin], hv, by simp [Finset.erase_eq_of_notMem hin], rfl, rfl, fun _ => rfl⟩

theorem insert_present : BitSetSpecs.insert_present_spec := by
  intro I h s hv v hin
  unfold adapted.insert_adapted
  rw [contains_eq I h s hv v]
  simp [hin]

theorem insert_absent : BitSetSpecs.insert_absent_spec := by
  intro I h s hv v hni hmax
  obtain ⟨s', he, hv', hb, hn⟩ := insert_absent_eq I h s hv v hni hmax
  refine ⟨s', he, hv', ?_, hn⟩
  ext k
  rw [mem_elems_inv s' hv', hb, Finset.mem_insert, mem_elems_inv s hv]
  by_cases hk : k = v.val <;> simp [hk]

theorem insert_max : BitSetSpecs.insert_max_spec := by
  intro I h s hv v hmax
  have hni : v.val ∉ elems s := by
    rw [mem_elems]; have := nbits_le_max s; omega
  unfold adapted.insert_adapted
  rw [contains_eq I h s hv v]
  have hge : v ≥ s.bit_vec.nbits := by have := nbits_le_max s; scalar_tac
  simp only [hni, decide_false, Bool.false_eq_true, ite_false, bind_ok, len_eq, hge, ite_true]
  obtain ⟨d, hd, hdv⟩ := usub v s.bit_vec.nbits hge
  simp only [hd, bind_ok]
  by_cases hz : s.bit_vec.nbits.val = 0
  · rw [uadd_fail d 1#usize (by rw [hdv, one_val, hz, hmax]; scalar_tac)]
    simp only [bind_fail]
    exact ⟨_, rfl⟩
  · have hnm := nbits_le_max s
    obtain ⟨e, he, hev⟩ := uadd d 1#usize (by rw [hdv, one_val, hmax]; omega)
    simp only [he, bind_ok]
    unfold adapted.grow_adapted
    simp only [len_eq, bind_ok]
    rw [checked_add_none s.bit_vec.nbits e (by rw [hev, hdv, one_val, hmax]; omega)]
    simp only [bind_ok, lift, core.option.Option.expect, ofOption, bind_fail]
    exact ⟨_, rfl⟩

end BitSetProofs

namespace BitSetProofs.Mut
open bit_set

/-! ## Counting -/

theorem card_filter_range (p : Nat → Bool) (m : Nat) :
    ((Finset.range m).filter (fun i => p i = true)).card = (List.range m).countP p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append]
    by_cases hp : p m = true
    · rw [if_pos hp, Finset.card_insert_of_notMem (by simp), ih]; simp [hp]
    · rw [if_neg hp, ih]; simp [hp]

theorem bitAt_cons (b : U32) (st : List U32) (i : Nat) :
    bitAt (b :: st) i = if i < 32 then b.val.testBit i else bitAt st (i - 32) := by
  unfold bitAt
  by_cases hi : i < 32
  · have : i / 32 = 0 := by omega
    simp [hi, this, Nat.mod_eq_of_lt hi]
  · have h1 : i / 32 = (i - 32) / 32 + 1 := by omega
    have h2 : i % 32 = (i - 32) % 32 := by omega
    simp [hi, h1, h2]

theorem countP_bits (st : List U32) :
    (List.range (32 * st.length)).countP (bitAt st) = (st.map popcount).sum := by
  induction st with
  | nil => simp
  | cons b st ih =>
    have : 32 * (b :: st).length = 32 + 32 * st.length := by simp; ring
    rw [this, List.range_add, List.countP_append, List.countP_map]
    have e1 : (List.range 32).countP (bitAt (b :: st)) = popcount b := by
      unfold popcount
      rw [← List.countP_eq_length_filter]
      apply List.countP_congr
      intro i hi
      have : i < 32 := List.mem_range.mp hi
      rw [bitAt_cons, if_pos this]
    have e2 : (List.range (32 * st.length)).countP (bitAt (b :: st) ∘ (fun x => 32 + x)) =
        (List.range (32 * st.length)).countP (bitAt st) := by
      apply List.countP_congr
      intro i _
      simp only [Function.comp, bitAt_cons]
      rw [if_neg (by omega)]; simp
    rw [e1, e2, ih]; simp

theorem card_elems (s : set.BitSet U32) (hv : Valid s) :
    (elems s).card = (s.bit_vec.storage.val.map popcount).sum := by
  have : elems s = (Finset.range (32 * s.bit_vec.storage.val.length)).filter
      (fun i => bitAt s.bit_vec.storage.val i = true) := by
    ext i
    rw [mem_elems_inv s hv, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hb
      refine ⟨?_, hb⟩
      by_contra hc
      rw [bitAt_of_ge _ _ (by omega)] at hb; exact Bool.false_ne_true hb
    · exact fun h => h.2
  rw [this, card_filter_range, countP_bits]

theorem card_elems_le (s : set.BitSet U32) : (elems s).card ≤ s.bit_vec.nbits.val := by
  unfold elems elemsBV
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem count_loop_spec (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (sl : Slice U32) (acc i : Usize)
    (hi : i.val ≤ sl.val.length) (hacc : acc.val = ((sl.val.take i.val).map popcount).sum)
    (hmax : (sl.val.map popcount).sum ≤ Usize.max) :
    adapted.count_adapted_loop I sl acc i ⦃ c => c.val = (sl.val.map popcount).sum ⦄ := by
  unfold adapted.count_adapted_loop
  apply loop.spec_decr_nat (fun p : Usize × Usize => sl.val.length - p.2.val)
    (fun p => p.2.val ≤ sl.val.length ∧ p.1.val = ((sl.val.take p.2.val).map popcount).sum)
  · rintro ⟨a, j⟩ ⟨hj, ha⟩
    simp only at hj ha
    simp only [adapted.count_adapted_loop.body]
    have hsl : sl.val.length ≤ Usize.max := by scalar_tac
    split
    · rename_i hlt
      have hlt' : j.val < sl.val.length := by
        have h1 : j.val < (Slice.len sl).val := hlt
        rwa [slen_val] at h1
      rw [sidx _ _ hlt']
      obtain ⟨c, hc, hcv⟩ := h.count_ones (sl.val[j.val])
      simp only [bind_ok, hc]
      have htake : ((sl.val.take (j.val + 1)).map popcount).sum = a.val + c.val := by
        simp only [List.take_succ, List.getElem?_eq_getElem hlt', Option.toList_some, List.map_append,
          List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, hcv, ha]
        omega
      have hle : ((sl.val.take (j.val + 1)).map popcount).sum ≤ (sl.val.map popcount).sum := by
        have e := congrArg List.sum (List.take_append_drop (j.val + 1) sl.val |>.symm ▸ rfl :
          List.map popcount sl.val = List.map popcount (sl.val.take (j.val + 1) ++ sl.val.drop (j.val + 1)))
        rw [List.map_append, List.sum_append] at e
        omega
      obtain ⟨a2, ha2, ha2v⟩ := uadd a c (by omega)
      obtain ⟨j2, hj2, hj2v⟩ := uadd j 1#usize (by simp; omega)
      simp only [ha2, hj2, bind_ok, spec_ok]
      have hj2' : j2.val = j.val + 1 := by rw [hj2v]; simp
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [ha2v, hj2', htake]
    · rename_i hge
      have : j.val = sl.val.length := by
        have : ¬ j.val < sl.val.length := by
          intro h'; apply hge; have : (Slice.len sl).val = sl.val.length := slen_val sl
          scalar_tac
        omega
      simp only [spec_ok]
      rw [ha, this, List.take_length]
  · exact ⟨hi, hacc⟩

/-! ## `none` -/

theorem none_loop_spec (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (sl : Slice U32) (i : Usize)
    (hi : i.val ≤ sl.val.length) :
    adapted.none_adapted_loop I sl i ⦃ b => (b = true ↔ ∀ j, i.val ≤ j → (hj : j < sl.val.length) →
      sl.val[j] = 0#u32) ⦄ := by
  unfold adapted.none_adapted_loop
  apply loop.spec_decr_nat (fun j : Usize => sl.val.length - j.val)
    (fun j => i.val ≤ j.val ∧ j.val ≤ sl.val.length ∧ ∀ k, i.val ≤ k → k < j.val →
      sl.val[k]? = some 0#u32)
  · rintro j ⟨hij, hj, hall⟩
    simp only [adapted.none_adapted_loop.body]
    have hsl : sl.val.length ≤ Usize.max := by scalar_tac
    split
    · rename_i hlt
      have hlt' : j.val < sl.val.length := by
        have h1 : j.val < (Slice.len sl).val := hlt
        rwa [slen_val] at h1
      rw [sidx _ _ hlt']
      simp only [h.zero, h.eq, bind_ok]
      by_cases hz : sl.val[j.val] = 0#u32
      · simp only [hz, decide_true, ite_true]
        obtain ⟨j2, hj2, hj2v⟩ := uadd j 1#usize (by simp; omega)
        have hj2' : j2.val = j.val + 1 := by rw [hj2v]; simp
        simp only [hj2, bind_ok, spec_ok]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro k hk1 hk2
        by_cases hkj : k = j.val
        · subst hkj; rw [List.getElem?_eq_getElem hlt', hz]
        · exact hall k hk1 (by omega)
      · simp only [hz, decide_false, Bool.false_eq_true, ite_false, spec_ok, false_iff, not_forall]
        exact ⟨j.val, hij, hlt', hz⟩
    · rename_i hge
      have : j.val = sl.val.length := by
        have : ¬ j.val < sl.val.length := by
          intro h'; apply hge; have : (Slice.len sl).val = sl.val.length := slen_val sl
          scalar_tac
        omega
      simp only [spec_ok, true_iff]
      intro k hk1 hk2
      have := hall k hk1 (by omega)
      rw [List.getElem?_eq_getElem hk2] at this
      exact Option.some.inj this
  · exact ⟨le_refl _, hi, fun k hk1 hk2 => absurd hk2 (by omega)⟩

theorem elems_empty_iff (s : set.BitSet U32) (hv : Valid s) :
    elems s = ∅ ↔ ∀ j, (hj : j < s.bit_vec.storage.val.length) → s.bit_vec.storage.val[j] = 0#u32 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hall j hj
    rw [u32_eq_zero_iff]
    intro k hk
    have := hall (32 * j + k)
    rw [mem_elems_inv s hv, bitAt_of_lt _ _ (by omega)] at this
    have e1 : (32 * j + k) / 32 = j := by omega
    have e2 : (32 * j + k) % 32 = k := by omega
    simp only [e1, e2] at this
    simpa using this
  · intro hall i hi
    rw [mem_elems_inv s hv] at hi
    by_cases hl : i / 32 < s.bit_vec.storage.val.length
    · rw [bitAt_of_lt _ _ hl, hall _ hl] at hi; simp at hi
    · rw [bitAt_of_ge _ _ (by omega)] at hi; exact Bool.false_ne_true hi

end BitSetProofs.Mut

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem count : BitSetSpecs.count_spec := by
  intro I h s hv
  unfold adapted.count_adapted
  simp only [storage_eq, bind_ok]
  have hsum : ((alloc.vec.Vec.deref s.bit_vec.storage).val.map popcount).sum = (elems s).card := by
    rw [deref_val, card_elems s hv]
  have hmax : ((alloc.vec.Vec.deref s.bit_vec.storage).val.map popcount).sum ≤ Usize.max := by
    rw [hsum]; exact (card_elems_le s).trans (nbits_le_max s)
  obtain ⟨c, hc, hcv⟩ := ok_of_spec (count_loop_spec I h _ 0#usize 0#usize (by simp) (by simp) hmax)
  exact ⟨c, hc, by rw [hcv, hsum]⟩

theorem len : BitSetSpecs.len_spec := by
  intro I h s hv
  unfold adapted.len_adapted
  exact count I h s hv

theorem is_empty : BitSetSpecs.is_empty_spec := by
  intro I h s hv
  unfold adapted.is_empty_adapted adapted.none_adapted
  simp only [storage_eq, bind_ok]
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (none_loop_spec I h (alloc.vec.Vec.deref s.bit_vec.storage) 0#usize (by simp))
  rw [hb]
  congr 1
  have e : (b = true) = (elems s = ∅) := by
    apply propext; rw [hbv, elems_empty_iff s hv]; simp [deref_val]
  cases b <;> simp_all

end BitSetProofs

namespace BitSetProofs.Mut
open bit_set

/-! ## `fill`, `remove_all`, `truncate` -/

theorem fill_loop_spec (t : U32) (v : alloc.vec.Vec U32) :
    adapted.fill_adapted_loop t v 0#usize ⦃ v' => v'.val = List.replicate v.val.length t ⦄ := by
  unfold adapted.fill_adapted_loop
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => v.val.length - p.2.val)
    (fun p => p.2.val ≤ v.val.length ∧ p.1.val.length = v.val.length ∧
      ∀ k, k < p.2.val → p.1.val[k]? = some t)
  · rintro ⟨w, j⟩ ⟨hj, hl, hall⟩
    simp only at hj hl hall
    simp only [adapted.fill_adapted_loop.body]
    have hsl : v.val.length ≤ Usize.max := by scalar_tac
    split
    · rename_i hlt
      have hlt' : j.val < w.val.length := by
        have h1 : j.val < (alloc.vec.Vec.len w).val := hlt
        rwa [vlen_val] at h1
      rw [vidxm _ _ hlt']
      obtain ⟨j2, hj2, hj2v⟩ := uadd j 1#usize (by simp; omega)
      have hj2' : j2.val = j.val + 1 := by rw [hj2v]; simp
      simp only [bind_ok, hj2, uncurry_apply_pair, spec_ok]
      refine ⟨⟨by omega, by simp [hl], ?_⟩, by omega⟩
      intro k hk
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set]
      by_cases hkj : j.val = k
      · simp [hkj, hlt']; omega
      · rw [if_neg hkj]; exact hall k (by omega)
    · rename_i hge
      have hj' : j.val = v.val.length := by
        have : ¬ j.val < w.val.length := by
          intro h'; apply hge; have : (alloc.vec.Vec.len w).val = w.val.length := vlen_val w
          scalar_tac
        omega
      simp only [spec_ok]
      apply List.ext_getElem?
      intro k
      by_cases hk : k < v.val.length
      · rw [hall k (by omega), List.getElem?_replicate]; simp [hk]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  · exact ⟨by simp, rfl, fun k hk => absurd hk (by simp)⟩

theorem fill_false_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (bv : bit_vec.BitVec U32) :
    ∃ bv', adapted.fill_adapted I bv false = ok bv' ∧ bv'.nbits = bv.nbits ∧
      bv'.storage.val = List.replicate bv.storage.val.length 0#u32 := by
  unfold adapted.fill_adapted
  obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (fill_loop_spec 0#u32 bv.storage)
  simp only [h.zero, Bool.false_eq_true, ite_false, storage_mut_eq, bind_ok, uncurry_apply_pair, hv1]
  exact ⟨_, rfl, rfl, hv1v⟩

theorem valid_zeros (bv : bit_vec.BitVec U32) (hl : bv.storage.val.length = (bv.nbits.val + 31) / 32)
    (hz : ∀ k, bitAt bv.storage.val k = false) : Inv bv ∧ elemsBV bv = ∅ := by
  refine ⟨⟨hl, fun i _ => hz i⟩, ?_⟩
  ext i; simp [mem_elemsBV, hz]

theorem remove_all_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (bv : bit_vec.BitVec U32) :
    ∃ bv', adapted.remove_all_adapted I bv = ok bv' ∧ bv'.nbits = 0#usize ∧ bv'.storage.val = [] := by
  unfold adapted.remove_all_adapted
  obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (alloc.vec.Vec.resize_spec I.coremarkerCopyInst.cloneInst bv.storage
    0#usize 0#u32 (h.clone _))
  simp only [storage_mut_eq, h.zero, bind_ok, uncurry_apply_pair, hv1, set_len_eq]
  refine ⟨_, rfl, rfl, ?_⟩
  simp only
  rw [hv1v]; simp [List.resize]

end BitSetProofs.Mut

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem make_empty : BitSetSpecs.make_empty_spec := by
  intro I h s hv
  unfold adapted.make_empty_adapted
  obtain ⟨bv, hf, hn, hst⟩ := fill_false_eq I h s.bit_vec
  rw [hf, bind_ok]
  have hl : bv.storage.val.length = (bv.nbits.val + 31) / 32 := by rw [hst, hn]; simp; exact hv.len
  have hz : ∀ k, bitAt bv.storage.val k = false := by intro k; rw [hst]; exact bitAt_replicate_zero _ _
  obtain ⟨hi, he⟩ := valid_zeros bv hl hz
  exact ⟨_, rfl, hi, he, by simp [nbits, hn], by simp [nblocks, hst]⟩

theorem clear : BitSetSpecs.clear_spec := by
  intro I h s hv
  unfold adapted.clear_adapted
  exact make_empty I h s hv

theorem reset : BitSetSpecs.reset_spec := by
  intro I h s hv
  unfold adapted.reset_adapted
  obtain ⟨bv, hr, hn, hst⟩ := remove_all_eq I h s.bit_vec
  rw [hr, bind_ok]
  have hl : bv.storage.val.length = (bv.nbits.val + 31) / 32 := by rw [hst, hn]; simp
  have hz : ∀ k, bitAt bv.storage.val k = false := by intro k; rw [hst]; simp [bitAt]
  obtain ⟨hi, he⟩ := valid_zeros bv hl hz
  exact ⟨_, rfl, hi, he, by simp [nbits, hn], by simp [nblocks, hst]⟩

end BitSetProofs

namespace BitSetProofs
open bit_set BitSetProofs.Mut

theorem truncate : BitSetSpecs.truncate_spec := by
  intro I h s hv e
  unfold adapted.truncate_adapted adapted.truncate_bv_adapted
  simp only [len_eq, bind_ok]
  by_cases hlt : e < s.bit_vec.nbits
  · have hlt' : e.val < s.bit_vec.nbits.val := hlt
    simp only [hlt, ite_true, set_len_eq, bind_ok, storage_mut_eq, uncurry_apply_pair]
    obtain ⟨k, hk, hkv⟩ := blocks_for_bits_eq I h e
    simp only [hk, bind_ok]
    have hL := hv.len
    have hkL : k.val ≤ s.bit_vec.storage.val.length := by rw [hkv, hL]; omega
    have finish : ∀ v : alloc.vec.Vec U32, v.val = s.bit_vec.storage.val.take k.val →
        ∃ s', (do let bv ← adapted.fix_last_block_adapted I { storage := v, nbits := e }
                  ok ({ bit_vec := bv } : set.BitSet U32)) = ok s' ∧ Valid s' ∧
          elems s' = (elems s).filter (· < e.val) ∧ nbits s' = min (nbits s) e.val ∧
          nblocks s' = (min (nbits s) e.val + 31) / 32 ∧ (nbits s ≤ e.val → s' = s) := by
      intro v hvv
      have hvl : v.val.length = (e.val + 31) / 32 := by rw [hvv]; simp; omega
      obtain ⟨bv, hf, hn, hl, hb⟩ := fix_last_block_eq I h { storage := v, nbits := e } hvl
      simp only at hn hl hb
      rw [hf, bind_ok]
      have hmin : min (nbits s) e.val = e.val := by unfold nbits; omega
      refine ⟨_, rfl, ⟨by rw [hl, hn]; exact hvl, ?_⟩, ?_, by show bv.nbits.val = _; rw [hn, hmin], ?_, ?_⟩
      · intro i hi
        simp only at hi ⊢
        rw [hb]
        have : ¬ i < e.val := by rw [hn] at hi; omega
        simp [this]
      · ext i
        rw [mem_elems, Finset.mem_filter, mem_elems]
        simp only [hn, hb, hvv, bitAt_take, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
          exact ⟨⟨by omega, h3⟩, h1⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h3, ⟨by omega, h2⟩, h3⟩
      · simp [nblocks, hl, hvl, hmin]
      · intro hle; unfold nbits at hle; omega
    by_cases hkl : k < alloc.vec.Vec.len s.bit_vec.storage
    · simp only [hkl, ite_true, h.zero, bind_ok]
      obtain ⟨v1, hv1, hv1v⟩ := ok_of_spec (alloc.vec.Vec.resize_spec I.coremarkerCopyInst.cloneInst
        s.bit_vec.storage k 0#u32 (h.clone _))
      simp only [hv1, bind_ok]
      exact finish v1 (by rw [hv1v]; simp [List.resize]; omega)
    · simp only [hkl, ite_false, bind_ok]
      have : k.val = s.bit_vec.storage.val.length := by
        have : ¬ k.val < (alloc.vec.Vec.len s.bit_vec.storage).val := hkl
        rw [vlen_val] at this; omega
      exact finish s.bit_vec.storage (by rw [this, List.take_length])
  · simp only [hlt, ite_false, bind_ok]
    have hge : s.bit_vec.nbits.val ≤ e.val := by have : ¬ e.val < s.bit_vec.nbits.val := hlt; omega
    refine ⟨s, rfl, hv, ?_, by simp [nbits]; omega, ?_, fun _ => rfl⟩
    · ext i; rw [Finset.mem_filter, mem_elems]; constructor
      · intro h1; exact ⟨h1, by omega⟩
      · exact fun h1 => h1.1
    · have : min (nbits s) e.val = nbits s := by simp [nbits]; omega
      rw [this]; exact hv.len

end BitSetProofs
