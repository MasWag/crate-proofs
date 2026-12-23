import Specs

/-!
# Fork A helpers: bit-level facts and the bit-vec / helper bodies

Helper lemmas for the mutation and set-operation proofs. Nothing here is an
API theorem; the API theorems are in `Proofs.Mutation` and `Proofs.SetOps`.
-/

open Aeneas Aeneas.Std Result WP
open BitSetModel

namespace BitSetProofs.Mut
open bit_set

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

theorem spec_of_ok {α : Type} {m : Result α} {P : α → Prop} {x : α} (h : m = ok x) (hp : P x) :
    m ⦃ P ⦄ := by
  rw [h]; exact (spec_ok x).mpr hp

/-! ## `u32` bits -/

theorem u32_eq_iff (x y : U32) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

theorem u32_ne_zero_iff (x : U32) : x ≠ 0#u32 ↔ x.val ≠ 0 := by
  rw [Ne, u32_eq_iff]; simp

theorem u32_val_lt (x : U32) : x.val < 2 ^ 32 := by
  have := x.hBounds; simpa [U32.numBits] using this

theorem tb_hi (x : U32) (j : Nat) (hj : 32 ≤ j) : x.val.testBit j = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (u32_val_lt x) (Nat.pow_le_pow_right (by norm_num) hj))

theorem tb_and (x y : U32) (j : Nat) : (x &&& y).val.testBit j = (x.val.testBit j && y.val.testBit j) := by
  rw [UScalar.val_and, Nat.testBit_and]

theorem tb_or (x y : U32) (j : Nat) : (x ||| y).val.testBit j = (x.val.testBit j || y.val.testBit j) := by
  rw [UScalar.val_or, Nat.testBit_or]

theorem tb_xor (x y : U32) (j : Nat) : (x ^^^ y).val.testBit j = (x.val.testBit j ^^ y.val.testBit j) := by
  rw [UScalar.val_xor, Nat.testBit_xor]

theorem tb_bv (x : U32) (j : Nat) : x.val.testBit j = x.bv.getLsbD j := BitVec.testBit_toNat _

theorem tb_not (x : U32) (j : Nat) (hj : j < 32) : (~~~x).val.testBit j = !x.val.testBit j := by
  rw [tb_bv, tb_bv]
  simp [hj]

theorem tb_zero (j : Nat) : (0#u32).val.testBit j = false := by simp

theorem u32_ext (x y : U32) (h : ∀ j, j < 32 → x.val.testBit j = y.val.testBit j) : x = y := by
  rw [u32_eq_iff]
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 32
  · exact h j hj
  · rw [tb_hi x j (by omega), tb_hi y j (by omega)]

theorem u32_eq_zero_iff (x : U32) : x = 0#u32 ↔ ∀ j, j < 32 → x.val.testBit j = false := by
  constructor
  · rintro rfl j _; simp
  · intro h; apply u32_ext; intro j hj; rw [h j hj]; simp

theorem and_flag (b t : U32) (k : Nat) (ht : t.val = 2 ^ k) :
    decide (b &&& t ≠ 0#u32) = b.val.testBit k := by
  have : (b &&& t ≠ 0#u32) ↔ (b.val.testBit k = true) := by
    rw [u32_ne_zero_iff, UScalar.val_and, ht, Nat.and_two_pow]
    cases b.val.testBit k <;> simp
  simp only [this]
  cases b.val.testBit k <;> simp

/-- `1 <<< b` for `b < 32`. -/
theorem shl_one (b : Usize) (hb : b.val < 32) : ∃ t : U32, (1#u32 <<< b) = ok t ∧ t.val = 2 ^ b.val := by
  obtain ⟨t, ht, ht1, _⟩ := ok_of_spec (U32.ShiftLeft_spec 1#u32 b hb)
  refine ⟨t, ht, ?_⟩
  rw [ht1]
  have : (2:Nat) ^ b.val < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hb
  simp [Nat.shiftLeft_eq, U32.size, U32.numBits]; simpa using this

theorem tb_two_pow (k j : Nat) : (2 ^ k).testBit j = decide (k = j) := Nat.testBit_two_pow

/-- A value whose `val` is `2^r - 1` (the mask of the low `r` bits). -/
theorem tb_low_mask (m : Nat) (r : Nat) (hm : m = 2 ^ r - 1) (j : Nat) : m.testBit j = decide (j < r) := by
  subst hm
  rw [Nat.testBit_two_pow_sub_one]

/-! ## The bit-level reading of a storage list -/

theorem mem_elems (s : set.BitSet U32) (i : Nat) :
    i ∈ elems s ↔ i < s.bit_vec.nbits.val ∧ bitAt s.bit_vec.storage.val i = true := by
  simp [elems, elemsBV]

theorem mem_elemsBV (bv : bit_vec.BitVec U32) (i : Nat) :
    i ∈ elemsBV bv ↔ i < bv.nbits.val ∧ bitAt bv.storage.val i = true := by
  simp [elemsBV]

theorem bitAt_of_lt (st : List U32) (i : Nat) (h : i / 32 < st.length) :
    bitAt st i = (st[i / 32]).val.testBit (i % 32) := by
  simp only [bitAt]; rw [List.getElem?_eq_getElem h]

theorem bitAt_of_ge (st : List U32) (i : Nat) (h : st.length ≤ i / 32) : bitAt st i = false := by
  simp only [bitAt]; rw [List.getElem?_eq_none h]

/-- Under `Inv`, membership is the raw bit. -/
theorem mem_elemsBV_inv (bv : bit_vec.BitVec U32) (hv : Inv bv) (i : Nat) :
    i ∈ elemsBV bv ↔ bitAt bv.storage.val i = true := by
  rw [mem_elemsBV]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    by_contra hc
    rw [hv.tail i (by omega)] at h
    exact Bool.false_ne_true h

theorem mem_elems_inv (s : set.BitSet U32) (hv : Valid s) (i : Nat) :
    i ∈ elems s ↔ bitAt s.bit_vec.storage.val i = true :=
  mem_elemsBV_inv s.bit_vec hv i

/-- Two invariant-satisfying bit vectors with the same raw bits have the same elements. -/
theorem elemsBV_ext (a b : bit_vec.BitVec U32) (ha : Inv a) (hb : Inv b)
    (h : ∀ i, bitAt a.storage.val i = bitAt b.storage.val i) : elemsBV a = elemsBV b := by
  ext i; rw [mem_elemsBV_inv a ha, mem_elemsBV_inv b hb, h]

theorem bitAt_set (st : List U32) (w : Nat) (x : U32) (hw : w < st.length) (k : Nat) :
    bitAt (st.set w x) k = if k / 32 = w then x.val.testBit (k % 32) else bitAt st k := by
  simp only [bitAt, List.getElem?_set]
  by_cases h : w = k / 32
  · subst h; simp [hw]
  · have : ¬ k / 32 = w := fun h' => h h'.symm
    simp [h, this]

theorem bitAt_append (st ys : List U32) (k : Nat) :
    bitAt (st ++ ys) k = if k / 32 < st.length then bitAt st k else bitAt ys (k - 32 * st.length) := by
  simp only [bitAt]
  by_cases h : k / 32 < st.length
  · simp [h, List.getElem?_append_left h]
  · simp only [h, ite_false]
    rw [List.getElem?_append_right (by omega)]
    have h1 : (k - 32 * st.length) / 32 = k / 32 - st.length := by omega
    have h2 : (k - 32 * st.length) % 32 = k % 32 := by omega
    rw [h1, h2]

theorem bitAt_replicate_zero (n k : Nat) : bitAt (List.replicate n 0#u32) k = false := by
  simp only [bitAt]
  by_cases h : k / 32 < n <;> simp [List.getElem?_replicate, h]

theorem bitAt_take (st : List U32) (n k : Nat) :
    bitAt (st.take n) k = (decide (k / 32 < n) && bitAt st k) := by
  simp only [bitAt, List.getElem?_take]
  by_cases h : k / 32 < n <;> simp [h]

theorem ceil_lt (n i : Nat) (h : i < n) : i / 32 < (n + 31) / 32 := by omega

/-! ## Lawful-instance arithmetic on `Usize` -/

theorem div32 (x : Usize) :
    ∃ y : Usize, x / 32#usize = ok y ∧ y.val = x.val / 32 := by
  obtain ⟨y, hy, hv⟩ := ok_of_spec (Usize.div_spec x (y := 32#usize) (by simp))
  exact ⟨y, hy, by simpa using hv⟩

theorem rem32 (x : Usize) : ∃ y : Usize, x % 32#usize = ok y ∧ y.val = x.val % 32 := by
  obtain ⟨y, hy, hv⟩ := ok_of_spec (UScalar.rem_spec x (y := 32#usize) (by simp))
  exact ⟨y, hy, by simpa using hv⟩

/-- `blocks_for_bits::<u32>`. -/
theorem blocks_for_bits_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (bits : Usize) :
    ∃ r : Usize, util.blocks_for_bits I bits = ok r ∧ r.val = (bits.val + 31) / 32 := by
  unfold util.blocks_for_bits
  simp only [h.bits, bind_ok]
  obtain ⟨m, hm, hmv⟩ := rem32 bits
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.div_spec bits (y := 32#usize) (by simp))
  simp only [hm, hd, bind_ok]
  have h32 : (32#usize).val = 32 := by simp
  rw [h32] at hdv
  by_cases hz : m = 0#usize
  · simp only [hz, ite_true]
    refine ⟨d, rfl, ?_⟩
    have : m.val = 0 := by rw [hz]; rfl
    rw [hdv]; omega
  · simp only [hz, ite_false]
    have hm0 : m.val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by simpa using h0))
    have hb : d.val + 1 ≤ Usize.max := by
      have : d.val ≤ bits.val / 32 := by rw [hdv]
      have : bits.val ≤ Usize.max := by scalar_tac
      omega
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (Usize.add_spec (x := d) (y := 1#usize) (by simpa using hb))
    refine ⟨r, hr, ?_⟩
    rw [hrv, hdv]; simp; omega

/-! ## Vector accesses -/

theorem vidx {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val]) := by
  rw [alloc.vec.Vec.index_slice_index]
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_usize_spec v i hi)
  rw [hx, hxv]

theorem vidxm {α : Type} (v : alloc.vec.Vec α) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (v.val[i.val], v.set i) := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨x, f⟩, hx, hxv⟩ := ok_of_spec (alloc.vec.Vec.index_mut_usize_spec v i hi)
  obtain ⟨h1, h2⟩ := hxv
  rw [hx, h1, h2]

theorem sidx {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]) := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  rw [hx, hxv]

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-! ## `contains` (release body) -/

theorem contains_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (s : set.BitSet U32) (hv : Valid s)
    (v : Usize) : set.BitSet.contains I s v = ok (decide (v.val ∈ elems s)) := by
  unfold set.BitSet.contains bit_vec.BitVec.len bit_vec.BitVec.Insts.CoreOpsIndexIndexUsizeBool.index
    bit_vec.BitVec.get bit_vec.BitVec.ensure_invariant core.option.Option.map
    bit_vec.BitVec.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BBool
    bit_vec.BitVec.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BBool.call_once
  simp only [h.bits, h.one, h.zero, h.shl, h.and, h.ne, bind_ok]
  by_cases hlt : v < s.bit_vec.nbits
  · have hlt' : v.val < s.bit_vec.nbits.val := hlt
    simp only [hlt, ite_true, show ¬ (v ≥ s.bit_vec.nbits) by scalar_tac, ite_false, core.slice.Slice.get,
      core.slice.index.Usize.get, bind_ok]
    obtain ⟨w, hw, hwv⟩ := div32 v
    obtain ⟨b, hb, hbv⟩ := rem32 v
    have hwl : w.val < s.bit_vec.storage.val.length := by
      rw [hv.len, hwv]; omega
    have hb32 : b.val < 32 := by rw [hbv]; omega
    obtain ⟨t, ht, htv⟩ := shl_one b hb32
    simp only [hw, hb, bind_ok, Slice.getElem?_Usize_eq, deref_val, List.getElem?_eq_getElem hwl, ht,
      core.option.Option.expect, ofOption, bind_tc_ok]
    rw [and_flag _ _ _ htv]
    have hbit : bitAt s.bit_vec.storage.val v.val = (s.bit_vec.storage.val[w.val]).val.testBit b.val := by
      rw [bitAt_of_lt _ _ (by rw [← hwv]; exact hwl)]; simp only [hwv, hbv]
    cases hc : (s.bit_vec.storage.val[w.val]).val.testBit b.val <;> simp [mem_elems, hbit, hc, hlt']
  · have : ¬ v.val < s.bit_vec.nbits.val := hlt
    simp only [hlt, ite_false]
    simp [mem_elems, this]

/-! ## Small arithmetic evaluations -/

theorem usub (x y : Usize) (h : y.val ≤ x.val) : ∃ z : Usize, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec (Usize.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem uadd (x y : Usize) (h : x.val + y.val ≤ Usize.max) : ∃ z : Usize, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.add_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem u32sub (x y : U32) (h : y.val ≤ x.val) : ∃ z : U32, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hzv, _⟩ := ok_of_spec (U32.sub_spec (x := x) (y := y) h)
  exact ⟨z, hz, hzv⟩

theorem one_val : (1#usize).val = 1 := by simp
theorem u32_one_val : (1#u32).val = 1 := by simp

theorem vlen_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp

theorem slen_val {α : Type} (v : Slice α) : (Slice.len v).val = v.val.length := by
  simp

theorem min_usize (a b : Usize) : core.cmp.min core.cmp.OrdUsize a b = ok (if b < a then b else a) := by
  simp [core.cmp.min, core.cmp.OrdUsize, liftFun2, core.cmp.impls.OrdUsize.min]

theorem checked_add_some (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, Usize.checked_add a b = some c ∧ c.val = a.val + b.val := by
  have := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b with
  | none => rw [hc] at this; simp at this; omega
  | some c => rw [hc] at this; exact ⟨c, rfl, this.2.1⟩

theorem checked_add_none (a b : Usize) (h : Usize.max < a.val + b.val) :
    Usize.checked_add a b = none := by
  have := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b with
  | none => rfl
  | some c => rw [hc] at this; simp at this; omega

theorem storage_mut_eq (bv : bit_vec.BitVec U32) :
    bit_vec.BitVec.storage_mut bv = ok (bv.storage, fun v => { bv with storage := v }) := rfl

theorem set_len_eq (bv : bit_vec.BitVec U32) (n : Usize) :
    bit_vec.BitVec.set_len bv n = ok { bv with nbits := n } := rfl

theorem storage_eq (bv : bit_vec.BitVec U32) :
    bit_vec.BitVec.impl.storage bv = ok (alloc.vec.Vec.deref bv.storage) := rfl

theorem len_eq (bv : bit_vec.BitVec U32) : bit_vec.BitVec.len bv = ok bv.nbits := rfl

/-! ## `set_adapted` (bit-vec `BitVec::set` with a constant assert message) -/

theorem set_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (bv : bit_vec.BitVec U32)
    (hl : bv.storage.val.length = (bv.nbits.val + 31) / 32) (i : Usize) (hi : i.val < bv.nbits.val) (x : Bool) :
    ∃ bv', adapted.set_adapted I bv i x = ok bv' ∧ bv'.nbits = bv.nbits ∧
      bv'.storage.val.length = bv.storage.val.length ∧
      ∀ k, bitAt bv'.storage.val k = if k = i.val then x else bitAt bv.storage.val k := by
  unfold adapted.set_adapted
  have hlt : i < bv.nbits := hi
  simp only [len_eq, massert, hlt, ite_true, h.bits, h.one, h.or, h.not, h.and, h.shl, bind_ok,
    storage_mut_eq, uncurry_apply_pair]
  obtain ⟨w, hw, hwv⟩ := div32 i
  obtain ⟨b, hb, hbv⟩ := rem32 i
  have hb32 : b.val < 32 := by rw [hbv]; omega
  obtain ⟨t, ht, htv⟩ := shl_one b hb32
  have hwl : w.val < bv.storage.val.length := by rw [hl, hwv]; omega
  simp only [hw, hb, ht, bind_ok, vidx _ _ hwl, vidxm _ _ hwl]
  have key : ∀ (y : U32), (∀ j, j < 32 → y.val.testBit j =
      if j = b.val then x else (bv.storage.val[w.val]).val.testBit j) →
      ∀ k, bitAt (bv.storage.set w y).val k = if k = i.val then x else bitAt bv.storage.val k := by
    intro y hy k
    rw [alloc.vec.Vec.set_val_eq, bitAt_set _ _ _ hwl]
    by_cases hk : k / 32 = w.val
    · rw [ite_cond_eq_true _ _ (eq_true hk), hy _ (by omega), bitAt_of_lt _ _ (by rw [hk]; exact hwl)]
      simp only [hk]
      by_cases hki : k = i.val
      · subst hki; simp [hbv]
      · have : ¬ k % 32 = b.val := by omega
        simp [this, hki]
    · rw [ite_cond_eq_false _ _ (eq_false hk)]
      have : ¬ k = i.val := by intro h'; apply hk; rw [h', hwv]
      simp [this]
  cases x
  · simp only [Bool.false_eq_true, ite_false, ite_true, bind_ok]
    refine ⟨_, rfl, rfl, by simp, key _ ?_⟩
    intro j hj
    rw [tb_and, tb_not _ _ hj, htv, tb_two_pow]
    by_cases hjb : j = b.val
    · subst hjb; simp
    · simp [hjb, Ne.symm hjb]
  · simp only [ite_true, bind_ok]
    refine ⟨_, rfl, rfl, by simp, key _ ?_⟩
    intro j hj
    rw [tb_or, htv, tb_two_pow]
    by_cases hjb : j = b.val
    · subst hjb; simp
    · simp [hjb, Ne.symm hjb]

/-! ## `mask_for_bits` and `fix_last_block` (copies of bit-vec helpers) -/

theorem mask_ok (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (x : Usize) :
    ∃ m, adapted.mask_for_bits_adapted I x = ok m := by
  unfold adapted.mask_for_bits_adapted
  simp only [h.zero, h.not, h.bits, h.shr, bind_ok]
  obtain ⟨r, hr, hrv⟩ := rem32 x
  obtain ⟨d, hd, hdv⟩ := usub 32#usize r (by simp; omega)
  obtain ⟨q, hq, hqv⟩ := rem32 d
  have hq32 : q.val < 32 := by omega
  obtain ⟨z, hz, _⟩ := ok_of_spec (U32.ShiftRight_spec (~~~0#u32) q hq32)
  simp only [hr, hd, hq, hz, bind_ok]
  exact ⟨z, rfl⟩

theorem fix_last_block_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (bv : bit_vec.BitVec U32)
    (hl : bv.storage.val.length = (bv.nbits.val + 31) / 32) :
    ∃ bv', adapted.fix_last_block_adapted I bv = ok bv' ∧ bv'.nbits = bv.nbits ∧
      bv'.storage.val.length = bv.storage.val.length ∧
      ∀ k, bitAt bv'.storage.val k = (bitAt bv.storage.val k && decide (k < bv.nbits.val)) := by
  unfold adapted.fix_last_block_adapted
  simp only [len_eq, storage_mut_eq, h.bits, h.one, h.shl, h.sub, h.and, bind_ok, uncurry_apply_pair]
  obtain ⟨r, hr, hrv⟩ := rem32 bv.nbits
  simp only [hr, bind_ok]
  by_cases hpos : r > 0#usize
  · have hpos' : 0 < r.val := hpos
    simp only [hpos, ite_true]
    have hr32 : r.val < 32 := by omega
    obtain ⟨t, ht, htv⟩ := shl_one r hr32
    obtain ⟨m, hm, hmv⟩ := u32sub t 1#u32 (by rw [htv, u32_one_val]; exact Nat.one_le_two_pow)
    have hL : 1 ≤ bv.storage.val.length := by rw [hl]; omega
    obtain ⟨j, hj, hjv⟩ := usub (alloc.vec.Vec.len bv.storage) 1#usize (by rw [vlen_val, one_val]; exact hL)
    have hjl : j.val < bv.storage.val.length := by rw [hjv, vlen_val, one_val]; omega
    simp only [ht, hm, hj, bind_ok, vidx _ _ hjl, vidxm _ _ hjl, uncurry_apply_pair]
    refine ⟨_, rfl, rfl, by simp, ?_⟩
    intro k
    simp only
    rw [alloc.vec.Vec.set_val_eq, bitAt_set _ _ _ hjl]
    have hjv' : j.val = bv.storage.val.length - 1 := by rw [hjv, vlen_val, one_val]
    by_cases hk : k / 32 = j.val
    · simp only [hk, ite_true]
      rw [bitAt_of_lt _ _ (by rw [hk]; exact hjl), tb_and]
      rw [tb_low_mask m.val r.val (by rw [hmv, htv, u32_one_val]) (k % 32)]
      simp only [hk]
      have : (k % 32 < r.val) ↔ (k < bv.nbits.val) := by omega
      simp [this]
    · simp only [hk, ite_false]
      by_cases hk2 : k / 32 < bv.storage.val.length
      · have : k < bv.nbits.val := by omega
        simp [this]
      · rw [bitAt_of_ge _ _ (by omega)]; simp
  · have hz : r.val = 0 := by
      have : ¬ (0 < r.val) := hpos
      omega
    simp only [hpos, ite_false]
    refine ⟨bv, rfl, rfl, rfl, ?_⟩
    intro k
    by_cases hk : k < bv.nbits.val
    · simp [hk]
    · rw [bitAt_of_ge _ _ (by omega)]; simp

/-! ## `grow` (value `false`) -/

theorem grow_loop0_noop (t : U32) (v : alloc.vec.Vec U32) (i i1 : Usize) (h : i.val ≤ i1.val) :
    adapted.grow_adapted_loop0 t v i i1 = ok v := by
  unfold adapted.grow_adapted_loop0
  rw [loop.eq_1]
  have : ¬ i1 < i := by scalar_tac
  simp [adapted.grow_adapted_loop0.body, this]

theorem grow_loop1_spec (t : U32) (v : alloc.vec.Vec U32) (cnt k : Usize) (hk : k.val ≤ cnt.val)
    (hb : v.val.length + (cnt.val - k.val) ≤ Usize.max) :
    adapted.grow_adapted_loop1 t v cnt k ⦃ v' => v'.val = v.val ++ List.replicate (cnt.val - k.val) t ⦄ := by
  unfold adapted.grow_adapted_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec U32 × Usize => cnt.val - p.2.val)
    (fun p => k.val ≤ p.2.val ∧ p.2.val ≤ cnt.val ∧ p.1.val = v.val ++ List.replicate (p.2.val - k.val) t)
  · rintro ⟨v1, k1⟩ ⟨hk1, hk2, hv1⟩
    simp only at hk1 hk2 hv1
    simp only [adapted.grow_adapted_loop1.body]
    split
    · rename_i hlt
      have hlt' : k1.val < cnt.val := hlt
      have hlen : v1.val.length < Usize.max := by rw [hv1]; simp; omega
      step as ⟨v2, hv2⟩
      step as ⟨k2, hk2v⟩
      refine ⟨by omega, by omega, ?_, by omega⟩
      simp only [hv2, hv1, hk2v]
      have : k1.val + 1 - k.val = (k1.val - k.val) + 1 := by omega
      rw [this, List.replicate_succ', List.append_assoc]
    · rename_i hge
      have : k1.val = cnt.val := by have : ¬ k1.val < cnt.val := hge; omega
      simp [hv1, this]
  · exact ⟨le_refl _, hk, by simp⟩

theorem grow_false_eq (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (bv : bit_vec.BitVec U32) (hv : Inv bv)
    (n : Usize) (hn : bv.nbits.val + n.val ≤ Usize.max) :
    ∃ bv', adapted.grow_adapted I bv n false = ok bv' ∧ bv'.nbits.val = bv.nbits.val + n.val ∧
      Inv bv' ∧ ∀ k, bitAt bv'.storage.val k = bitAt bv.storage.val k := by
  unfold adapted.grow_adapted
  obtain ⟨c, hc, hcv⟩ := checked_add_some bv.nbits n hn
  obtain ⟨nl, hnl, hnlv⟩ := blocks_for_bits_eq I h c
  obtain ⟨L, hL, hLv⟩ := blocks_for_bits_eq I h bv.nbits
  obtain ⟨r, hr, hrv⟩ := rem32 bv.nbits
  obtain ⟨mk, hmk⟩ := mask_ok I h bv.nbits
  simp only [len_eq, storage_mut_eq, h.bits, h.zero, bind_ok, lift, hc, core.option.Option.expect, ofOption,
    hnl, hL, hr, hmk, Bool.false_eq_true, ite_false, uncurry_apply_pair, ite_self, min_usize]
  have hlen := hv.len
  have hLs : bv.storage.val.length = L.val := by rw [hlen, hLv]
  have hle : L.val ≤ nl.val := by rw [hLv, hnlv, hcv]; omega
  have hnotlt : ¬ nl < alloc.vec.Vec.len bv.storage := by
    have : (alloc.vec.Vec.len bv.storage).val = L.val := by rw [vlen_val, hLs]
    scalar_tac
  simp only [hnotlt, ite_false]
  rw [grow_loop0_noop _ _ _ _ (by rw [vlen_val, hLs])]
  simp only [bind_ok]
  -- the appended zero blocks, then `set_len`, then `fix_last_block`
  have finish : ∀ (st : alloc.vec.Vec U32), st.val = bv.storage.val ++ List.replicate (nl.val - L.val) 0#u32 →
      ∃ bv', adapted.fix_last_block_adapted I { storage := st, nbits := c } = ok bv' ∧
        bv'.nbits.val = bv.nbits.val + n.val ∧ Inv bv' ∧
        ∀ k, bitAt bv'.storage.val k = bitAt bv.storage.val k := by
    intro st hst
    have hstl : st.val.length = (c.val + 31) / 32 := by rw [hst]; simp; rw [hLs, hnlv]; omega
    obtain ⟨bv', hbv', hn', hl', hbits⟩ := fix_last_block_eq I h { storage := st, nbits := c } hstl
    have hb : ∀ k, bitAt bv'.storage.val k = bitAt bv.storage.val k := by
      intro k
      rw [hbits]; simp only [hst, bitAt_append, bitAt_replicate_zero]
      by_cases hk : k / 32 < bv.storage.val.length
      · simp only [hk, ite_true]
        by_cases hk2 : k < bv.nbits.val
        · have : k < c.val := by omega
          simp [this]
        · rw [hv.tail k (by omega)]; simp
      · simp only [hk, ite_false, Bool.false_and]
        rw [bitAt_of_ge _ _ (by omega)]
    simp only at hn' hl' hbits
    refine ⟨bv', hbv', by rw [hn', hcv], ⟨by rw [hl', hn']; exact hstl, ?_⟩, hb⟩
    intro i hi
    rw [hbits]; simp only [hn'] at hi ⊢; simp; omega
  by_cases hgt : nl > alloc.vec.Vec.len bv.storage
  · simp only [hgt, ite_true]
    have hgt' : L.val < nl.val := by have : nl.val > (alloc.vec.Vec.len bv.storage).val := hgt; rw [vlen_val, hLs] at this; exact this
    obtain ⟨d, hd, hdv⟩ := usub nl (alloc.vec.Vec.len bv.storage) (by rw [vlen_val, hLs]; omega)
    have hdv' : d.val = nl.val - L.val := by rw [hdv, vlen_val, hLs]
    have hcap : bv.storage.val.length + (d.val - (0#usize).val) ≤ Usize.max := by
      rw [hLs, hdv']; simp
      have : nl.val ≤ Usize.max := by scalar_tac
      omega
    obtain ⟨st, hst, hstv⟩ := ok_of_spec (grow_loop1_spec 0#u32 bv.storage d 0#usize (by simp) hcap)
    simp only [hd, bind_ok, hst, set_len_eq]
    exact finish st (by rw [hstv, hdv']; simp)
  · simp only [hgt, ite_false, set_len_eq, bind_ok]
    have : nl.val = L.val := by
      have : ¬ nl.val > (alloc.vec.Vec.len bv.storage).val := hgt
      rw [vlen_val, hLs] at this; omega
    exact finish bv.storage (by rw [this]; simp)

end BitSetProofs.Mut
