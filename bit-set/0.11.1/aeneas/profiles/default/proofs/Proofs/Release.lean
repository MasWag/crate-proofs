import Specs

/-!
# Proofs of the `default` profile contracts (unchanged release bodies)

Every top-level theorem `BitSetProofs.<name>` proves `BitSetSpecs.<name>_spec`
for the extracted bit-set 0.11.1 / bit-vec 0.10.1 bodies. Helpers live in
`BitSetProofs.Rel`.
-/

open Aeneas Aeneas.Std Result WP
open BitSetModel

namespace BitSetProofs.Rel
open bit_set

theorem ex_of_spec {α} {m : Result α} {p : α → Prop} (h : spec m p) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret r => exact ⟨r, rfl, (spec_ok r).mp h⟩
  | vis i k => exact absurd h (by cases i; simp [spec_vis] )
  | div => exact absurd h (by simp [spec_div])

theorem div32 (i : Usize) : ∃ z : Usize, i / 32#usize = ok z ∧ z.val = i.val / 32 := by
  have := UScalar.div_spec i (y := 32#usize) (by simp)
  simpa using this

theorem rem32 (i : Usize) : ∃ z : Usize, i % 32#usize = ok z ∧ z.val = i.val % 32 := by
  have h := UScalar.rem_spec i (y := 32#usize) (by simp)
  obtain ⟨z, hz, hp⟩ := ex_of_spec h
  exact ⟨z, hz, by simpa using hp⟩

theorem shl_one (b : Usize) (hb : b.val < 32) : ∃ z : U32, (1#u32 <<< b) = ok z ∧ z.val = 2 ^ b.val := by
  refine ⟨⟨(1#u32).bv.shiftLeft b.val⟩, ?_, ?_⟩
  · show UScalar.shiftLeft_UScalar 1#u32 b = _
    unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
    rw [if_pos (by simpa using hb)]
  · simp only [UScalar.val]
    rw [BitVec.shiftLeft_eq, BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq]
    exact Nat.pow_lt_pow_right (by norm_num) hb

theorem land_two_pow_ne_zero (n b : Nat) : n &&& 2^b ≠ 0 ↔ n.testBit b = true := by
  constructor
  · intro h; by_contra hc; apply h; apply Nat.eq_of_testBit_eq; intro j
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]; grind
  · intro h hz; have := congrArg (fun m => m.testBit b) hz
    simp [Nat.testBit_and, Nat.testBit_two_pow, h] at this

theorem test_flag (x f : U32) (b : Nat) (hf : f.val = 2 ^ b) :
    decide (x &&& f ≠ 0#u32) = x.val.testBit b := by
  have : (x &&& f ≠ 0#u32) ↔ x.val &&& 2^b ≠ 0 := by
    rw [← hf, ← UScalar.val_and]; constructor
    · intro h hz; apply h; apply UScalar.eq_of_val_eq; simpa using hz
    · intro h hz; apply h; rw [hz]; rfl
  rw [land_two_pow_ne_zero] at this
  by_cases h : x.val.testBit b <;> simp_all

theorem get_eq (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (bv : bit_vec.BitVec U32)
    (hlen : bv.storage.val.length = (bv.nbits.val + 31) / 32) (i : Usize) (hi : i.val < bv.nbits.val) :
    bit_vec.BitVec.get I bv i = ok (some (bitAt bv.storage.val i.val)) := by
  obtain ⟨w, hw, hwv⟩ := div32 i
  obtain ⟨b, hb, hbv⟩ := rem32 i
  have hb32 : b.val < 32 := by omega
  obtain ⟨f, hf, hfv⟩ := shl_one b hb32
  have hwlt : w.val < bv.storage.val.length := by rw [hlen]; omega
  have hge : ¬ (i ≥ bv.nbits) := by scalar_tac
  simp only [bit_vec.BitVec.get, bit_vec.BitVec.ensure_invariant, hI.bits, hw, hb, hge, bind_ok, ite_false]
  simp [core.slice.Slice.get, core.slice.index.SliceIndexUsizeSlice, alloc.vec.Vec.deref,
    core.option.Option.map, List.getElem?_eq_getElem hwlt,
    bit_vec.BitVec.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BBool,
    bit_vec.BitVec.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1BBool.call_once,
    hI.one, hI.shl, hf, hI.and, hI.zero, hI.ne, bitAt, hwv, hbv]
  have hw' : i.val / 32 < bv.storage.val.length := by omega
  rw [List.getElem?_eq_getElem hw']
  simp only [hfv, hbv]
  have := land_two_pow_ne_zero (bv.storage.val[i.val / 32]).val (i.val % 32)
  by_cases h : (bv.storage.val[i.val / 32]).val.testBit (i.val % 32) <;> simp_all

theorem mem_elems (s : set.BitSet U32) (i : Nat) :
    i ∈ elems s ↔ i < s.bit_vec.nbits.val ∧ bitAt s.bit_vec.storage.val i = true := by
  simp [elems, elemsBV]

theorem contains_eq (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (s : set.BitSet U32) (hs : Valid s)
    (v : Usize) : set.BitSet.contains I s v = ok (decide (v.val ∈ elems s)) := by
  have hs' : Inv s.bit_vec := hs
  unfold set.BitSet.contains
  simp only [bit_vec.BitVec.len, bind_ok]
  by_cases hv : v < s.bit_vec.nbits
  · have hv' : v.val < s.bit_vec.nbits.val := by scalar_tac
    simp only [hv, ite_true]
    unfold bit_vec.BitVec.Insts.CoreOpsIndexIndexUsizeBool.index
    rw [get_eq I hI _ hs'.len v hv']
    cases h : bitAt s.bit_vec.storage.val v.val <;>
      simp [core.option.Option.expect, Result.ofOption, mem_elems, hv', h]
  · have hv' : ¬ v.val < s.bit_vec.nbits.val := by scalar_tac
    simp [hv, mem_elems, hv']

theorem testBit_val (x : U32) (k : Nat) : x.val.testBit k = x.bv.getLsbD k := by
  show (x.bv.toNat).testBit k = x.bv.getLsbD k
  exact BitVec.testBit_toNat _

theorem testBit_and_not_flag (x f : U32) (b k : Nat) (hb : b < 32) (hk : k < 32) (hf : f.val = 2 ^ b) :
    (x &&& ~~~f).val.testBit k = (x.val.testBit k && k ≠ b) := by
  have hf' : f.bv = BitVec.ofNat 32 (2 ^ b) := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hb)]
    exact hf
  rw [testBit_val, testBit_val]
  show (x.bv &&& ~~~f.bv).getLsbD k = _
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, ← testBit_val f, hf, Nat.testBit_two_pow]
  by_cases h : k = b
  · subst h; simp
  · have h' : ¬ b = k := fun e => h e.symm
    simp only [h', decide_false, Bool.not_false, Bool.and_true, ne_eq, h, not_false_eq_true, decide_true, hk]

theorem set_false_eq (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (bv : bit_vec.BitVec U32)
    (hlen : bv.storage.val.length = (bv.nbits.val + 31) / 32) (i : Usize) (hi : i.val < bv.nbits.val) :
    ∃ bv', bit_vec.BitVec.set I bv i false = ok bv' ∧ bv'.nbits = bv.nbits ∧
      bv'.storage.val.length = bv.storage.val.length ∧
      ∀ j, bitAt bv'.storage.val j = (bitAt bv.storage.val j && j ≠ i.val) := by
  obtain ⟨w, hw, hwv⟩ := div32 i
  obtain ⟨b, hb, hbv⟩ := rem32 i
  have hb32 : b.val < 32 := by omega
  obtain ⟨f, hf, hfv⟩ := shl_one b hb32
  have hwlt : w.val < bv.storage.val.length := by rw [hlen]; omega
  have hlt : i < bv.nbits := by scalar_tac
  simp only [bit_vec.BitVec.set, bit_vec.BitVec.ensure_invariant, hI.bits, hw, hb, hlt, bind_ok,
    ite_true, hI.one, hI.shl, hf, Bool.false_eq_true, ite_false]
  have hix : bv.storage.index_usize w = ok bv.storage.val[w.val] := by
    simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hwlt]
  have himx : bv.storage.index_mut_usize w = ok (bv.storage.val[w.val], bv.storage.set w) := by
    simp [alloc.vec.Vec.index_mut_usize, hix]
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index, hix, himx, hI.not, hI.and, bind_ok]
  refine ⟨_, rfl, rfl, by simp, ?_⟩
  intro j
  simp only [alloc.vec.Vec.set_val_eq, bitAt]
  by_cases hj : j / 32 = w.val
  · have hjl : j / 32 < bv.storage.val.length := by omega
    rw [hj, List.getElem?_set_self hwlt, List.getElem?_eq_getElem hwlt]
    simp only
    rw [testBit_and_not_flag _ f b.val (j % 32) hb32 (by omega) hfv]
    by_cases hji : j = i.val
    · subst hji; simp [hbv]
    · have : j % 32 ≠ b.val := by omega
      simp [this, hji]
  · rw [List.getElem?_set_ne (by omega)]
    have : j ≠ i.val := by omega
    cases (bv.storage.val)[j / 32]? <;> simp [this]

theorem remove_thm : BitSetSpecs.remove_spec := by
  intro I hI s hs v
  have hs' : Inv s.bit_vec := hs
  unfold set.BitSet.remove
  rw [contains_eq I hI s hs v]
  simp only [bind_ok]
  by_cases hm : v.val ∈ elems s
  · have hv : v.val < s.bit_vec.nbits.val := ((mem_elems s _).mp hm).1
    obtain ⟨bv', hset, hn, hl, hb⟩ := set_false_eq I hI s.bit_vec hs'.len v hv
    simp only [hm, decide_true, ite_true, hset, bind_ok]
    refine ⟨true, { bit_vec := bv' }, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · show Inv bv'
      refine ⟨by rw [hl, hn]; exact hs'.len, ?_⟩
      intro j hj; rw [hb]; rw [hn] at hj; simp [hs'.tail j hj]
    · ext j; simp only [Finset.mem_erase, mem_elems, hb, hn]; constructor
      · rintro ⟨h1, h2⟩; simp at h2; exact ⟨h2.2, h1, h2.1⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by simp [h3, h1]⟩
    · simp [nbits, hn]
    · simp [nblocks, hl]
    · intro h; exact absurd trivial h
  · simp only [hm, decide_false, Bool.false_eq_true, ite_false]
    refine ⟨false, s, rfl, rfl, hs, ?_, rfl, rfl, fun _ => rfl⟩
    exact (Finset.erase_eq_of_notMem hm).symm

theorem clone_thm : BitSetSpecs.clone_spec := by
  intro I hI s
  have hc := Slice.clone_spec (clone := I.coremarkerCopyInst.cloneInst.clone) (s := s.bit_vec.storage.slice)
    (fun x _ => hI.clone x)
  obtain ⟨s', hs', heq⟩ := ex_of_spec hc
  simp [set.BitSet.Insts.CoreCloneClone.clone, bit_vec.BitVec.Insts.CoreCloneClone.clone,
    bit_vec.BitVec.ensure_invariant, alloc.vec.CloneVec.clone, hs', ← heq]

def emptyS : set.BitSet U32 := { bit_vec := { storage := alloc.vec.Vec.new U32, nbits := 0#usize } }

theorem default_eq : set.BitSet.Insts.CoreDefaultDefault.default U32 = ok emptyS := by
  simp [set.BitSet.Insts.CoreDefaultDefault.default, bit_vec.BitVec.Insts.CoreDefaultDefault.default, emptyS]

theorem emptyS_repr : BitSetSpecs.EmptyRepr emptyS := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · refine ⟨by simp [emptyS], ?_⟩; intro j _; simp [bitAt, emptyS]
  · simp [elems, elemsBV, emptyS]

theorem new_thm : BitSetSpecs.new_spec := ⟨emptyS, by simp [set.BitSetU32.new, default_eq], emptyS_repr⟩
theorem new_general_thm : BitSetSpecs.new_general_spec :=
  ⟨emptyS, by simp [set.BitSet.new_general, default_eq], emptyS_repr⟩
theorem default_thm : BitSetSpecs.default_spec := ⟨emptyS, default_eq, emptyS_repr⟩

theorem from_bit_vec_thm : BitSetSpecs.from_bit_vec_spec := by
  intro bv; refine ⟨{ bit_vec := bv }, rfl, rfl, fun h => ⟨h, rfl, rfl⟩⟩
theorem from_bit_vec_general_thm : BitSetSpecs.from_bit_vec_general_spec := by
  intro bv; refine ⟨{ bit_vec := bv }, rfl, rfl, fun h => ⟨h, rfl, rfl⟩⟩
theorem into_bit_vec_thm : BitSetSpecs.into_bit_vec_spec := fun _ => rfl
theorem get_ref_thm : BitSetSpecs.get_ref_spec := fun _ => rfl
theorem get_mut_thm : BitSetSpecs.get_mut_spec := fun _ => ⟨_, rfl, fun _ => rfl⟩

theorem addU {ty} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hp⟩ := ex_of_spec (UScalar.add_spec h); exact ⟨z, hz, hp⟩
theorem subU {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hp⟩ := ex_of_spec (UScalar.sub_spec h); exact ⟨z, hz, hp.1⟩
theorem mulU {ty} (x y : UScalar ty) (h : x.val * y.val ≤ UScalar.max ty) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  obtain ⟨z, hz, hp⟩ := ex_of_spec (UScalar.mul_spec h); exact ⟨z, hz, hp⟩

theorem bfb_eq (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (k : Usize) :
    ∃ n : Usize, bit_vec.blocks_for_bits I k = ok n ∧ n.val = (k.val + 31) / 32 := by
  obtain ⟨r, hr, hrv⟩ := rem32 k
  obtain ⟨q, hq, hqv⟩ := div32 k
  unfold bit_vec.blocks_for_bits
  simp only [hI.bits, hr, hq, bind_ok]
  by_cases h0 : r = 0#usize
  · have : r.val = 0 := by simp [h0]
    simp only [h0, ite_true]; refine ⟨q, rfl, ?_⟩ <;> omega
  · have : r.val ≠ 0 := fun e => h0 (by scalar_tac)
    obtain ⟨z, hz, hzv⟩ := addU q 1#usize (by scalar_tac)
    simp only [h0, ite_false, hz]; refine ⟨z, rfl, ?_⟩; simp at hzv; omega

theorem zero_and (m : U32) : (0#u32 &&& m) = 0#u32 := by
  apply UScalar.eq_of_val_eq; simp

theorem fix_zero (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (bv : bit_vec.BitVec U32)
    (hz : ∀ x ∈ bv.storage.val, x = 0#u32) (hlen : bv.storage.val.length = (bv.nbits.val + 31) / 32) :
    bit_vec.BitVec.fix_last_block I bv = ok bv := by
  obtain ⟨e, he, hev⟩ := rem32 bv.nbits
  unfold bit_vec.BitVec.fix_last_block bit_vec.BitVec.last_block_mut_with_mask
  simp only [bit_vec.BitVec.len, hI.bits, he, bind_ok]
  by_cases hpos : e > 0#usize
  · have hev' : 0 < e.val := by scalar_tac
    obtain ⟨f, hf, hfv⟩ := shl_one e (by omega)
    obtain ⟨m, hm, hmv⟩ := subU f 1#u32 (by simp [hfv])
    have hn : 1 ≤ bv.storage.val.length := by rw [hlen]; omega
    obtain ⟨n1, hn1, hn1v⟩ := subU (alloc.vec.Vec.len bv.storage) 1#usize (by simp; omega)
    have hlt : n1.val < bv.storage.val.length := by simp at hn1v; omega
    have hix : bv.storage.index_usize n1 = ok bv.storage.val[n1.val] := by
      simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hlt]
    have himx : bv.storage.index_mut_usize n1 = ok (bv.storage.val[n1.val], bv.storage.set n1) := by
      simp [alloc.vec.Vec.index_mut_usize, hix]
    have h0 : bv.storage.val[n1.val] = 0#u32 := hz _ (List.getElem_mem hlt)
    simp only [hpos, ite_true, hI.one, hI.shl, hf, hI.sub, hm, hn1,
      alloc.vec.Vec.index_mut_slice_index, himx, bind_ok, hI.and, h0]
    have hset : bv.storage.set n1 0#u32 = bv.storage := by
      apply alloc.vec.Vec.ext; simp only [alloc.vec.Vec.set_val_eq]; rw [← h0]; simp
    simp
    rw [hset]
  · simp only [hpos, ite_false, bind_ok]
    simp

theorem with_capacity_general_thm : BitSetSpecs.with_capacity_general_spec := by
  intro I hI k
  obtain ⟨n, hn, hnv⟩ := bfb_eq I hI k
  have hcl : I.coremarkerCopyInst.cloneInst.clone 0#u32 = ok 0#u32 := hI.clone _
  obtain ⟨v, hv, hvv, hvl⟩ := ex_of_spec (alloc.vec.from_elem_spec I.coremarkerCopyInst.cloneInst 0#u32 n hcl)
  have hfix := fix_zero I hI { storage := v, nbits := k } (by intro x hx; rw [hvv] at hx; exact (List.eq_of_mem_replicate hx))
    (by simp [hvv, hnv])
  refine ⟨{ bit_vec := { storage := v, nbits := k } }, ?_, ?_, ?_, rfl, ?_⟩
  · simp [set.BitSet.with_capacity_general, bit_vec.BitVec.from_elem_general, hn, hI.zero, hv, hfix,
      set.BitSet.from_bit_vec_general]
  · refine ⟨by simp [hvv, hnv], ?_⟩
    intro j _; simp only [bitAt, hvv]
    cases h : (List.replicate n.val 0#u32)[j / 32]? with
    | none => rfl
    | some b => have := List.eq_of_mem_replicate (List.mem_of_getElem? h); simp [this]
  · ext j; simp only [elems, elemsBV, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _; simp only [bitAt, hvv]
    cases h : (List.replicate n.val 0#u32)[j / 32]? with
    | none => simp
    | some b => have := List.eq_of_mem_replicate (List.mem_of_getElem? h); simp [this]
  · simp [nblocks, hvv, hnv]

end BitSetProofs.Rel

namespace BitSetProofs
open BitSetProofs.Rel

theorem new : BitSetSpecs.new_spec := new_thm
theorem new_general : BitSetSpecs.new_general_spec := new_general_thm
theorem default : BitSetSpecs.default_spec := default_thm
theorem with_capacity_general : BitSetSpecs.with_capacity_general_spec := with_capacity_general_thm
theorem from_bit_vec : BitSetSpecs.from_bit_vec_spec := from_bit_vec_thm
theorem from_bit_vec_general : BitSetSpecs.from_bit_vec_general_spec := from_bit_vec_general_thm
theorem into_bit_vec : BitSetSpecs.into_bit_vec_spec := into_bit_vec_thm
theorem get_ref : BitSetSpecs.get_ref_spec := get_ref_thm
theorem get_mut : BitSetSpecs.get_mut_spec := get_mut_thm
theorem contains : BitSetSpecs.contains_spec := fun I hI s hs v => contains_eq I hI s hs v
theorem remove : BitSetSpecs.remove_spec := remove_thm
theorem clone : BitSetSpecs.clone_spec := clone_thm

end BitSetProofs
