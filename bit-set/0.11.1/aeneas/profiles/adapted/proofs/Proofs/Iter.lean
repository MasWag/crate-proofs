import Proofs.IterBase

/-!
# Iterator contracts C26–C30 (fork C)
-/

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open BitSetModel BitSetSpecs
open bit_set

namespace BitSetProofs.It

theorem apply_op_eq (I : bit_vec.BitBlock U32) (hL : LawfulU32 I) (op : adapted.OpAdapted)
    (a b : U32) : adapted.apply_op_adapted I op a b = ok (mergeOp op a b) := by
  cases op <;> simp [adapted.apply_op_adapted, mergeOp, hL.or, hL.and, hL.not, hL.xor]

theorem zipMerge_tail (op : adapted.OpAdapted) (xs ys : List U32) :
    (zipMerge op xs ys).tail = zipMerge op xs.tail ys.tail := by
  cases xs <;> cases ys <;> simp [zipMerge]

theorem blocksTail : TailOK iterInst blocksRem BlocksWF := by
  intro t ht
  obtain ⟨t', h1, h2, h3, _⟩ := blocks_next t ht
  exact ⟨t', h1, h2, h3⟩

theorem two_next_block (I : bit_vec.BitBlock U32) (hL : LawfulU32 I)
    (t : adapted.TwoBitPositionsAdapted U32) (hwf : TwoWF t) :
    ∃ t', (twoInst I).next_block t = ok ((twoRem t).head?, t') ∧ TwoWF t' ∧
      twoRem t' = (twoRem t).tail ∧ t'.merge = t.merge := by
  obtain ⟨s1, hs1, hw1, hr1, _⟩ := blocks_next t.set hwf.1
  obtain ⟨s2, hs2, hw2, hr2, _⟩ := blocks_next t.other hwf.2
  refine ⟨{ t with set := s1, other := s2 }, ?_, ⟨hw1, hw2⟩, ?_, rfl⟩
  · show adapted.TwoBitPositionsAdapted.Insts.Bit_setAdaptedNextBlockAdapted.next_block I t = _
    unfold adapted.TwoBitPositionsAdapted.Insts.Bit_setAdaptedNextBlockAdapted.next_block
    rw [hs1]; simp only [bind_ok]; rw [hs2]; simp only [bind_ok]
    unfold twoRem
    cases blocksRem t.set <;> cases blocksRem t.other <;>
      simp [zipMerge, hL.zero, apply_op_eq I hL]
  · unfold twoRem; simp [hr1, hr2, zipMerge_tail]

theorem twoTail (I : bit_vec.BitBlock U32) (hL : LawfulU32 I) :
    TailOK (twoInst I) twoRem TwoWF := by
  intro t ht
  obtain ⟨t', h1, h2, h3, _⟩ := two_next_block I hL t ht
  exact ⟨t', h1, h2, h3⟩


theorem min_ok (a b : Usize) : ∃ c, core.cmp.min core.cmp.OrdUsize a b = ok c ∧ c.val = min a.val b.val := by
  simp only [core.cmp.min, core.cmp.impls.OrdUsize.min, liftFun2]
  split <;> rename_i h <;> refine ⟨_, rfl, ?_⟩ <;> scalar_tac

theorem max_ok (a b : Usize) : ∃ c, core.cmp.max core.cmp.OrdUsize a b = ok c ∧ c.val = max a.val b.val := by
  simp only [core.cmp.max, core.cmp.impls.OrdUsize.max, liftFun2]
  split <;> rename_i h <;> refine ⟨_, rfl, ?_⟩ <;> scalar_tac

theorem valid_mem (s : set.BitSet U32) (hv : Valid s) (i : Nat) :
    i ∈ elems s ↔ bitAt s.bit_vec.storage.val i = true := by
  unfold elems elemsBV
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩
    by_contra hc
    have := hv.tail i (by omega)
    rw [this] at h; simp at h

theorem valid_lt (s : set.BitSet U32) (i : Nat) (h : i ∈ elems s) : i < s.bit_vec.nbits.val := by
  unfold elems elemsBV at h; simp at h; exact h.1

theorem valid_blocks (s : set.BitSet U32) (hv : Valid s) :
    32 * (s.bit_vec.storage.val.length - 1) ≤ Usize.max := by
  have h1 := hv.len
  have h2 : s.bit_vec.nbits.val ≤ Usize.max := by scalar_tac
  rw [h1]; omega

theorem valid_blocks_le (s : set.BitSet U32) (hv : Valid s) :
    32 * s.bit_vec.storage.val.length ≤ s.bit_vec.nbits.val + 31 := by
  rw [hv.len]; omega

theorem blocks_adapted_eq (s : set.BitSet U32) :
    adapted.blocks_adapted s = ok { storage := alloc.vec.Vec.deref s.bit_vec.storage, pos := 0#usize } := by
  simp [adapted.blocks_adapted, bit_vec.BitVec.impl.storage]

theorem blocksRem_init (s : set.BitSet U32) :
    blocksRem { storage := alloc.vec.Vec.deref s.bit_vec.storage, pos := 0#usize } =
      s.bit_vec.storage.val := by
  simp [blocksRem, alloc.vec.Vec.deref]

theorem blocksWF_init (s : set.BitSet U32) :
    BlocksWF { storage := alloc.vec.Vec.deref s.bit_vec.storage, pos := 0#usize } := by
  simp [BlocksWF]

theorem from_blocks_generic {T : Type} (inst : adapted.NextBlockAdapted T U32) (rem : T → List U32)
    (WF : T → Prop) (hT : TailOK inst rem WF) (I : bit_vec.BitBlock U32) (hL : LawfulU32 I)
    (t : T) (hwf : WF t) :
    ∃ t', adapted.BlockIterAdapted.from_blocks_adapted inst I t =
      ok { head := (rem t).head?.getD 0#u32, head_offset := 0#usize, tail := t' } ∧
      WF t' ∧ rem t' = (rem t).tail := by
  obtain ⟨t', h1, h2, h3⟩ := hT t hwf
  refine ⟨t', ?_, h2, h3⟩
  simp only [adapted.BlockIterAdapted.from_blocks_adapted, h1, hL.zero, bind_ok, lift]
  cases rem t <;> rfl

theorem repr_init {T : Type} (rem : T → List U32) (t' : T) (st : List U32) (hrem : rem t' = st.tail)
    (r : List Nat) (hr : r = blocksElems st 0) (hb : 32 * (st.length - 1) ≤ Usize.max)
    (hm : ∀ x ∈ r, x < Usize.max) :
    IterRepr rem { head := st.head?.getD 0#u32, head_offset := 0#usize, tail := t' } r := by
  refine ⟨?_, ?_, hm⟩
  · simp only [hrem]
    cases st with
    | nil => simp [hr, blocksElems, blockElems_zero]
    | cons b bs => simp [hr, blocksElems]
  · simp only [hrem, List.length_tail]; simp; omega

/-- Boolean form of a merge operation. -/
def mergeB : adapted.OpAdapted → Bool → Bool → Bool
  | .Or, a, b => a || b
  | .And, a, b => a && b
  | .AndNot, a, b => a && !b
  | .Xor, a, b => xor a b

theorem not_testBit (y : U32) (j : Nat) (hj : j < 32) : (~~~y).val.testBit j = !y.val.testBit j := by
  rw [← UScalar.bv_toNat, UScalar.bv_not, ← UScalar.bv_toNat, BitVec.testBit_toNat, BitVec.testBit_toNat]
  rw [BitVec.getLsbD_not]; simp; omega

theorem mergeOp_testBit (op : adapted.OpAdapted) (x y : U32) (j : Nat) (hj : j < 32) :
    (mergeOp op x y).val.testBit j = mergeB op (x.val.testBit j) (y.val.testBit j) := by
  cases op <;> simp [mergeOp, mergeB, UScalar.val_or, UScalar.val_and, UScalar.val_xor,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, not_testBit y j hj]

theorem zero_testBit (j : Nat) : (0#u32).val.testBit j = false := by simp

theorem bitAt_zipMerge (op : adapted.OpAdapted) (xs ys : List U32) (i : Nat) :
    bitAt (zipMerge op xs ys) i = mergeB op (bitAt xs i) (bitAt ys i) := by
  induction xs generalizing ys i with
  | nil =>
    induction ys generalizing i with
    | nil => cases op <;> simp [zipMerge, bitAt_nil, mergeB]
    | cons b bs ih =>
      simp only [zipMerge]
      by_cases hi : i < 32
      · rw [bitAt_cons_lt _ _ _ hi, bitAt_cons_lt _ _ _ hi, mergeOp_testBit _ _ _ _ hi, bitAt_nil,
          zero_testBit]
      · obtain ⟨j, rfl⟩ : ∃ j, i = 32 + j := ⟨i - 32, by omega⟩
        rw [bitAt_cons_add, bitAt_cons_add, ih, bitAt_nil, bitAt_nil]
  | cons a xs ih =>
    cases ys with
    | nil =>
      simp only [zipMerge]
      by_cases hi : i < 32
      · rw [bitAt_cons_lt _ _ _ hi, bitAt_cons_lt _ _ _ hi, mergeOp_testBit _ _ _ _ hi, bitAt_nil,
          zero_testBit]
      · obtain ⟨j, rfl⟩ : ∃ j, i = 32 + j := ⟨i - 32, by omega⟩
        rw [bitAt_cons_add, bitAt_cons_add, ih, bitAt_nil, bitAt_nil]
    | cons b bs =>
      simp only [zipMerge]
      by_cases hi : i < 32
      · rw [bitAt_cons_lt _ _ _ hi, bitAt_cons_lt _ _ _ hi, bitAt_cons_lt _ _ _ hi,
          mergeOp_testBit _ _ _ _ hi]
      · obtain ⟨j, rfl⟩ : ∃ j, i = 32 + j := ⟨i - 32, by omega⟩
        rw [bitAt_cons_add, bitAt_cons_add, bitAt_cons_add, ih]

theorem zipMerge_length (op : adapted.OpAdapted) (xs ys : List U32) :
    (zipMerge op xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => simp [zipMerge]
    | cons b bs ih => simp [zipMerge] at *; omega
  | cons a xs ih =>
    cases ys with
    | nil =>
      have := ih []
      simp [zipMerge] at *; omega
    | cons b bs => simp [zipMerge, ih]

theorem twoRem_init (a b : set.BitSet U32) (op : adapted.OpAdapted) :
    twoRem { set := { storage := alloc.vec.Vec.deref a.bit_vec.storage, pos := 0#usize },
             other := { storage := alloc.vec.Vec.deref b.bit_vec.storage, pos := 0#usize },
             merge := op } = zipMerge op a.bit_vec.storage.val b.bit_vec.storage.val := by
  simp [twoRem, blocksRem, alloc.vec.Vec.deref]

theorem two_ctor (I : bit_vec.BitBlock U32) (hL : LawfulU32 I) (a b : set.BitSet U32)
    (hva : Valid a) (hvb : Valid b) (op : adapted.OpAdapted) (S : Finset Nat)
    (hS : ∀ i, i ∈ S ↔ mergeB op (bitAt a.bit_vec.storage.val i) (bitAt b.bit_vec.storage.val i) = true)
    (hSb : ∀ x ∈ S, x < Usize.max) :
    ∃ it, adapted.two_adapted I a b op = ok it ∧ TwoR it (enum S) := by
  obtain ⟨t', h1, h2, h3⟩ := from_blocks_generic (twoInst I) twoRem TwoWF (twoTail I hL) I hL
    { set := { storage := alloc.vec.Vec.deref a.bit_vec.storage, pos := 0#usize },
      other := { storage := alloc.vec.Vec.deref b.bit_vec.storage, pos := 0#usize },
      merge := op } ⟨blocksWF_init a, blocksWF_init b⟩
  rw [twoRem_init] at h1 h3
  refine ⟨_, ?_, h2, repr_init twoRem t' _ h3 _ ?_ ?_ ?_⟩
  · simp only [adapted.two_adapted, blocks_adapted_eq, bind_ok]; exact h1
  · apply enum_eq_blocksElems; intro i; rw [hS, bitAt_zipMerge]
  · rw [zipMerge_length]
    have := valid_blocks a hva; have := valid_blocks b hvb
    omega
  · intro x hx; exact hSb x ((Finset.mem_sort _).mp hx)

/-- Total population count of a block list. -/
def popsum : List U32 → Nat
  | [] => 0
  | b :: bs => popcount b + popsum bs

theorem blockElems_length (b : U32) (off : Nat) : (blockElems b off).length = popcount b := by
  simp [blockElems, popcount]

theorem blocksElems_length (bs : List U32) (off : Nat) : (blocksElems bs off).length = popsum bs := by
  induction bs generalizing off with
  | nil => simp [blocksElems, popsum]
  | cons b bs ih => simp [blocksElems, popsum, blockElems_length, ih]

theorem popcount_le (b : U32) : popcount b ≤ 32 := by
  unfold popcount
  calc _ ≤ (List.range 32).length := List.length_filter_le _ _
    _ = 32 := List.length_range

theorem popsum_le (bs : List U32) : popsum bs ≤ 32 * bs.length := by
  induction bs with
  | nil => simp [popsum]
  | cons b bs ih => simp [popsum]; have := popcount_le b; omega

theorem repr_length {T : Type} (rem : T → List U32) (it : adapted.BlockIterAdapted T U32)
    (r : List Nat) (hr : IterRepr rem it r) : r.length = popcount it.head + popsum (rem it.tail) := by
  rw [hr.1, List.length_append, blockElems_length, blocksElems_length]

theorem count_generic {T : Type} (inst : adapted.NextBlockAdapted T U32) (rem : T → List U32)
    (WF : T → Prop) (hT : TailOK inst rem WF) (I : bit_vec.BitBlock U32) (hL : LawfulU32 I)
    (it : adapted.BlockIterAdapted T U32) (r : List Nat) (hwf : WF it.tail)
    (hr : IterRepr rem it r) (hlen : r.length ≤ Usize.max) :
    ∃ c, adapted.BlockIterAdapted.count_adapted inst I it = ok c ∧ c.val = r.length := by
  have hrl := repr_length rem it r hr
  set N := popsum (rem it.tail) with hN
  have hloop := loop.spec_decr_nat (fun x : T × Usize => (rem x.1).length)
    (fun x => WF x.1 ∧ x.2.val + popsum (rem x.1) = N)
    (fun v : Usize => v.val = N)
    (fun x => adapted.BlockIterAdapted.count_adapted_loop.body inst I x.1 x.2) (it.tail, 0#usize)
    (by
      rintro ⟨t, acc⟩ ⟨hwft, hacc⟩
      unfold adapted.BlockIterAdapted.count_adapted_loop.body
      obtain ⟨t', hnext, hwf', hrem'⟩ := hT t hwft
      rw [hnext]; simp only [bind_ok]
      cases hrt : rem t with
      | nil =>
        simp only [List.head?_nil]
        refine spec_of_eq rfl ?_
        dsimp only
        rw [hrt] at hacc; simp [popsum] at hacc; exact hacc
      | cons b bs =>
        simp only [List.head?_cons]
        obtain ⟨c, hc, hcv⟩ := hL.count_ones b
        rw [hrt] at hacc hrem'; simp only [popsum] at hacc
        obtain ⟨a', ha', ha'v⟩ := ok_of_spec (Usize.add_spec (x := acc) (y := c) (by
          rw [hcv]; omega))
        refine spec_of_eq (v := ControlFlow.cont (t', a')) ?_ ?_
        · simp [hc, ha']
        dsimp only
        refine ⟨⟨hwf', ?_⟩, ?_⟩
        · rw [hrem', ha'v, hcv]; simp; omega
        · simp [hrem'])
    ⟨hwf, by simp [hN]⟩
  obtain ⟨v, hv, hvv⟩ := ok_of_spec hloop
  obtain ⟨c, hc, hcv⟩ := hL.count_ones it.head
  obtain ⟨s, hs, hsv⟩ := ok_of_spec (Usize.add_spec (x := c) (y := v) (by
    rw [hcv, hvv]; omega))
  refine ⟨s, ?_, ?_⟩
  · unfold adapted.BlockIterAdapted.count_adapted adapted.BlockIterAdapted.count_adapted_loop
    simp only [hc, bind_ok]
    rw [hv]; simp only [bind_ok]; exact hs
  · rw [hsv, hcv, hvv, hrl]

theorem blocks_size (t : adapted.BlocksAdapted U32) (hwf : BlocksWF t) :
    ∃ v : Usize, v.val = (blocksRem t).length ∧
      adapted.BlocksAdapted.Insts.Bit_setAdaptedNextBlockAdapted.size_hint_block t = ok (v, some v) := by
  unfold BlocksWF at hwf
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (Usize.sub_spec (x := Slice.len t.storage) (y := t.pos) (by
    simp [Slice.len]; scalar_tac))
  refine ⟨v, ?_, ?_⟩
  · rw [hvv.1]; simp [blocksRem, Slice.len]
  · simp only [adapted.BlocksAdapted.Insts.Bit_setAdaptedNextBlockAdapted.size_hint_block, hv, bind_ok]

theorem size_generic {T : Type} (inst : adapted.NextBlockAdapted T U32) (rem : T → List U32)
    (WF : T → Prop)
    (hS : ∀ t, WF t → ∃ lo v, v.val = (rem t).length ∧ inst.size_hint_block t = ok (lo, some v))
    (I : bit_vec.BitBlock U32) (hL : LawfulU32 I)
    (it : adapted.BlockIterAdapted T U32) (r : List Nat) (hwf : WF it.tail)
    (hr : IterRepr rem it r) (hsz : IterSize rem it) :
    ∃ lo hi, adapted.BlockIterAdapted.size_hint_adapted inst I it = ok (lo, hi) ∧
      lo.val ≤ r.length ∧ ∀ u, hi = some u → r.length ≤ u.val := by
  obtain ⟨lo, v, hv, hsh⟩ := hS it.tail hwf
  unfold IterSize at hsz
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (Usize.add_spec (x := 1#usize) (y := v) (by simp; omega))
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (Usize.mul_spec (x := w) (y := 32#usize) (by
    simp [hwv, hv]; omega))
  refine ⟨0#usize, some z, ?_, by simp, ?_⟩
  · simp only [adapted.BlockIterAdapted.size_hint_adapted, hsh, bind_ok, hL.bits]
    simp [hw, hz]
  · intro u hu; cases hu
    rw [hzv, hwv, hv, repr_length rem it r hr]
    have := popcount_le it.head; have := popsum_le (rem it.tail)
    simp; omega

theorem two_size (I : bit_vec.BitBlock U32) (t : adapted.TwoBitPositionsAdapted U32) (hwf : TwoWF t) :
    ∃ lo v, v.val = (twoRem t).length ∧ (twoInst I).size_hint_block t = ok (lo, some v) := by
  obtain ⟨va, hva, ha⟩ := blocks_size t.set hwf.1
  obtain ⟨vb, hvb, hb⟩ := blocks_size t.other hwf.2
  obtain ⟨m, hm, hmv⟩ := max_ok va vb
  refine ⟨m, m, ?_, ?_⟩
  · rw [hmv, hva, hvb]; unfold twoRem; rw [zipMerge_length]
  · show adapted.TwoBitPositionsAdapted.Insts.Bit_setAdaptedNextBlockAdapted.size_hint_block I t = _
    simp only [adapted.TwoBitPositionsAdapted.Insts.Bit_setAdaptedNextBlockAdapted.size_hint_block,
      ha, hb, bind_ok]
    simp only [adapted.zip_max_adapted, hm, bind_ok]
    simp only [core.cmp.max, liftFun2] at hm
    simp only [core.cmp.max, liftFun2]
    simp at hm ⊢; rw [hm]

theorem iter_shape (I : bit_vec.BitBlock U32) (hL : LawfulU32 I) (s : set.BitSet U32) :
    ∃ (t' : adapted.BlocksAdapted U32) (h0 : U32),
      adapted.iter_adapted I s = ok (adapted.BlockIterAdapted.mk h0 0#usize t') ∧
      BlocksWF t' ∧ blocksRem t' = s.bit_vec.storage.val.tail := by
  obtain ⟨t', h1, h2, h3⟩ := from_blocks_generic iterInst blocksRem BlocksWF blocksTail I hL
    _ (blocksWF_init s)
  rw [blocksRem_init] at h1 h3
  refine ⟨t', (s.bit_vec.storage.val.head?.getD 0#u32), ?_, h2, h3⟩
  simp only [adapted.iter_adapted, blocks_adapted_eq, bind_ok]; exact h1

theorem two_shape (I : bit_vec.BitBlock U32) (hL : LawfulU32 I) (a b : set.BitSet U32)
    (op : adapted.OpAdapted) :
    ∃ t', adapted.two_adapted I a b op = ok
      { head := (zipMerge op a.bit_vec.storage.val b.bit_vec.storage.val).head?.getD 0#u32,
        head_offset := 0#usize, tail := t' } ∧ TwoWF t' ∧
      twoRem t' = (zipMerge op a.bit_vec.storage.val b.bit_vec.storage.val).tail := by
  obtain ⟨t', h1, h2, h3⟩ := from_blocks_generic (twoInst I) twoRem TwoWF (twoTail I hL) I hL
    { set := { storage := alloc.vec.Vec.deref a.bit_vec.storage, pos := 0#usize },
      other := { storage := alloc.vec.Vec.deref b.bit_vec.storage, pos := 0#usize },
      merge := op } ⟨blocksWF_init a, blocksWF_init b⟩
  rw [twoRem_init] at h1 h3
  refine ⟨t', ?_, h2, h3⟩
  simp only [adapted.two_adapted, blocks_adapted_eq, bind_ok]; exact h1

theorem size_init (st : List U32) (n : Nat) (hst : st.length = (n + 31) / 32) (hp : n + 32 ≤ Usize.max + 1) :
    32 * (1 + st.tail.length) ≤ Usize.max := by
  have : 32 ≤ Usize.max := by scalar_tac
  simp only [List.length_tail]
  rcases Nat.eq_zero_or_pos st.length with h | h
  · rw [h]; omega
  · omega

/-- `count` for `Iter` under the extra premise `r.length ≤ usize::MAX`, which
holds for every state reachable from a valid set (`enum_card_le`); see the
report: `iter_count_spec` without it is false for unreachable represented states. -/
theorem iter_count_of_len (I : bit_vec.BitBlock U32) (hL : LawfulU32 I) (it : Iter) (r : List Nat)
    (hr : IterR it r) (hlen : r.length ≤ Usize.max) :
    ∃ c, adapted.BlockIterAdapted.count_adapted iterInst I it = ok c ∧ c.val = r.length :=
  count_generic iterInst blocksRem BlocksWF blocksTail I hL it r hr.1 hr.2 hlen

theorem two_count_of_len (I : bit_vec.BitBlock U32) (hL : LawfulU32 I) (it : Two) (r : List Nat)
    (hr : TwoR it r) (hlen : r.length ≤ Usize.max) :
    ∃ c, adapted.BlockIterAdapted.count_adapted (twoInst I) I it = ok c ∧ c.val = r.length :=
  count_generic (twoInst I) twoRem TwoWF (twoTail I hL) I hL it r hr.1 hr.2 hlen

/-- Initial lists of all iterator constructors have length at most `usize::MAX`
(every element is below some `nbits ≤ usize::MAX`), and `next` only shortens them. -/
theorem enum_card_le (S : Finset Nat) (n : Nat) (hn : n ≤ Usize.max) (hS : ∀ x ∈ S, x < n) :
    (enum S).length ≤ Usize.max := by
  rw [enum, Finset.length_sort]
  calc S.card ≤ (Finset.range n).card := Finset.card_le_card (fun x hx => Finset.mem_range.mpr (hS x hx))
    _ = n := Finset.card_range n
    _ ≤ _ := hn

theorem repr_nodup {T : Type} (rem : T → List U32) (it : adapted.BlockIterAdapted T U32)
    (r : List Nat) (hr : IterRepr rem it r) : r.Nodup := by
  have : r = blocksElems (it.head :: rem it.tail) it.head_offset.val := by
    rw [hr.1, blocksElems]
  rw [this, blocksElems_eq]
  exact (List.nodup_range.filter _).map (fun a b h => by simpa using h)

theorem repr_length_le {T : Type} (rem : T → List U32) (it : adapted.BlockIterAdapted T U32)
    (r : List Nat) (hr : IterRepr rem it r) : r.length ≤ Usize.max := by
  rw [← List.toFinset_card_of_nodup (repr_nodup rem it r hr)]
  calc r.toFinset.card ≤ (Finset.range Usize.max).card :=
        Finset.card_le_card (fun x hx => Finset.mem_range.mpr (hr.2.2 x (List.mem_toFinset.mp hx)))
    _ = Usize.max := Finset.card_range _

end BitSetProofs.It

namespace BitSetProofs

theorem iter : iter_spec := by
  intro I hL s hv
  obtain ⟨t', h1, h2, h3⟩ := It.from_blocks_generic iterInst blocksRem BlocksWF It.blocksTail I hL
    _ (It.blocksWF_init s)
  rw [It.blocksRem_init] at h1 h3
  refine ⟨_, ?_, h2, It.repr_init blocksRem t' _ h3 _ ?_ (It.valid_blocks s hv) ?_⟩
  · simp only [adapted.iter_adapted, It.blocks_adapted_eq, bind_ok]; exact h1
  · exact It.enum_eq_blocksElems _ _ (It.valid_mem s hv)
  · intro x hx
    have := It.valid_lt s x ((Finset.mem_sort _).mp hx)
    scalar_tac

theorem iter_next : iter_next_spec := by
  intro I hL it r hr
  obtain ⟨o, it', h1, h2, h3, h4, _⟩ :=
    It.next_generic iterInst blocksRem BlocksWF It.blocksTail I hL it r hr.1 hr.2
  exact ⟨o, it', h1, h2, h3, h4⟩

theorem two_next : two_next_spec := by
  intro I hL it r hr
  obtain ⟨o, it', h1, h2, h3, h4, _⟩ :=
    It.next_generic (twoInst I) twoRem TwoWF (It.twoTail I hL) I hL it r hr.1 hr.2
  exact ⟨o, it', h1, h2, h3, h4⟩

theorem intersection_next : intersection_next_spec := by
  intro I hL it r hr
  obtain ⟨htwo, hlen⟩ := hr
  unfold adapted.IntersectionAdapted.next_adapted
  by_cases hn : it.n = 0#usize
  · have hr0 : r = [] := by
      have : it.n.val = 0 := by rw [hn]; rfl
      rw [this] at hlen; exact List.eq_nil_of_length_eq_zero (by omega)
    subst hr0
    refine ⟨none, it, ?_, rfl, htwo, by simp⟩
    simp [hn]
  · have hnv : it.n.val ≠ 0 := by
      intro h0; apply hn; apply UScalar.eq_of_val_eq; simpa using h0
    obtain ⟨n', hn', hn'v⟩ := It.ok_of_spec (Usize.sub_spec (x := it.n) (y := 1#usize) (by simp; omega))
    obtain ⟨o, it', h1, h2, h3⟩ := two_next I hL it.iter r htwo
    refine ⟨o, { iter := it', n := n' }, ?_, h2, h3, ?_⟩
    · simp [hn, hn', h1]
    · simp only; rw [hn'v.1]; simp; omega

theorem union : union_spec := by
  intro I hL a b hva hvb
  apply It.two_ctor I hL a b hva hvb .Or
  · intro i; simp [Finset.mem_union, It.valid_mem a hva, It.valid_mem b hvb, It.mergeB]
  · intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · have := It.valid_lt a x h; scalar_tac
    · have := It.valid_lt b x h; scalar_tac

theorem difference : difference_spec := by
  intro I hL a b hva hvb
  apply It.two_ctor I hL a b hva hvb .AndNot
  · intro i; simp [Finset.mem_sdiff, It.valid_mem a hva, It.valid_mem b hvb, It.mergeB]
  · intro x hx
    have := It.valid_lt a x (Finset.mem_sdiff.mp hx).1; scalar_tac

theorem symmetric_difference : symmetric_difference_spec := by
  intro I hL a b hva hvb
  apply It.two_ctor I hL a b hva hvb .Xor
  · intro i; simp only [Finset.mem_symmDiff, It.valid_mem a hva, It.valid_mem b hvb, It.mergeB]
    cases bitAt a.bit_vec.storage.val i <;> cases bitAt b.bit_vec.storage.val i <;> simp
  · intro x hx
    rcases Finset.mem_symmDiff.mp hx with h | h
    · have := It.valid_lt a x h.1; scalar_tac
    · have := It.valid_lt b x h.1; scalar_tac

theorem intersection : intersection_spec := by
  intro I hL a b hva hvb
  obtain ⟨it, h1, h2⟩ := It.two_ctor I hL a b hva hvb .And (elems a ∩ elems b)
    (by intro i; simp [Finset.mem_inter, It.valid_mem a hva, It.valid_mem b hvb, It.mergeB])
    (by intro x hx; have := It.valid_lt a x (Finset.mem_inter.mp hx).1; scalar_tac)
  obtain ⟨c, hc, hcv⟩ := It.min_ok a.bit_vec.nbits b.bit_vec.nbits
  refine ⟨{ iter := it, n := c }, ?_, h2, ?_⟩
  · simp only [adapted.intersection_adapted, bit_vec.BitVec.len, bind_ok, hc, h1]
  · simp only [enum, Finset.length_sort, hcv]
    apply le_min
    · calc (elems a ∩ elems b).card ≤ (Finset.range a.bit_vec.nbits.val).card := by
            apply Finset.card_le_card; intro x hx
            exact Finset.mem_range.mpr (It.valid_lt a x (Finset.mem_inter.mp hx).1)
        _ = _ := Finset.card_range _
    · calc (elems a ∩ elems b).card ≤ (Finset.range b.bit_vec.nbits.val).card := by
            apply Finset.card_le_card; intro x hx
            exact Finset.mem_range.mpr (It.valid_lt b x (Finset.mem_inter.mp hx).2)
        _ = _ := Finset.card_range _

theorem intersection_count : intersection_count_spec := by
  intro I hL it r hr
  obtain ⟨c, h1, h2⟩ := It.count_generic (twoInst I) twoRem TwoWF (It.twoTail I hL) I hL it.iter r
    hr.1.1 hr.1.2 (by have := hr.2; scalar_tac)
  exact ⟨c, h1, h2⟩

theorem iter_size_hint : iter_size_hint_spec := by
  intro I hL it r hr hsz
  exact It.size_generic iterInst blocksRem BlocksWF
    (fun t ht => by obtain ⟨v, h1, h2⟩ := It.blocks_size t ht; exact ⟨v, v, h1, h2⟩)
    I hL it r hr.1 hr.2 hsz

theorem two_size_hint : two_size_hint_spec := by
  intro I hL it r hr hsz
  exact It.size_generic (twoInst I) twoRem TwoWF (fun t ht => It.two_size I t ht)
    I hL it r hr.1 hr.2 hsz

theorem intersection_size_hint : intersection_size_hint_spec := by
  intro it r hr
  refine ⟨0#usize, some it.n, rfl, by simp, ?_⟩
  intro u hu; cases hu; exact hr.2

theorem iter_size_reachable : iter_size_reachable_spec := by
  refine ⟨?_, ?_⟩
  · intro I hL s hv hp it hit
    obtain ⟨t', _, h1, _, h3⟩ := It.iter_shape I hL s
    rw [h1] at hit; obtain rfl : _ = it := by simpa using hit
    unfold IterSize; rw [h3]
    exact It.size_init _ _ hv.len hp
  · intro I hL it it' o r hr hsz hnext
    obtain ⟨o2, it2, h1, _, _, _, hle⟩ :=
      It.next_generic iterInst blocksRem BlocksWF It.blocksTail I hL it r hr.1 hr.2
    rw [h1] at hnext; simp at hnext; obtain ⟨_, rfl⟩ := hnext
    unfold IterSize at *; omega

theorem two_size_reachable : two_size_reachable_spec := by
  refine ⟨?_, ?_⟩
  · intro I hL a b hva hvb hpa hpb it hit
    have key : ∀ op, adapted.two_adapted I a b op = ok it → IterSize twoRem it := by
      intro op hop
      obtain ⟨t', h1, _, h3⟩ := It.two_shape I hL a b op
      rw [h1] at hop; obtain rfl : _ = it := by simpa using hop
      unfold IterSize; rw [h3, List.length_tail, It.zipMerge_length]
      have ha := hva.len; have hb := hvb.len
      unfold PSize nbits at hpa hpb
      have : 32 ≤ Usize.max := by scalar_tac
      omega
    rcases hit with h | h | h
    · exact key _ h
    · exact key _ h
    · exact key _ h
  · intro I hL it it' o r hr hsz hnext
    obtain ⟨o2, it2, h1, _, _, _, hle⟩ :=
      It.next_generic (twoInst I) twoRem TwoWF (It.twoTail I hL) I hL it r hr.1 hr.2
    rw [h1] at hnext; simp at hnext; obtain ⟨_, rfl⟩ := hnext
    unfold IterSize at *; omega

theorem iter_clone : iter_clone_spec := by
  intro I hL it
  simp [adapted.BlockIterAdapted.Insts.CoreCloneClone.clone, hL.clone,
    adapted.BlocksAdapted.Insts.CoreCloneClone, adapted.BlocksAdapted.Insts.CoreCloneClone.clone,
    core.clone.impls.CloneShared.clone, lift]

theorem two_clone : two_clone_spec := by
  intro I hL it
  have hop : ∀ op, adapted.OpAdapted.Insts.CoreCloneClone.clone op = ok op := by
    intro op; cases op <;> rfl
  simp [adapted.BlockIterAdapted.Insts.CoreCloneClone.clone, hL.clone,
    adapted.TwoBitPositionsAdapted.Insts.CoreCloneClone, adapted.TwoBitPositionsAdapted.Insts.CoreCloneClone.clone,
    adapted.BlocksAdapted.Insts.CoreCloneClone.clone, hop,
    core.clone.impls.CloneShared.clone, lift]

theorem intersection_clone : intersection_clone_spec := by
  intro I hL it
  have hop : ∀ op, adapted.OpAdapted.Insts.CoreCloneClone.clone op = ok op := by
    intro op; cases op <;> rfl
  simp [adapted.IntersectionAdapted.Insts.CoreCloneClone.clone,
    adapted.BlockIterAdapted.Insts.CoreCloneClone.clone, hL.clone,
    adapted.TwoBitPositionsAdapted.Insts.CoreCloneClone, adapted.TwoBitPositionsAdapted.Insts.CoreCloneClone.clone,
    adapted.BlocksAdapted.Insts.CoreCloneClone.clone, hop,
    core.clone.impls.CloneShared.clone, lift]

theorem iter_count : iter_count_spec := by
  intro I hL it r hr
  exact It.iter_count_of_len I hL it r hr (It.repr_length_le blocksRem it r hr.2)

theorem two_count : two_count_spec := by
  intro I hL it r hr
  exact It.two_count_of_len I hL it r hr (It.repr_length_le twoRem it r hr.2)

end BitSetProofs
