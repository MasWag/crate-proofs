import Specs

/-!
# Iterator proofs: shared helpers (fork C)

Lowest-set-bit facts for `u32`, the block/element correspondence
`blocksElems`, and the generic `BlockIter::next` theorem over an abstract
block tail. Helpers only; final theorems are in `Proofs.Iter` and
`Proofs.Order`.
-/

open Aeneas Aeneas.Std Result Aeneas.Std.WP
open BitSetModel

namespace BitSetProofs.It

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

theorem filter_lt_range (l n : Nat) (hl : l ≤ n) :
    (List.range n).filter (fun i => decide (i < l)) = List.range l := by
  obtain ⟨d, rfl⟩ : ∃ d, n = l + d := ⟨n - l, by omega⟩
  rw [List.range_add, List.filter_append]
  rw [List.filter_eq_self.2 (by intro a ha; simpa [List.mem_range] using ha)]
  rw [List.filter_eq_nil_iff.2 (by intro a ha; simp at ha; obtain ⟨b, _, rfl⟩ := ha; simp)]
  simp

theorem popcount_of_val (k : U32) (l : Nat) (hl : l ≤ 32) (hk : k.val = 2^l - 1) :
    popcount k = l := by
  unfold popcount; rw [hk]
  simp only [Nat.testBit_two_pow_sub_one]
  rw [filter_lt_range l 32 hl, List.length_range]

theorem u32_val_lt (h : U32) : h.val < 2^32 := by
  have := h.hBounds; simp at *; scalar_tac

/-- Lowest set bit isolation: `x & (!x + 1)` is `2^l` for the lowest set bit `l`. -/
theorem bv_key (x : BitVec 32) (l : Nat) (hl32 : l < 32) (hl : x.getLsbD l = true)
    (hlow : ∀ j < l, x.getLsbD j = false) : x &&& (~~~x + 1#32) = BitVec.twoPow 32 l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, ← BitVec.neg_eq_not_add, BitVec.getLsbD_neg, BitVec.getLsbD_twoPow]
  rcases Nat.lt_trichotomy i l with h | h | h
  · simp [hlow i h]; omega
  · subst h
    have : ¬ ∃ j < i, x.getLsbD j = true := by
      rintro ⟨j, hj, hx⟩; rw [hlow j hj] at hx; simp at hx
    simp [hl, hi, this]
  · have : ∃ j < i, x.getLsbD j = true := ⟨l, h, hl⟩
    cases hxi : x.getLsbD i <;> simp [hi, this] <;> omega

/-- Clearing the lowest set bit: `x & (x - 1)` is `x ^ 2^l`. -/
theorem bv_key2 (x : BitVec 32) (l : Nat) (hl32 : l < 32) (hl : x.getLsbD l = true)
    (hlow : ∀ j < l, x.getLsbD j = false) : x &&& (x - 1#32) = x ^^^ BitVec.twoPow 32 l := by
  have hsub : x - 1#32 = ~~~(-x) := by
    rw [BitVec.neg_eq_not_add, BitVec.not_add_one, BitVec.not_not]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [hsub, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_neg, BitVec.getLsbD_xor,
    BitVec.getLsbD_twoPow]
  rcases Nat.lt_trichotomy i l with h | h | h
  · simp [hlow i h]; omega
  · subst h
    have : ¬ ∃ j < i, x.getLsbD j = true := by
      rintro ⟨j, hj, hx⟩; rw [hlow j hj] at hx; simp at hx
    simp [hl, hi, this]
  · have : ∃ j < i, x.getLsbD j = true := ⟨l, h, hl⟩
    cases hxi : x.getLsbD i <;> simp [hi, this] <;> omega

theorem lowbit (h : U32) (hne : h ≠ 0#u32) :
    ∃ u k m, (~~~h + 1#u32 : Result U32) = ok u ∧ (h &&& u) - 1#u32 = ok k ∧ h - 1#u32 = ok m ∧
      (∃ l, l < 32 ∧ k.val = 2^l - 1 ∧ h.val.testBit l = true ∧ (∀ j < l, h.val.testBit j = false) ∧
        (h &&& m).val = h.val ^^^ 2^l) := by
  have hv : h.val ≠ 0 := by
    intro h0; apply hne; apply UScalar.eq_of_val_eq; simpa using h0
  have hex : ∃ i, h.val.testBit i = true := Nat.exists_testBit_of_ne_zero hv
  classical
  let l := Nat.find hex
  have hl : h.val.testBit l = true := Nat.find_spec hex
  have hlow : ∀ j < l, h.val.testBit j = false := by
    intro j hj; have := Nat.find_min hex hj; simpa using this
  have hl32 : l < 32 := by
    by_contra hc
    have : h.val.testBit l = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (u32_val_lt h) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this] at hl
  have hp1 : 1 ≤ 2^l := Nat.one_le_two_pow
  have hp2 : 2^l ≤ 2^31 := Nat.pow_le_pow_right (by omega) (by omega)
  set x := h.bv with hx
  have hxv : x.toNat = h.val := by simp [hx]
  have hxl : x.getLsbD l = true := by rw [← BitVec.testBit_toNat, hxv]; exact hl
  have hxlow : ∀ j < l, x.getLsbD j = false := by
    intro j hj; rw [← BitVec.testBit_toNat, hxv]; exact hlow j hj
  have hsh : (BitVec.twoPow 32 l).toNat = 2^l := by
    rw [BitVec.toNat_twoPow]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hp2 (by norm_num))
  have key : x &&& (~~~x + 1#32) = BitVec.twoPow 32 l := bv_key x l hl32 hxl hxlow
  have key2 : x &&& (x - 1#32) = x ^^^ BitVec.twoPow 32 l := bv_key2 x l hl32 hxl hxlow
  have hnotv : (~~~h).val = 2^32 - 1 - h.val := by
    rw [← UScalar.bv_toNat, UScalar.bv_not, BitVec.toNat_not, UScalar.bv_toNat]; rfl
  have hhl : h.val < 2^32 := u32_val_lt h
  obtain ⟨u, hu, huv⟩ := ok_of_spec (U32.add_spec (x := ~~~h) (y := 1#u32) (by
    simp [U32.max]; scalar_tac))
  have hubv : u.bv = ~~~x + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [UScalar.bv_toNat, huv, BitVec.toNat_add, BitVec.toNat_not, hxv, hnotv]
    simp; omega
  have hyv : (h &&& u).val = 2^l := by
    rw [← UScalar.bv_toNat, UScalar.bv_and, hubv]
    show (x &&& (~~~x + 1#32)).toNat = _
    rw [key, hsh]
  obtain ⟨k, hk, hkv⟩ := ok_of_spec (U32.sub_spec (x := h &&& u) (y := 1#u32) (by simp [hyv]))
  obtain ⟨m, hm, hmv⟩ := ok_of_spec (U32.sub_spec (x := h) (y := 1#u32) (by simp; omega))
  have hmbv : m.bv = x - 1#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [UScalar.bv_toNat, hmv.1, BitVec.toNat_sub, hxv]; simp; omega
  refine ⟨u, k, m, hu, hk, hm, l, hl32, ?_, hl, hlow, ?_⟩
  · rw [hkv.1, hyv]; simp
  · rw [← UScalar.bv_toNat, UScalar.bv_and, hmbv]
    show (x &&& (x - 1#32)).toNat = _
    rw [key2, BitVec.toNat_xor, hsh, hxv]


theorem nat_lt_pairwise_filter_range (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter p

theorem filter_low (h : U32) (l : Nat) (hl32 : l < 32) (hl : h.val.testBit l = true)
    (hlow : ∀ j < l, h.val.testBit j = false) (h' : U32) (h'v : h'.val = h.val ^^^ 2^l) :
    (List.range 32).filter (fun j => h.val.testBit j) =
      l :: (List.range 32).filter (fun j => h'.val.testBit j) := by
  have ht : ∀ j, h'.val.testBit j = (h.val.testBit j && j ≠ l) := by
    intro j; rw [h'v, Nat.testBit_xor, Nat.testBit_two_pow]
    by_cases hj : j = l
    · subst hj; simp [hl]
    · have : ¬ l = j := fun e => hj e.symm
      simp [hj, this]
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact nat_lt_pairwise_filter_range 32 _
  · refine List.Pairwise.cons ?_ (nat_lt_pairwise_filter_range 32 _)
    intro j hj
    simp only [List.mem_filter, List.mem_range, ht] at hj
    have hj1 := hj.2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj1
    by_contra hc
    have : j < l := by omega
    rw [hlow j this] at hj1; simp at hj1
  · intro a
    simp only [List.mem_cons, List.mem_filter, List.mem_range, ht, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨ha, hb⟩
      by_cases hal : a = l
      · exact Or.inl hal
      · exact Or.inr ⟨ha, hb, hal⟩
    · rintro (rfl | ⟨ha, hb, _⟩)
      · exact ⟨hl32, hl⟩
      · exact ⟨ha, hb⟩

theorem blockElems_lowbit (h : U32) (hne : h ≠ 0#u32) :
    ∃ u k m, (~~~h + 1#u32 : Result U32) = ok u ∧ (h &&& u) - 1#u32 = ok k ∧ h - 1#u32 = ok m ∧
      ∀ off, blockElems h off = (off + popcount k) :: blockElems (h &&& m) off := by
  obtain ⟨u, k, m, hu, hk, hm, l, hl32, hkv, hl, hlow, hx⟩ := lowbit h hne
  refine ⟨u, k, m, hu, hk, hm, fun off => ?_⟩
  rw [popcount_of_val k l (by omega) hkv]
  unfold blockElems
  rw [filter_low h l hl32 hl hlow (h &&& m) hx]
  simp

theorem blockElems_zero (off : Nat) : blockElems 0#u32 off = [] := by
  unfold blockElems; simp

theorem bitAt_cons_lt (b : U32) (bs : List U32) (i : Nat) (hi : i < 32) :
    bitAt (b :: bs) i = b.val.testBit i := by
  unfold bitAt
  have h1 : i / 32 = 0 := Nat.div_eq_of_lt hi
  have h2 : i % 32 = i := Nat.mod_eq_of_lt hi
  simp [h1, h2]

theorem bitAt_cons_add (b : U32) (bs : List U32) (i : Nat) :
    bitAt (b :: bs) (32 + i) = bitAt bs i := by
  unfold bitAt
  have h1 : (32 + i) / 32 = i / 32 + 1 := by omega
  have h2 : (32 + i) % 32 = i % 32 := by omega
  simp [h1, h2]

theorem bitAt_nil (i : Nat) : bitAt [] i = false := by simp [bitAt]

theorem blocksElems_eq (bs : List U32) (off : Nat) :
    blocksElems bs off = ((List.range (32 * bs.length)).filter (fun i => bitAt bs i)).map (off + ·) := by
  induction bs generalizing off with
  | nil => simp [blocksElems]
  | cons b bs ih =>
    rw [blocksElems, ih]
    have : 32 * (b :: bs).length = 32 + 32 * bs.length := by simp; ring
    rw [this, List.range_add, List.filter_append, List.map_append]
    have e1 : blockElems b off = List.map (fun x => off + x)
        (List.filter (fun i => bitAt (b :: bs) i) (List.range 32)) := by
      unfold blockElems
      congr 1
    have e2 : List.map (fun x => off + 32 + x) (List.filter (fun i => bitAt bs i) (List.range (32 * bs.length))) =
        List.map (fun x => off + x)
          (List.filter (fun i => bitAt (b :: bs) i) (List.map (fun x => 32 + x) (List.range (32 * bs.length)))) := by
      rw [List.filter_map, List.map_map]
      have : ((fun i => bitAt (b :: bs) i) ∘ (32 + ·)) = (fun i => bitAt bs i) := by
        funext i; simp [bitAt_cons_add]
      rw [this]
      congr 1
      funext i; simp; omega
    rw [e1, e2]

theorem bitAt_lt (bs : List U32) (i : Nat) (h : bitAt bs i = true) : i < 32 * bs.length := by
  unfold bitAt at h
  split at h
  · rename_i b hb
    have := (List.getElem?_eq_some_iff.mp hb).1
    omega
  · simp at h

theorem enum_eq_blocksElems (st : List U32) (S : Finset Nat) (hS : ∀ i, i ∈ S ↔ bitAt st i = true) :
    enum S = blocksElems st 0 := by
  rw [blocksElems_eq]
  simp only [Nat.zero_add, List.map_id']
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · have h1 := Finset.pairwise_sort S (· ≤ ·)
    have h2 := Finset.sort_nodup S (· ≤ ·)
    unfold enum
    exact (h1.and h2).imp (fun ⟨a, b⟩ => lt_of_le_of_ne a b)
  · exact nat_lt_pairwise_filter_range _ _
  · intro a
    simp only [enum, Finset.mem_sort, List.mem_filter, List.mem_range, hS]
    constructor
    · intro h; exact ⟨bitAt_lt st a h, h⟩
    · intro h; exact h.2


open bit_set

theorem blocks_next (t : adapted.BlocksAdapted U32) (hwf : BlocksWF t) :
    ∃ t', adapted.BlocksAdapted.Insts.Bit_setAdaptedNextBlockAdapted.next_block t =
      ok ((blocksRem t).head?, t') ∧ BlocksWF t' ∧ blocksRem t' = (blocksRem t).tail ∧
      t'.storage = t.storage := by
  unfold adapted.BlocksAdapted.Insts.Bit_setAdaptedNextBlockAdapted.next_block
  unfold BlocksWF at hwf
  dsimp only
  by_cases hlt : t.pos < t.storage.len
  · simp only [hlt, if_true]
    have hlt' : t.pos.val < t.storage.length := by scalar_tac
    obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec t.storage t.pos hlt')
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (Usize.add_spec (x := t.pos) (y := 1#usize) (by
      have := t.storage.property; simp [Slice.length] at *; scalar_tac))
    refine ⟨{ t with pos := p }, ?_, ?_, ?_, rfl⟩
    · simp only [hx, hp, bind_ok]
      unfold blocksRem
      congr
      rw [hxv]
      simp [Slice.length] at hlt'
      rw [List.head?_drop, List.getElem?_eq_getElem hlt']
    · unfold BlocksWF; simp [Slice.length] at *; scalar_tac
    · unfold blocksRem; simp [hpv, List.tail_drop]
  · simp only [hlt, if_false]
    refine ⟨t, ?_, hwf, ?_, rfl⟩
    · have : t.storage.val.length ≤ t.pos.val := by simp [Slice.length] at *; scalar_tac
      unfold blocksRem; simp [List.drop_eq_nil_of_le this]
    · have : t.storage.val.length ≤ t.pos.val := by simp [Slice.length] at *; scalar_tac
      unfold blocksRem; simp [List.drop_eq_nil_of_le this]


theorem spec_of_eq {α : Type} {m : Result α} {v : α} {P : α → Prop} (h : m = ok v) (hp : P v) :
    m ⦃ P ⦄ := by rw [h]; exact (spec_ok v).mpr hp

/-- Abstract tail: `next_block` pops the head of `rem`, preserving `WF`. -/
def TailOK {T : Type} (inst : adapted.NextBlockAdapted T U32) (rem : T → List U32) (WF : T → Prop) :
    Prop :=
  ∀ t, WF t → ∃ t', inst.next_block t = ok ((rem t).head?, t') ∧ WF t' ∧ rem t' = (rem t).tail

theorem next_generic {T : Type} (inst : adapted.NextBlockAdapted T U32) (rem : T → List U32)
    (WF : T → Prop) (hT : TailOK inst rem WF) (I : bit_vec.BitBlock U32) (hL : LawfulU32 I)
    (it : adapted.BlockIterAdapted T U32) (r : List Nat) (hwf : WF it.tail)
    (hr : IterRepr rem it r) :
    ∃ o it', adapted.BlockIterAdapted.next_adapted inst I it = ok (o, it') ∧
      o.map (·.val) = r.head? ∧ WF it'.tail ∧ IterRepr rem it' r.tail ∧
      (rem it'.tail).length ≤ (rem it.tail).length := by
  have hloop := loop.spec_decr_nat (fun x : adapted.BlockIterAdapted T U32 => (rem x.tail).length)
    (fun x => WF x.tail ∧ IterRepr rem x r ∧ (rem x.tail).length ≤ (rem it.tail).length)
    (fun p : (Option Usize × U32 × Usize × T) => p.1.map (·.val) = r.head? ∧ WF p.2.2.2 ∧
      IterRepr rem { head := p.2.1, head_offset := p.2.2.1, tail := p.2.2.2 } r.tail ∧
      (rem p.2.2.2).length ≤ (rem it.tail).length)
    (fun self1 => adapted.BlockIterAdapted.next_adapted_loop.body inst I self1) it
    (by
      rintro x ⟨hwfx, hrx, hlx⟩
      obtain ⟨hreq, hbound, hmax⟩ := hrx
      unfold adapted.BlockIterAdapted.next_adapted_loop.body
      simp only [hL.zero, hL.eq, bind_ok]
      by_cases h0 : x.head = 0#u32
      · simp only [h0, decide_true, if_true]
        obtain ⟨t', hnext, hwf', hrem'⟩ := hT x.tail hwfx
        rw [hnext]; simp only [bind_ok]
        cases hrx : rem x.tail with
        | nil =>
          simp only [List.head?_nil]
          refine spec_of_eq rfl ?_
          dsimp only
          rw [hrx] at hreq hrem'
          rw [h0, blockElems_zero] at hreq
          simp [blocksElems] at hreq
          subst hreq
          refine ⟨rfl, hwf', ⟨?_, ?_, ?_⟩, ?_⟩
          · simp [hrem', blockElems_zero, blocksElems]
          · simp [hrem']; rw [hrx] at hbound; simpa using hbound
          · simp
          · simp [hrem']
        | cons w ws =>
          simp only [List.head?_cons]
          rw [hrx] at hreq hbound hrem'
          simp only [List.length_cons] at hbound
          rw [hL.bits]; simp only [bind_ok]
          obtain ⟨o', ho', ho'v⟩ := ok_of_spec (Usize.add_spec (x := x.head_offset) (y := 32#usize)
            (by simp; omega))
          rw [ho']
          simp only [bind_ok]
          refine spec_of_eq rfl ?_
          dsimp only
          refine ⟨⟨hwf', ⟨?_, ?_, hmax⟩, ?_⟩, ?_⟩
          · simp only [ho'v, hrem', List.tail_cons]
            rw [hreq, h0, blockElems_zero, blocksElems]; simp
          · simp only [ho'v, hrem', List.tail_cons]; simp at *; omega
          · rw [hrem']; rw [hrx] at hlx; simp at hlx ⊢; omega
          · simp [hrem', hrx]
      · simp only [h0, decide_false, if_false]
        obtain ⟨u, k, m, hu, hk, hm, hbe⟩ := blockElems_lowbit x.head h0
        obtain ⟨c, hc, hcv⟩ := hL.count_ones k
        have hmem : x.head_offset.val + popcount k ∈ r := by
          rw [hreq, hbe]; simp
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := x.head_offset) (y := c)
          (by rw [hcv]; exact Nat.le_of_lt (hmax _ hmem)))
        simp only [hL.not, hL.one, hL.add, hu, hL.and, hL.sub, hk, hm, hc, hi1, bind_ok]
        refine spec_of_eq rfl ?_
        dsimp only
        refine ⟨?_, hwfx, ⟨?_, hbound, ?_⟩, hlx⟩
        · simp [hreq, hbe, hi1v, hcv]
        · simp [hreq, hbe]
        · intro y hy; apply hmax; rw [hreq] at hy ⊢; rw [hbe] at hy ⊢
          exact List.mem_of_mem_tail hy)
    ⟨hwf, hr, le_refl _⟩
  obtain ⟨⟨p1, p2, p3, p4⟩, hp, hpost⟩ := ok_of_spec hloop
  refine ⟨p1, { head := p2, head_offset := p3, tail := p4 }, ?_, hpost⟩
  unfold adapted.BlockIterAdapted.next_adapted adapted.BlockIterAdapted.next_adapted_loop
  rw [hp]; simp only [bind_ok]; rfl

end BitSetProofs.It
