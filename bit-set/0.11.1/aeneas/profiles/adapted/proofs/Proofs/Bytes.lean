import Specs

/-!
# Proofs of `shrink_to_fit` and `from_bytes_general` (profile `adapted`)

Top-level theorems `BitSetProofs.<name>` prove `BitSetSpecs.<name>_spec`.
Helpers (including the bit-reversal loop) live in `BitSetProofs.Bytes`.
-/

open Aeneas Aeneas.Std Result WP
open BitSetModel

namespace BitSetProofs.Bytes
open bit_set

theorem ex_of_spec {α} {m : Result α} {p : α → Prop} (h : spec m p) : ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret r => exact ⟨r, rfl, (spec_ok r).mp h⟩
  | vis i k => exact absurd h (by cases i; simp [spec_vis] )
  | div => exact absurd h (by simp [spec_div])

theorem addU {ty} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z, x + y = ok z ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hp⟩ := ex_of_spec (UScalar.add_spec h); exact ⟨z, hz, hp⟩
theorem subU {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hp⟩ := ex_of_spec (UScalar.sub_spec h); exact ⟨z, hz, hp.1⟩
theorem mulU {ty} (x y : UScalar ty) (h : x.val * y.val ≤ UScalar.max ty) :
    ∃ z, x * y = ok z ∧ z.val = x.val * y.val := by
  obtain ⟨z, hz, hp⟩ := ex_of_spec (UScalar.mul_spec h); exact ⟨z, hz, hp⟩

theorem u32_eq_zero_iff (x : U32) : x = 0#u32 ↔ ∀ k < 32, x.val.testBit k = false := by
  constructor
  · rintro rfl k _; simp
  · intro h; apply UScalar.eq_of_val_eq; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 32
    · simp [h k hk]
    · have hx : x.val < 2 ^ k := lt_of_lt_of_le (b := 2 ^ 32) (by scalar_tac) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [Nat.testBit_eq_false_of_lt hx]

theorem shrink_loop (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (bv : bit_vec.BitVec U32) (i : Usize)
    (hi : i.val = bv.storage.val.length) (i1 : Usize) (h1 : i1.val ≤ i.val)
    (hz : ∀ k < i1.val, bv.storage.val[i.val - 1 - k]! = 0#u32) :
    adapted.shrink_to_fit_adapted_loop I bv i i1 ⦃ n => n.val ≤ i.val ∧
      (∀ k < n.val, bv.storage.val[i.val - 1 - k]! = 0#u32) ∧
      (n.val < i.val → bv.storage.val[i.val - 1 - n.val]! ≠ 0#u32) ⦄ := by
  unfold adapted.shrink_to_fit_adapted_loop
  apply loop.spec_decr_nat (fun j : Usize => i.val - j.val)
    (fun j : Usize => j.val ≤ i.val ∧ ∀ k < j.val, bv.storage.val[i.val - 1 - k]! = 0#u32)
  · rintro j ⟨hj, hjz⟩
    unfold adapted.shrink_to_fit_adapted_loop.body
    by_cases hlt : j < i
    · have hlt' : j.val < i.val := by scalar_tac
      obtain ⟨a, ha, hav⟩ := subU i 1#usize (by simp; omega)
      obtain ⟨b, hb, hbv⟩ := subU a j (by simp at hav; omega)
      have hbl : b.val < bv.storage.val.length := by simp at hav; omega
      have hix : Slice.index_usize (alloc.vec.Vec.deref bv.storage) b = ok bv.storage.val[b.val] := by
        simp [Slice.index_usize, alloc.vec.Vec.deref, List.getElem?_eq_getElem hbl]
      simp only [hlt, ite_true, bit_vec.BitVec.impl.storage, ha, hb, hix, hI.zero, hI.eq, bind_ok]
      have hbe : bv.storage.val[b.val] = bv.storage.val[i.val - 1 - j.val]! := by
        simp at hav; rw [getElem!_pos bv.storage.val (i.val - 1 - j.val) (by omega)]; congr 1; omega
      by_cases hzero : bv.storage.val[b.val] = 0#u32
      · obtain ⟨c, hc, hcv⟩ := addU j 1#usize (by scalar_tac)
        simp only [hzero, decide_true, ite_true, hc, bind_ok, spec_ok]
        refine ⟨⟨by simp at hcv; omega, ?_⟩, by simp at hcv; omega⟩
        intro k hk; simp at hcv
        by_cases hkj : k < j.val
        · exact hjz k hkj
        · have : k = j.val := by omega
          subst this; rw [← hbe]; exact hzero
      · simp only [hzero, decide_false, Bool.false_eq_true, ite_false, spec_ok]
        exact ⟨hj, hjz, fun _ => by rw [← hbe]; exact hzero⟩
    · simp only [hlt, ite_false, spec_ok]
      have : j.val = i.val := by scalar_tac
      exact ⟨hj, hjz, fun h => absurd h (by omega)⟩
  · exact ⟨h1, hz⟩

theorem bitAt_take (st : List U32) (t j : Nat) :
    bitAt (st.take t) j = (decide (j / 32 < t) && bitAt st j) := by
  unfold bitAt
  rw [List.getElem?_take]
  by_cases h : j / 32 < t <;> simp [h]

theorem mem_elems (s : set.BitSet U32) (i : Nat) :
    i ∈ elems s ↔ i < s.bit_vec.nbits.val ∧ bitAt s.bit_vec.storage.val i = true := by
  simp [elems, elemsBV]

theorem bitAt_block (st : List U32) (k b : Nat) (hk : k < st.length) (hb : b < 32) :
    bitAt st (32 * k + b) = st[k].val.testBit b := by
  unfold bitAt
  have h1 : (32 * k + b) / 32 = k := by omega
  have h2 : (32 * k + b) % 32 = b := by omega
  rw [h1, h2, List.getElem?_eq_getElem hk]

theorem shrink_main (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (s : set.BitSet U32) (hs : Valid s)
    (hmax : ∀ m ∈ elems s, m + 32 < Usize.max + 1) :
    ∃ s', adapted.shrink_to_fit_adapted I s = ok s' ∧ Valid s' ∧ elems s' = elems s ∧
      (elems s = ∅ → nbits s' = 0) ∧
      (∀ m, m ∈ elems s → (∀ x ∈ elems s, x ≤ m) → nbits s' = 32 * (m / 32 + 1)) ∧
      nblocks s' * 32 = nbits s' := by
  have hs' : Inv s.bit_vec := hs
  set st := s.bit_vec.storage.val with hst
  have hlenv : (Slice.len (alloc.vec.Vec.deref s.bit_vec.storage)).val = st.length := by
    simp [alloc.vec.Vec.deref, hst]
  obtain ⟨n, hn, hnle, hnz, hnnz⟩ := ex_of_spec (shrink_loop I hI s.bit_vec
    (Slice.len (alloc.vec.Vec.deref s.bit_vec.storage)) hlenv 0#usize (by simp) (by simp))
  rw [hlenv] at hnle hnz hnnz
  obtain ⟨t, ht, htv⟩ := subU (Slice.len (alloc.vec.Vec.deref s.bit_vec.storage)) n (by rw [hlenv]; exact hnle)
  rw [hlenv] at htv
  -- facts about the blocks
  have F1 : ∀ k, t.val ≤ k → k < st.length → st[k]! = 0#u32 := by
    intro k hk1 hk2
    have := hnz (st.length - 1 - k) (by omega)
    have e : st.length - 1 - (st.length - 1 - k) = k := by omega
    rwa [e] at this
  have F3 : ∀ j, bitAt st j = true → j < s.bit_vec.nbits.val ∧ j / 32 < t.val := by
    intro j hj
    refine ⟨?_, ?_⟩
    · by_contra hc; have := hs'.tail j (by omega); rw [this] at hj; exact absurd hj (by simp)
    · by_contra hc
      unfold bitAt at hj
      cases hget : st[j / 32]? with
      | none => rw [hget] at hj; exact absurd hj (by simp)
      | some b =>
        rw [hget] at hj
        have hl : j / 32 < st.length := (List.getElem?_eq_some_iff.mp hget).1
        have hb : st[j / 32] = b := (List.getElem?_eq_some_iff.mp hget).2
        have := F1 (j / 32) (by omega) hl
        rw [getElem!_pos st (j / 32) hl, hb] at this
        subst this; simp at hj
  -- a nonzero last kept block yields an element
  have F2 : 0 < t.val → ∃ j, j ∈ elems s ∧ j / 32 = t.val - 1 := by
    intro htp
    have hlt : n.val < st.length := by omega
    have hne := hnnz hlt
    have hidx : st.length - 1 - n.val = t.val - 1 := by omega
    rw [hidx] at hne
    have hl : t.val - 1 < st.length := by omega
    rw [getElem!_pos st (t.val - 1) hl] at hne
    obtain ⟨k, hk, hbit⟩ : ∃ k < 32, st[t.val - 1].val.testBit k = true := by
      by_contra hc; push_neg at hc
      exact hne ((u32_eq_zero_iff _).mpr (fun k hk => by simpa using hc k hk))
    refine ⟨32 * (t.val - 1) + k, ?_, by omega⟩
    have hb : bitAt st (32 * (t.val - 1) + k) = true := by rw [bitAt_block st _ k hl hk]; exact hbit
    exact (mem_elems s _).mpr ⟨(F3 _ hb).1, hb⟩
  have hmul : t.val * 32 ≤ UScalar.max .Usize := by
    by_cases htp : 0 < t.val
    · obtain ⟨j, hj, hjt⟩ := F2 htp
      have := hmax j hj
      rw [UScalar.max_USize_eq]; omega
    · have : t.val = 0 := by omega
      simp [this]
  obtain ⟨u, hu, huv⟩ := mulU t 32#usize (by simpa using hmul)
  -- the storage after truncation
  have htl : (st.take t.val).length ≤ Usize.max := by
    exact le_trans (List.length_take_le' _ _) (by rw [hst]; exact s.bit_vec.storage.property)
  let v1 : alloc.vec.Vec U32 := alloc.vec.Vec.from (st.take t.val) htl
  have hv1v : v1.val = st.take t.val := alloc.vec.Vec.from_val _ _
  refine ⟨{ bit_vec := { storage := v1, nbits := u } }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold adapted.shrink_to_fit_adapted
    simp only [bit_vec.BitVec.impl.storage, hn, ht, bit_vec.BitVec.storage_mut, bind_ok]
    simp only [hI.bits, hu, bit_vec.BitVec.set_len, bind_ok]
    by_cases hlt : t < s.bit_vec.storage.len
    · have hlt' : t.val < s.bit_vec.storage.length := by scalar_tac
      simp [hlt, alloc.vec.Vec.resize, hlt', hI.zero]
      apply alloc.vec.Vec.ext; rw [hv1v, alloc.vec.Vec.from_val]
      have h0 : t.val - s.bit_vec.storage.val.length = 0 := by simp at hlt'; omega
      simp [List.resize, hst, h0]
    · have hge : st.length ≤ t.val := by scalar_tac
      have hlt'' : ¬ t.val < s.bit_vec.storage.val.length := by scalar_tac
      simp [hlt'']
      apply alloc.vec.Vec.ext; rw [hv1v, List.take_of_length_le hge]
  · refine ⟨?_, ?_⟩
    · simp only [hv1v, List.length_take, huv]; simp; omega
    · intro j hj
      change u.val ≤ j at hj
      rw [hv1v, bitAt_take]
      have : ¬ j / 32 < t.val := by simp at huv; omega
      simp [this]
  · ext j; rw [mem_elems, mem_elems]
    show (j < u.val ∧ bitAt v1.val j = true) ↔ _
    rw [hv1v, bitAt_take]
    constructor
    · rintro ⟨_, h2⟩; rw [Bool.and_eq_true] at h2; exact ⟨(F3 j h2.2).1, h2.2⟩
    · rintro ⟨_, h2⟩; have := F3 j h2
      refine ⟨?_, Bool.and_eq_true _ _ ▸ ⟨decide_eq_true this.2, h2⟩⟩
      simp at huv; omega
  · intro hE
    show u.val = 0
    by_contra hc
    have htp : 0 < t.val := by simp at huv; omega
    obtain ⟨j, hj, _⟩ := F2 htp
    rw [hE] at hj; simp at hj
  · intro m hm hle
    show u.val = _
    have hmt := (F3 m ((mem_elems s m).mp hm).2).2
    obtain ⟨j, hj, hjt⟩ := F2 (by omega)
    have := hle j hj
    simp at huv
    have : t.val = m / 32 + 1 := by omega
    rw [huv, this]; ring
  · show v1.val.length * 32 = u.val
    simp [hv1v, huv]; omega

theorem testBit_uval {ty} (x : UScalar ty) (k : Nat) : x.val.testBit k = x.bv.getLsbD k := by
  show (x.bv.toNat).testBit k = x.bv.getLsbD k
  exact BitVec.testBit_toNat _

theorem shl_bits {ty ty'} (x : UScalar ty) (s : UScalar ty') (hs : s.val < ty.numBits) :
    ∃ z, x <<< s = ok z ∧ ∀ k, z.val.testBit k =
      (decide (k < ty.numBits) && decide (s.val ≤ k) && x.val.testBit (k - s.val)) := by
  refine ⟨⟨x.bv.shiftLeft s.val⟩, ?_, ?_⟩
  · show UScalar.shiftLeft_UScalar x s = _
    unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
    rw [if_pos hs]
  · intro k
    rw [testBit_uval, testBit_uval]
    show (x.bv <<< s.val).getLsbD k = _
    rw [BitVec.getLsbD_shiftLeft]
    by_cases h1 : k < ty.numBits <;> by_cases h2 : k < s.val <;> simp [h1, h2] <;> omega

theorem or_bits {ty} (x y : UScalar ty) (k : Nat) :
    (x ||| y).val.testBit k = (x.val.testBit k || y.val.testBit k) := by
  rw [UScalar.val_or, Nat.testBit_or]

theorem and_bits {ty} (x y : UScalar ty) (k : Nat) :
    (x &&& y).val.testBit k = (x.val.testBit k && y.val.testBit k) := by
  rw [UScalar.val_and, Nat.testBit_and]

theorem u8_testBit_ge (x : U8) (k : Nat) (hk : 8 ≤ k) : x.val.testBit k = false := by
  apply Nat.testBit_eq_false_of_lt
  exact lt_of_lt_of_le (b := 2 ^ 8) (by scalar_tac) (Nat.pow_le_pow_right (by norm_num) hk)

theorem u8_eq_zero_iff (x : U8) : x = 0#u8 ↔ ∀ k < 8, x.val.testBit k = false := by
  constructor
  · rintro rfl k _; simp
  · intro h; apply UScalar.eq_of_val_eq; apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 8
    · simp [h k hk]
    · simp [u8_testBit_ge x k (by omega)]

theorem testBit_one' (n : Nat) : Nat.testBit 1 n = decide (n = 0) := by
  cases n with
  | zero => rfl
  | succ n => simp [Nat.testBit_succ]

theorem one_shl_u8 (s : U32) (hs : s.val < 8) :
    ∃ z, 1#u8 <<< s = ok z ∧ ∀ k, z.val.testBit k = decide (k = s.val) := by
  obtain ⟨z, hz, hb⟩ := shl_bits (1#u8) s (by simpa using hs)
  refine ⟨z, hz, fun k => ?_⟩
  rw [hb]
  have h1 : (1#u8).val = 1 := by simp
  rw [h1, testBit_one']
  have h8 : UScalarTy.U8.numBits = 8 := rfl
  rw [h8]
  by_cases hk : k = s.val
  · subst hk; simp; omega
  · by_cases h2 : s.val ≤ k
    · have : k - s.val ≠ 0 := by omega
      simp [this, hk]
    · simp [h2, hk]

theorem reverse_loop (byte : U8) (r : U8) (i1 : U32) (hi : i1.val ≤ 8)
    (hr : ∀ j < 8, r.val.testBit j = (decide (7 - j < i1.val) && byte.val.testBit (7 - j))) :
    adapted.reverse_bits_adapted_loop byte r i1 ⦃ y => ∀ j < 8, y.val.testBit j = byte.val.testBit (7 - j) ⦄ := by
  unfold adapted.reverse_bits_adapted_loop
  apply loop.spec_decr_nat (fun p : U8 × U32 => 8 - p.2.val)
    (fun p : U8 × U32 => p.2.val ≤ 8 ∧
      ∀ j < 8, p.1.val.testBit j = (decide (7 - j < p.2.val) && byte.val.testBit (7 - j)))
  · rintro ⟨r, i⟩ ⟨hi, hr⟩
    unfold adapted.reverse_bits_adapted_loop.body
    by_cases hlt : i < 8#u32
    · have hlt' : i.val < 8 := by scalar_tac
      obtain ⟨f, hf, hfb⟩ := one_shl_u8 i hlt'
      obtain ⟨c, hc, hcv⟩ := addU i 1#u32 (by scalar_tac)
      obtain ⟨d, hd, hdv⟩ := subU 7#u32 i (by scalar_tac)
      have hdv' : d.val = 7 - i.val := by simpa using hdv
      have hcv' : c.val = i.val + 1 := by simpa using hcv
      obtain ⟨g, hg, hgb⟩ := one_shl_u8 d (by omega)
      have hbit : (byte &&& f != 0#u8) = byte.val.testBit i.val := by
        by_cases hb : byte.val.testBit i.val
        · have : byte &&& f ≠ 0#u8 := by
            intro h; have := (u8_eq_zero_iff _).mp h i.val hlt'
            rw [and_bits, hfb] at this; simp [hb] at this
          simp [this, hb]
        · have : byte &&& f = 0#u8 := by
            apply (u8_eq_zero_iff _).mpr; intro k hk; rw [and_bits, hfb]
            by_cases hki : k = i.val
            · subst hki; simp [hb]
            · simp [hki]
          simp [this, hb]
      simp only [hlt, ite_true, hf, lift, hd, hg, hc, bind_ok]
      rw [hbit]
      by_cases hb : byte.val.testBit i.val
      · simp only [hb, ite_true, bind_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj; rw [or_bits, hgb, hr j hj, hcv', hdv']
        by_cases hji : j = 7 - i.val
        · have h7 : 7 - (7 - i.val) = i.val := by omega
          simp [hji, h7, hb]
        · have h5 : (7 - j < i.val + 1) ↔ (7 - j < i.val) := by omega
          simp [h5, hji]
      · simp only [hb, Bool.false_eq_true, ite_false, bind_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro j hj; rw [hr j hj, hcv']
        by_cases hji : j = 7 - i.val
        · have : 7 - j = i.val := by omega
          simp [this, hb]
        · have h5 : (7 - j < i.val + 1) ↔ (7 - j < i.val) := by omega
          simp [h5]
    · have : i.val = 8 := by scalar_tac
      simp only [hlt, ite_false, spec_ok]
      intro j hj; rw [hr j hj]
      have : 7 - j < i.val := by omega
      simp [this]
  · exact ⟨hi, hr⟩

theorem reverse_bits_spec (byte : U8) :
    ∃ y, adapted.reverse_bits_adapted byte = ok y ∧ ∀ j < 8, y.val.testBit j = byte.val.testBit (7 - j) := by
  have := reverse_loop byte 0#u8 0#u32 (by simp) (by intro j _; simp)
  obtain ⟨y, hy, hp⟩ := ex_of_spec this
  exact ⟨y, by simpa [adapted.reverse_bits_adapted] using hy, hp⟩

/-- Bit `j` of the byte string, most significant bit of each byte first. -/
def byteBit (bytes : List U8) (j : Nat) : Bool :=
  match bytes[j / 8]? with
  | some b => b.val.testBit (7 - j % 8)
  | none => false

theorem u32_testBit_ge (x : U32) (k : Nat) (hk : 32 ≤ k) : x.val.testBit k = false := by
  apply Nat.testBit_eq_false_of_lt
  exact lt_of_lt_of_le (b := 2 ^ 32) (by scalar_tac) (Nat.pow_le_pow_right (by norm_num) hk)

/-- One accumulation step `acc |= from_byte(reverse_bits(b)) << (idx * 8)`. -/
theorem acc_step (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (bytes : List U8) (w idx : Nat)
    (hidx : idx < 4) (b : U8) (hq : bytes[4 * w + idx]? = some b) (acc : U32)
    (hacc : ∀ k, acc.val.testBit k = (decide (k < 8 * idx) && byteBit bytes (32 * w + k)))
    (i : Usize) (hi : i.val = idx) :
    ∃ acc' r t1 i7 t2, adapted.reverse_bits_adapted b = ok r ∧ I.from_byte r = ok t1 ∧
      i * 8#usize = ok i7 ∧ I.coreopsbitShlSelfUsizeSelfInst.shl t1 i7 = ok t2 ∧
      I.coreopsbitBitOrAssignInst.bitor_assign acc t2 = ok acc' ∧
      ∀ k, acc'.val.testBit k = (decide (k < 8 * (idx + 1)) && byteBit bytes (32 * w + k)) := by
  obtain ⟨r, hr, hrb⟩ := reverse_bits_spec b
  obtain ⟨t1, ht1, ht1v⟩ := hI.from_byte r
  obtain ⟨i7, hi7, hi7v⟩ := mulU i 8#usize (by scalar_tac)
  have hi7' : i7.val = 8 * idx := by simp at hi7v; omega
  obtain ⟨t2, ht2, ht2b⟩ := shl_bits t1 i7 (by simp [hi7']; show 8 * idx < 32; omega)
  refine ⟨acc ||| t2, r, t1, i7, t2, hr, ht1, hi7, by rw [hI.shl]; exact ht2, hI.or_assign _ _, ?_⟩
  intro k
  rw [or_bits, hacc, ht2b, hi7', ht1v]
  have h32 : UScalarTy.U32.numBits = 32 := rfl
  rw [h32]
  by_cases hk1 : k < 8 * idx
  · have : ¬ 8 * idx ≤ k := by omega
    have : k < 8 * (idx + 1) := by omega
    simp [hk1, *]
  · by_cases hk2 : k < 8 * (idx + 1)
    · have hk3 : k < 32 := by omega
      have hm : k - 8 * idx < 8 := by omega
      have hbyte : byteBit bytes (32 * w + k) = b.val.testBit (7 - (k - 8 * idx)) := by
        unfold byteBit
        have e1 : (32 * w + k) / 8 = 4 * w + idx := by omega
        have e2 : (32 * w + k) % 8 = k - 8 * idx := by omega
        rw [e1, e2, hq]
      simp [hk1, hk2, hk3, hbyte, hrb _ hm]; omega
    · have hm : ¬ (k - 8 * idx < 8) := by omega
      have : r.val.testBit (k - 8 * idx) = false := u8_testBit_ge r _ (by omega)
      simp [hk1, hk2, this]

theorem word_loop (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (four : Usize) (hfour : four.val = 4)
    (bytes : Slice U8) (w : Usize) (hw : 4 * w.val + 4 ≤ bytes.val.length) (acc : U32) (idx : Usize)
    (hidx : idx.val ≤ 4)
    (hacc : ∀ k, acc.val.testBit k = (decide (k < 8 * idx.val) && byteBit bytes.val (32 * w.val + k))) :
    adapted.from_bytes_general_bv_adapted_loop0_loop0 I four bytes w acc idx ⦃ r =>
      ∀ k, r.val.testBit k = (decide (k < 32) && byteBit bytes.val (32 * w.val + k)) ⦄ := by
  unfold adapted.from_bytes_general_bv_adapted_loop0_loop0
  apply loop.spec_decr_nat (fun p : U32 × Usize => 4 - p.2.val)
    (fun p : U32 × Usize => p.2.val ≤ 4 ∧
      ∀ k, p.1.val.testBit k = (decide (k < 8 * p.2.val) && byteBit bytes.val (32 * w.val + k)))
  · rintro ⟨acc, idx⟩ ⟨hidx, hacc⟩
    unfold adapted.from_bytes_general_bv_adapted_loop0_loop0.body
    by_cases hlt : idx < four
    · have hlt' : idx.val < 4 := by scalar_tac
      obtain ⟨a, ha, hav⟩ := mulU w four (by scalar_tac)
      obtain ⟨q, hq, hqv⟩ := addU a idx (by scalar_tac)
      have hqv' : q.val = 4 * w.val + idx.val := by rw [hqv, hav, hfour]; ring
      have hql : q.val < bytes.val.length := by omega
      have hix : Slice.index_usize bytes q = ok bytes.val[q.val] := by
        simp [Slice.index_usize, List.getElem?_eq_getElem hql]
      have hb : bytes.val[4 * w.val + idx.val]? = some bytes.val[q.val] := by
        rw [← hqv']; exact List.getElem?_eq_getElem hql
      obtain ⟨acc', r, t1, i7, t2, hr, ht1, hi7, ht2, hacc', hbits⟩ :=
        acc_step I hI bytes.val w.val idx.val hlt' _ hb acc hacc idx rfl
      obtain ⟨c, hc, hcv⟩ := addU idx 1#usize (by scalar_tac)
      simp only [hlt, ite_true, ha, hq, hix, hr, ht1, hi7, ht2, hacc', hc, bind_ok, spec_ok]
      have hcv' : c.val = idx.val + 1 := by simpa using hcv
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k; rw [hbits k, hcv']
    · have : idx.val = 4 := by scalar_tac
      simp only [hlt, ite_false, spec_ok]
      intro k; rw [hacc k, this]
  · exact ⟨hidx, hacc⟩

/-- Every block `w` holds bits `32w .. 32w+31` of the byte string. -/
def BlocksOK (bytes : List U8) (st : List U32) : Prop :=
  ∀ w < st.length, ∀ k, (st[w]!).val.testBit k = (decide (k < 32) && byteBit bytes (32 * w + k))

theorem blocksOK_push (bytes : List U8) (st : List U32) (x : U32) (h : BlocksOK bytes st)
    (hx : ∀ k, x.val.testBit k = (decide (k < 32) && byteBit bytes (32 * st.length + k))) :
    BlocksOK bytes (st ++ [x]) := by
  intro w hw k
  simp at hw
  by_cases hlt : w < st.length
  · rw [getElem!_pos (st ++ [x]) w (by simp; omega), List.getElem_append_left hlt,
      ← getElem!_pos st w hlt]
    exact h w hlt k
  · have : w = st.length := by omega
    subst this
    rw [getElem!_pos (st ++ [x]) st.length (by simp)]
    simp [hx]

theorem words_loop (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (four : Usize) (hfour : four.val = 4)
    (bytes : Slice U8) (bv : bit_vec.BitVec U32) (cw i2 : Usize) (hcw : 4 * cw.val ≤ bytes.val.length)
    (hi2 : i2.val ≤ cw.val) (hlen : bv.storage.val.length = i2.val) (hok : BlocksOK bytes.val bv.storage.val) :
    adapted.from_bytes_general_bv_adapted_loop0 I four bytes bv cw i2 ⦃ bv' =>
      bv'.nbits = bv.nbits ∧ bv'.storage.val.length = cw.val ∧ BlocksOK bytes.val bv'.storage.val ⦄ := by
  unfold adapted.from_bytes_general_bv_adapted_loop0
  apply loop.spec_decr_nat (fun p : bit_vec.BitVec U32 × Usize => cw.val - p.2.val)
    (fun p : bit_vec.BitVec U32 × Usize => p.2.val ≤ cw.val ∧ p.1.nbits = bv.nbits ∧
      p.1.storage.val.length = p.2.val ∧ BlocksOK bytes.val p.1.storage.val)
  · rintro ⟨b, i⟩ ⟨hi, hn, hl, hb⟩
    unfold adapted.from_bytes_general_bv_adapted_loop0.body
    by_cases hlt : i < cw
    · have hlt' : i.val < cw.val := by scalar_tac
      obtain ⟨t1, ht1, ht1b⟩ := ex_of_spec (word_loop I hI four hfour bytes i (by omega) 0#u32 0#usize
        (by simp) (by intro k; simp))
      have hpl : b.storage.val.length < Usize.max := by
        have := bytes.property; simp at this; scalar_tac
      obtain ⟨v1, hv1, hv1v⟩ := ex_of_spec (alloc.vec.Vec.push_spec b.storage t1 hpl)
      obtain ⟨c, hc, hcv⟩ := addU i 1#usize (by scalar_tac)
      simp only [hlt, ite_true, hI.zero, ht1, bit_vec.BitVec.storage_mut, bind_ok]
      simp [hv1]
      simp only [hc, bind_ok, spec_ok]
      have hcv' : c.val = i.val + 1 := by simpa using hcv
      refine ⟨by omega, hn, by simp [hv1v, hl, hcv'], ?_, by omega⟩
      show BlocksOK bytes.val v1.val
      rw [hv1v]; apply blocksOK_push _ _ _ hb; rw [hl]; exact ht1b
    · have : i.val = cw.val := by scalar_tac
      simp only [hlt, ite_false, spec_ok]
      exact ⟨hn, by rw [hl, this], hb⟩
  · exact ⟨hi2, rfl, hlen, hok⟩

theorem tail_loop (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (bytes : Slice U8) (cw : Nat)
    (s : Slice U8) (hs : s.val = bytes.val.drop (4 * cw)) (hlen : bytes.val.length = 4 * cw + s.val.length)
    (hsl : s.val.length < 4) (acc : U32) (i : Usize) (hi : i.val ≤ s.val.length)
    (hacc : ∀ k, acc.val.testBit k = (decide (k < 8 * i.val) && byteBit bytes.val (32 * cw + k))) :
    adapted.from_bytes_general_bv_adapted_loop1 I acc s i ⦃ r =>
      ∀ k, r.val.testBit k = (decide (k < 32) && byteBit bytes.val (32 * cw + k)) ⦄ := by
  unfold adapted.from_bytes_general_bv_adapted_loop1
  apply loop.spec_decr_nat (fun p : U32 × Usize => s.val.length - p.2.val)
    (fun p : U32 × Usize => p.2.val ≤ s.val.length ∧
      ∀ k, p.1.val.testBit k = (decide (k < 8 * p.2.val) && byteBit bytes.val (32 * cw + k)))
  · rintro ⟨acc, i⟩ ⟨hi, hacc⟩
    unfold adapted.from_bytes_general_bv_adapted_loop1.body
    by_cases hlt : i < Slice.len s
    · have hlt' : i.val < s.val.length := by
        have h : i.val < (Slice.len s).val := hlt
        simpa using h
      obtain ⟨x, hix, hxv⟩ := ex_of_spec (Slice.index_usize_spec s i hlt')
      have hb : bytes.val[4 * cw + i.val]? = some x := by
        have h1 : bytes.val[4 * cw + i.val]? = s.val[i.val]? := by rw [hs, List.getElem?_drop]
        rw [h1, List.getElem?_eq_getElem hlt', hxv]
      obtain ⟨acc', r, t1, i7, t2, hr, ht1, hi7, ht2, hacc', hbits⟩ :=
        acc_step I hI bytes.val cw i.val (by omega) _ hb acc hacc i rfl
      obtain ⟨c, hc, hcv⟩ := addU i 1#usize (by
        rw [UScalar.max_USize_eq]; have := s.property; simp; omega)
      simp only [hlt, ite_true, hix, hr, ht1, hi7, ht2, hacc', hc, bind_ok, spec_ok]
      have hcv' : c.val = i.val + 1 := by simpa using hcv
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro k; rw [hbits k, hcv']
    · have hi' : i.val ≤ s.val.length := hi
      have he : i.val = s.val.length := by
        have h : ¬ i.val < (Slice.len s).val := hlt
        simp at h; omega
      simp only [hlt, ite_false, spec_ok]
      intro k; rw [hacc k, he]
      by_cases hk : k < 8 * s.val.length
      · have : k < 32 := by omega
        rw [decide_eq_true hk, decide_eq_true this]
      · have hnone : byteBit bytes.val (32 * cw + k) = false := by
          unfold byteBit
          rw [List.getElem?_eq_none (by omega)]
        rw [decide_eq_false hk, hnone, Bool.false_and, Bool.and_false]
  · exact ⟨hi, hacc⟩

theorem div_by (i d : Usize) (hd : d.val ≠ 0) : ∃ z : Usize, i / d = ok z ∧ z.val = i.val / d.val := by
  have := UScalar.div_spec i (y := d) hd
  simpa using this

theorem rem_by (i d : Usize) (hd : d.val ≠ 0) : ∃ z : Usize, i % d = ok z ∧ z.val = i.val % d.val := by
  obtain ⟨z, hz, hp⟩ := ex_of_spec (UScalar.rem_spec i (y := d) hd)
  exact ⟨z, hz, by simpa using hp⟩

theorem bfb_eq (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (k : Usize) :
    ∃ n : Usize, bit_vec.blocks_for_bits I k = ok n ∧ n.val = (k.val + 31) / 32 := by
  obtain ⟨r, hr, hrv⟩ := rem_by k 32#usize (by simp)
  obtain ⟨q, hq, hqv⟩ := div_by k 32#usize (by simp)
  simp at hrv hqv
  unfold bit_vec.blocks_for_bits
  simp only [hI.bits, hr, hq, bind_ok]
  by_cases h0 : r = 0#usize
  · have : r.val = 0 := by simp [h0]
    simp only [h0, ite_true]; refine ⟨q, rfl, ?_⟩ <;> omega
  · have : r.val ≠ 0 := fun e => h0 (by scalar_tac)
    obtain ⟨z, hz, hzv⟩ := addU q 1#usize (by scalar_tac)
    simp only [h0, ite_false, hz]; refine ⟨z, rfl, ?_⟩; simp at hzv; omega

theorem bitAt_of_blocksOK (bytes : List U8) (st : List U32) (h : BlocksOK bytes st)
    (hl : bytes.length ≤ 4 * st.length) (j : Nat) : bitAt st j = byteBit bytes j := by
  unfold bitAt
  cases hg : st[j / 32]? with
  | some b =>
    have hlt : j / 32 < st.length := (List.getElem?_eq_some_iff.mp hg).1
    have hb : st[j / 32] = b := (List.getElem?_eq_some_iff.mp hg).2
    have := h (j / 32) hlt (j % 32)
    rw [getElem!_pos st _ hlt, hb] at this
    simp only
    rw [this]
    have e : 32 * (j / 32) + j % 32 = j := by omega
    rw [e]; simp; omega
  | none =>
    have hge : st.length ≤ j / 32 := List.getElem?_eq_none_iff.mp hg
    simp only
    unfold byteBit
    rw [List.getElem?_eq_none (by omega)]

theorem byteBit_iff (bytes : List U8) (i : Nat) :
    byteBit bytes i = true ↔ ∃ b, bytes[i / 8]? = some b ∧ b.val.testBit (7 - i % 8) = true := by
  unfold byteBit
  cases h : bytes[i / 8]? <;> simp

theorem from_bytes_main (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (bytes : Slice U8)
    (hb : 8 * bytes.val.length ≤ Usize.max) :
    ∃ s, adapted.from_bytes_general_adapted I bytes = ok s ∧ Valid s ∧
      nbits s = 8 * bytes.val.length ∧ nblocks s = (8 * bytes.val.length + 31) / 32 ∧
      ∀ i, i ∈ elems s ↔ (i < 8 * bytes.val.length ∧
        ∃ b, bytes.val[i / 8]? = some b ∧ b.val.testBit (7 - i % 8) = true) := by
  have hlen : (Slice.len bytes).val = bytes.val.length := by simp
  -- checked_mul
  have hcm := Usize.checked_mul_bv_spec (Slice.len bytes) 8#usize
  obtain ⟨z, hz, hzv⟩ : ∃ z, Usize.checked_mul (Slice.len bytes) 8#usize = some z ∧ z.val = 8 * bytes.val.length := by
    revert hcm
    cases h : Usize.checked_mul (Slice.len bytes) 8#usize with
    | none => intro hc; simp [hlen] at hc; omega
    | some z => intro hc; exact ⟨z, rfl, by simp [hlen] at hc; omega⟩
  obtain ⟨nb, hnb, hnbv⟩ := bfb_eq I hI z
  obtain ⟨cw, hcw, hcwv⟩ := div_by (Slice.len bytes) 4#usize (by simp)
  obtain ⟨ex, hex, hexv⟩ := rem_by (Slice.len bytes) 4#usize (by simp)
  simp [hlen] at hcwv hexv
  have hcw4 : 4 * cw.val ≤ bytes.val.length := by omega
  obtain ⟨bv2, hbv2, hn2, hl2, hok2⟩ := ex_of_spec (words_loop I hI 4#usize (by simp) bytes
    { storage := alloc.vec.Vec.with_capacity U32 nb, nbits := z } cw 0#usize hcw4 (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) (by intro w hw; simp [alloc.vec.Vec.with_capacity] at hw))
  -- the final storage
  obtain ⟨bvF, hF, hnF, hlF, hokF⟩ : ∃ bvF : bit_vec.BitVec U32,
      adapted.from_bytes_general_bv_adapted I bytes = ok bvF ∧ bvF.nbits = z ∧
      bvF.storage.val.length = (8 * bytes.val.length + 31) / 32 ∧ BlocksOK bytes.val bvF.storage.val := by
    by_cases hpos : ex > 0#usize
    · have hex' : 0 < ex.val := by
        have h : (0#usize).val < ex.val := hpos
        simpa using h
      obtain ⟨i7, hi7, hi7v⟩ := mulU cw 4#usize (by
        rw [UScalar.max_USize_eq]; have := bytes.property; simp; omega)
      have hi7v' : i7.val = 4 * cw.val := by simp at hi7v; omega
      have hidx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) bytes
          { start := i7 } = ok (bytes.drop i7) := by
        simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index]; omega
      obtain ⟨t1, ht1, ht1b⟩ := ex_of_spec (tail_loop I hI bytes cw.val (bytes.drop i7)
        (by simp [hi7v']) (by simp [hi7v']; omega) (by simp [hi7v']; omega) 0#u32 0#usize (by simp)
        (by intro k; simp))
      have hpl : bv2.storage.val.length < Usize.max := by
        rw [hl2]; have := bytes.property; omega
      obtain ⟨v1, hv1, hv1v⟩ := ex_of_spec (alloc.vec.Vec.push_spec bv2.storage t1 hpl)
      refine ⟨{ bv2 with storage := v1 }, ?_, by simp [hn2], ?_, ?_⟩
      · unfold adapted.from_bytes_general_bv_adapted
        simp only [lift, hz, bind_ok, core.option.Option.expect, Result.ofOption]
        simp only [bit_vec.BitVec.with_capacity_general, hnb, bind_ok, hI.bytes, hcw, hex,
          bit_vec.BitVec.set_len, hbv2, hpos, ite_true, hI.zero, hi7, hidx, ht1,
          bit_vec.BitVec.storage_mut]
        simp [hv1]
      · simp [hv1v, hl2]; omega
      · show BlocksOK bytes.val v1.val
        rw [hv1v]; apply blocksOK_push _ _ _ hok2; rw [hl2]; exact ht1b
    · have hex0 : ex.val = 0 := by
        have h : ¬ (0#usize).val < ex.val := hpos
        simp at h; omega
      refine ⟨bv2, ?_, by simp [hn2], by rw [hl2]; omega, hok2⟩
      unfold adapted.from_bytes_general_bv_adapted
      simp only [lift, hz, bind_ok, core.option.Option.expect, Result.ofOption]
      simp only [bit_vec.BitVec.with_capacity_general, hnb, bind_ok, hI.bytes, hcw, hex,
        bit_vec.BitVec.set_len, hbv2, hpos, ite_false]
  have hbits := bitAt_of_blocksOK bytes.val bvF.storage.val hokF (by rw [hlF]; omega)
  refine ⟨{ bit_vec := bvF }, by simp [adapted.from_bytes_general_adapted, hF], ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · show bvF.storage.val.length = (bvF.nbits.val + 31) / 32
      rw [hlF, hnF, hzv]
    · intro j hj
      change bvF.nbits.val ≤ j at hj
      show bitAt bvF.storage.val j = false
      rw [hbits]; rw [hnF, hzv] at hj
      unfold byteBit; rw [List.getElem?_eq_none (by omega)]
  · show bvF.nbits.val = _; rw [hnF, hzv]
  · show bvF.storage.val.length = _; rw [hlF]
  · intro i; rw [mem_elems]
    show (i < bvF.nbits.val ∧ bitAt bvF.storage.val i = true) ↔ _
    rw [hbits, hnF, hzv, byteBit_iff]

theorem from_bytes_overflow (I : bit_vec.BitBlock U32) (bytes : Slice U8)
    (hb : ¬ (8 * bytes.val.length ≤ Usize.max)) :
    ∃ e, adapted.from_bytes_general_adapted I bytes = fail e := by
  have hlen : (Slice.len bytes).val = bytes.val.length := by simp
  have hcm := Usize.checked_mul_bv_spec (Slice.len bytes) 8#usize
  have hnone : Usize.checked_mul (Slice.len bytes) 8#usize = none := by
    revert hcm
    cases h : Usize.checked_mul (Slice.len bytes) 8#usize with
    | none => intro _; rfl
    | some z => intro hc; simp [hlen] at hc; omega
  refine ⟨.panic, ?_⟩
  unfold adapted.from_bytes_general_adapted adapted.from_bytes_general_bv_adapted
  simp [lift, hnone, core.option.Option.expect, Result.ofOption]

end BitSetProofs.Bytes

namespace BitSetProofs
open BitSetProofs.Bytes

theorem shrink_to_fit : BitSetSpecs.shrink_to_fit_spec :=
  fun I hI s hs hmax => shrink_main I hI s hs hmax

theorem from_bytes_general : BitSetSpecs.from_bytes_general_spec :=
  fun I hI bytes hb => from_bytes_main I hI bytes hb

theorem from_bytes_general_overflow : BitSetSpecs.from_bytes_general_overflow_spec :=
  fun I _ bytes hb => from_bytes_overflow I bytes hb

end BitSetProofs
