import Scan
open Aeneas Aeneas.Std Result WP
open BitSetModel bit_set
namespace Shrink

-- Arithmetic and representation lemmas from adapted Proofs/Bytes.lean.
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

theorem shrink_to_fit (I : bit_vec.BitBlock U32) (hI : LawfulU32 I) (s : set.BitSet U32) (hs : Valid s)
    (hmax : ∀ m ∈ elems s, m + 32 < Usize.max + 1) :
    ∃ s', set.BitSet.shrink_to_fit I s = ok s' ∧ Valid s' ∧ elems s' = elems s ∧
      (elems s = ∅ → nbits s' = 0) ∧
      (∀ m, m ∈ elems s → (∀ x ∈ elems s, x ≤ m) → nbits s' = 32 * (m / 32 + 1)) ∧
      nblocks s' * 32 = nbits s' ∧
      s'.bit_vec.storage.val = s.bit_vec.storage.val.take (nblocks s') ∧
      (∀ k, nblocks s' ≤ k → k < nblocks s → s.bit_vec.storage.val[k]! = 0#u32) ∧
      (0 < nblocks s' → s.bit_vec.storage.val[nblocks s' - 1]! ≠ 0#u32) := by
  have hs' : Inv s.bit_vec := hs
  set st := s.bit_vec.storage.val with hst
  have hlenv : (Slice.len (alloc.vec.Vec.deref s.bit_vec.storage)).val = st.length := by
    simp [alloc.vec.Vec.deref, hst]
  obtain ⟨n, hn, hnle, hnz, hnnz⟩ := scan I hI (alloc.vec.Vec.deref s.bit_vec.storage)
    st.reverse (by simp [alloc.vec.Vec.deref, hst])
  rw [List.length_reverse] at hnle hnnz
  have rev (i : Nat) (hi : i < st.length) : st.reverse[i]! = st[st.length - 1 - i]! := by
    rw [getElem!_pos _ _ (by simpa using hi), List.getElem_reverse,
      getElem!_pos _ _ (by omega)]
  obtain ⟨t, ht, htv⟩ := subU (Slice.len (alloc.vec.Vec.deref s.bit_vec.storage)) n (by rw [hlenv]; exact hnle)
  rw [hlenv] at htv
  -- facts about the blocks
  have F1 : ∀ k, t.val ≤ k → k < st.length → st[k]! = 0#u32 := by
    intro k hk1 hk2
    have := hnz (st.length - 1 - k) (by omega)
    rw [rev _ (by omega)] at this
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
    rw [rev _ hlt, hidx] at hne
    have hl : t.val - 1 < st.length := by omega
    rw [getElem!_pos st (t.val - 1) hl] at hne
    obtain ⟨k, hk, hbit⟩ : ∃ k < 32, st[t.val - 1].val.testBit k = true := by
      by_contra hc; push Not at hc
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
  have hvlen : v1.val.length = t.val := by rw [hv1v, List.length_take, Nat.min_eq_left (by omega)]
  refine ⟨{ bit_vec := { storage := v1, nbits := u } }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold set.BitSet.shrink_to_fit
    unfold countFrom at hn
    simp only [bit_vec.BitVec.impl.storage, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default,
      bit_set.core.iter.traits.iterator.Iterator.take_while.default, bind_ok,
      hn, ht, bit_vec.BitVec.storage_mut, Aeneas.Std.uncurry, bit_set.alloc.vec.Vec.truncate,
      hI.bits, hu, bit_vec.BitVec.set_len, bit_vec.BitVec.shrink_to_fit,
      bit_set.alloc.vec.Vec.shrink_to_fit]
    rfl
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

  · change v1.val = st.take v1.val.length
    rw [hvlen, hv1v]
  · change ∀ k, v1.val.length ≤ k → k < st.length → st[k]! = 0#u32
    rw [hvlen]; exact F1
  · change 0 < v1.val.length → st[v1.val.length - 1]! ≠ 0#u32
    rw [hvlen]
    intro hpos
    have hlt : n.val < st.length := by omega
    have hne := hnnz hlt
    rw [rev _ hlt, Nat.sub_right_comm, ← htv] at hne
    exact hne
end Shrink
