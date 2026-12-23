import Proofs.Push

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u v
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

/-- Proof-side: sequential `set` calls at the given indices. -/
def setSeq (inst : BitBlock B) : BitVec B → List Usize → List Bool → Result (BitVec B)
  | bv, i :: is, b :: bs => do
    let bv1 ← adapted.BitVec.set_adapted inst bv i b
    setSeq inst bv1 is bs
  | bv, _, _ => ok bv

theorem threadCalls_length {F : Type v} (fm : core.ops.function.FnMut F Usize Bool) :
    ∀ (idx : List Usize) (f : F) (bs : List Bool) (f' : F),
      threadCalls fm idx f = ok (bs, f') → bs.length = idx.length := by
  intro idx
  induction idx with
  | nil => intro f bs f' h; simp [threadCalls] at h; simp [← h.1]
  | cons i is ih =>
    intro f bs f' h
    simp only [threadCalls] at h
    obtain ⟨⟨b, f1⟩, _, h2⟩ := bind_eq_ok_inv _ _ _ h
    obtain ⟨⟨bs1, f2⟩, h3, h4⟩ := bind_eq_ok_inv _ _ _ h2
    have := ih f1 bs1 f2 h3
    simp at h4
    rw [← h4.1]; simp [this]

theorem setSeq_spec :
    ∀ (idx : List Usize) (k : Nat) (bv : BitVec B) (bs : List Bool),
      Valid L bv → idx.map (fun i => i.val) = List.range' k idx.length →
      k + idx.length = bv.nbits.val → bs.length = idx.length →
      setSeq inst bv idx bs ⦃ bv' => Valid L bv' ∧ bv'.nbits = bv.nbits ∧
        model L bv' = (model L bv).take k ++ bs ⦄ := by
  intro idx
  induction idx with
  | nil =>
    intro k bv bs hv _ hk hbs
    have : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using hbs)
    subst this
    simp [setSeq] at *
    refine ⟨hv, ?_⟩
    omega
  | cons i is ih =>
    intro k bv bs hv hidx hk hbs
    obtain ⟨b, bs, rfl⟩ : ∃ b bs', bs = b :: bs' := by
      cases bs with
      | nil => simp at hbs
      | cons b bs' => exact ⟨b, bs', rfl⟩
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at hidx
    simp only [setSeq]
    have hi : i.val < bv.nbits.val := by simp at hk; omega
    apply spec_bind (set_adapted_spec L bv i b hv hi)
    rintro bv1 ⟨hv1, hm1⟩
    have hn1 : bv1.nbits = bv.nbits := by
      have := congrArg List.length hm1; simp at this
      exact UScalar.eq_of_val_eq (by simpa using this)
    apply spec_mono (ih (k + 1) bv1 bs hv1 hidx.2 (by rw [hn1]; simp at hk; omega) (by simpa using hbs))
    rintro bv' ⟨hv', hn', hm'⟩
    refine ⟨hv', by rw [hn', hn1], ?_⟩
    rw [hm', hm1, hidx.1]
    have hlen : k < (model L bv).length := by simp; simp at hk; omega
    rw [List.take_add_one, List.take_set_of_le (le_refl _), List.getElem?_set_self hlen]
    simp

theorem from_fn_loop_unfold {F : Type v} (fm : core.ops.function.FnMut F Usize Bool)
    (r : core.ops.range.Range Usize) (f : F) (bv : BitVec B) :
    adapted.BitVec.from_fn_general_adapted_loop inst fm r f bv =
      Std.bind (adapted.BitVec.from_fn_general_adapted_loop.body inst fm r f bv) (fun res =>
        match res with
        | ControlFlow.cont (r', f', bv') => adapted.BitVec.from_fn_general_adapted_loop inst fm r' f' bv'
        | ControlFlow.done y => ok y) := by
  unfold adapted.BitVec.from_fn_general_adapted_loop
  rw [loop]
  congr 1
  funext res
  cases res with
  | cont x => obtain ⟨a, b, c⟩ := x; rfl
  | done y => rfl

theorem range_next_some (r : core.ops.range.Range Usize) (h : r.start.val < r.end.val) :
    ∃ r' : core.ops.range.Range Usize, r'.start.val = r.start.val + 1 ∧ r'.end = r.end ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize r = ok (some r.start, r') := by
  obtain ⟨⟨o, r'⟩, heq, post⟩ := spec_iff_exists.1 (core.iter.range.IteratorRange.next_Usize_some_spec r h)
  simp only [uncurry'_pair] at post
  obtain ⟨ho, h1, h2⟩ := post
  exact ⟨r', h1, h2, by rw [heq, ho]⟩

theorem range_next_none (r : core.ops.range.Range Usize) (h : ¬ r.start.val < r.end.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize r = ok (none, r) := by
  obtain ⟨⟨o, r'⟩, heq, post⟩ := spec_iff_exists.1
    (core.iter.range.IteratorRange.next_Usize_none_spec r (by omega))
  simp only [uncurry'_pair] at post
  rw [heq, post.1, post.2]

theorem from_fn_loop_eq {F : Type v} (fm : core.ops.function.FnMut F Usize Bool) :
    ∀ (n : Nat) (r : core.ops.range.Range Usize) (f : F) (bv : BitVec B) (idxs : List Usize),
      r.end.val - r.start.val = n → Valid L bv → bv.nbits = r.end →
      idxs.map (fun i => i.val) = List.range' r.start.val n →
      adapted.BitVec.from_fn_general_adapted_loop inst fm r f bv =
        Std.bind (threadCalls fm idxs f) (fun p => setSeq inst bv idxs p.1) := by
  intro n
  induction n with
  | zero =>
    intro r f bv idxs hn hv hb hidx
    have : idxs = [] := by simpa using hidx
    subst this
    rw [from_fn_loop_unfold]
    unfold adapted.BitVec.from_fn_general_adapted_loop.body
    rw [range_next_none r (by omega)]
    simp [threadCalls, setSeq]
  | succ n ih =>
    intro r f bv idxs hn hv hb hidx
    obtain ⟨i, is, rfl⟩ : ∃ i is, idxs = i :: is := by
      cases idxs with
      | nil => simp at hidx
      | cons i is => exact ⟨i, is, rfl⟩
    simp only [List.map_cons, List.range'_succ, List.cons.injEq] at hidx
    have hlt : r.start.val < r.end.val := by omega
    have hir : i = r.start := UScalar.eq_of_val_eq hidx.1
    subst hir
    obtain ⟨r', hr1, hr2, hnext⟩ := range_next_some r hlt
    have hi : r.start.val < bv.nbits.val := by rw [hb]; exact hlt
    have hset : ∀ b, ∃ bv1, adapted.BitVec.set_adapted inst bv r.start b = ok bv1 ∧ Valid L bv1 ∧ bv1.nbits = bv.nbits := by
      intro b
      obtain ⟨bv1, h1, h2, h3⟩ := spec_iff_exists.1 (set_adapted_spec L bv r.start b hv hi)
      refine ⟨bv1, h1, h2, ?_⟩
      have := congrArg List.length h3; simp at this
      exact UScalar.eq_of_val_eq (by simpa using this)
    choose sv hsv using hset
    rw [from_fn_loop_unfold]
    unfold adapted.BitVec.from_fn_general_adapted_loop.body
    rw [hnext]
    simp [threadCalls, (fun b => (hsv b).1)]
    congr 1
    funext p
    obtain ⟨b, f1⟩ := p
    simp
    rw [ih r' f1 (sv b) is (by rw [hr1, hr2]; omega) (hsv b).2.1 (by rw [(hsv b).2.2, hb, hr2])
      (by rw [hr1]; exact hidx.2)]
    congr 1
    funext q
    obtain ⟨bs, f2⟩ := q
    simp [setSeq, (hsv b).1]

theorem from_fn_eq {F : Type v} (fm : core.ops.function.FnMut F Usize Bool)
    (len : Usize) (f : F) (idx : List Usize) (hidx : idx.map (fun i => i.val) = List.range len.val) :
    ∃ bv0, Valid L bv0 ∧ bv0.nbits = len ∧ model L bv0 = List.replicate len.val false ∧
      adapted.BitVec.from_fn_general_adapted inst fm len f =
        Std.bind (threadCalls fm idx f) (fun p => setSeq inst bv0 idx p.1) := by
  obtain ⟨bv0, h0, hv0, hm0⟩ := spec_iff_exists.1 (from_elem_general_spec L len false)
  have hn0 : bv0.nbits = len := by
    have := congrArg List.length hm0; simp at this
    exact UScalar.eq_of_val_eq this
  refine ⟨bv0, hv0, hn0, hm0, ?_⟩
  unfold adapted.BitVec.from_fn_general_adapted
  rw [h0, bind_ok]
  apply from_fn_loop_eq L fm len.val _ f bv0 idx (by simp) hv0 hn0
  simpa [List.range_eq_range'] using hidx

end

open bit_vec.Spec in
theorem from_fn_general_adapted_contract_holds : from_fn_general_adapted_contract.{u, v} := by
  intro B inst L F fm len f idx hidx
  obtain ⟨bv0, hv0, hn0, hm0, heq⟩ := from_fn_eq L fm len f idx hidx
  have hlen : idx.length = len.val := by
    have := congrArg List.length hidx; simpa using this
  refine ⟨?_, ?_, ?_⟩
  · intro bs f' h
    rw [heq, h, bind_ok]
    have hbs := threadCalls_length fm idx f bs f' h
    obtain ⟨v, hv, hvv, _, hvm⟩ := spec_iff_exists.1
      (setSeq_spec L idx 0 bv0 bs hv0 (by rw [hlen]; simpa [List.range_eq_range'] using hidx)
        (by rw [hn0]; simpa using hlen) hbs)
    exact ⟨v, hv, hvv, by rw [hvm]; simp⟩
  · intro e h
    rw [heq, h, bind_fail]
  · intro h
    rw [heq, h, bind_div]

end bit_vec.Proofs
