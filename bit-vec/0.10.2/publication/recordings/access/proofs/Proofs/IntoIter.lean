import Proofs.Push

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem into_iter_eq (v : BitVec B) :
    BitVec.Insts.CoreIterTraitsCollectIntoIteratorBoolIntoIter.into_iter inst v =
      ok { bit_vec := v, range := { start := 0#usize, «end» := v.nbits } } := rfl

theorem get_unwrap (v : BitVec B) (hv : Valid L v) (i : Usize) (hi : i.val < v.nbits.val) :
    (do let o ← BitVec.get inst v i; core.option.Option.unwrap o) =
      ok ((model L v)[i.val]'(by simpa using hi)) := by
  have hl : i.val < (model L v).length := by simpa using hi
  rw [get_ok L v i hv, List.getElem?_eq_getElem hl]
  simp [core.option.Option.unwrap, Result.ofOption]

theorem next_closure_eq (v : BitVec B) (hv : Valid L v) (i : Usize) (hi : i.val < v.nbits.val) :
    IteratorIntoIterBool.next.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once inst v i =
      ok ((model L v)[i.val]'(by simpa using hi)) := by
  unfold IteratorIntoIterBool.next.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
  exact get_unwrap L v hv i hi

theorem next_back_closure_eq (v : BitVec B) (hv : Valid L v) (i : Usize) (hi : i.val < v.nbits.val) :
    DoubleEndedIteratorIntoIterBool.next_back.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once inst v i =
      ok ((model L v)[i.val]'(by simpa using hi)) := by
  unfold DoubleEndedIteratorIntoIterBool.next_back.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once
  exact get_unwrap L v hv i hi

theorem remaining_eq (l : List Bool) (s e : Nat) (hse : s < e) (he : e ≤ l.length) :
    (l.take e).drop s = l[s]'(by omega) :: (l.take e).drop (s + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp [List.getElem_take]

theorem next_spec (it : IntoIter B) (h : IntoIterValid L it) :
    IntoIter.Insts.CoreIterTraitsIteratorIteratorBool.next inst it ⦃ r it' =>
      it'.bit_vec = it.bit_vec ∧ IntoIterValid L it' ∧
      r = (intoIterRemaining L it).head? ∧
      intoIterRemaining L it' = (intoIterRemaining L it).tail ⦄ := by
  obtain ⟨hv, he⟩ := h
  unfold IntoIter.Insts.CoreIterTraitsIteratorIteratorBool.next
  by_cases hlt : it.range.start.val < it.range.end.val
  · apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec it.range hlt)
    rintro ⟨o, r⟩ ⟨ho, hr1, hr2⟩
    have hi : it.range.start.val < it.bit_vec.nbits.val := by omega
    simp only [ho, core.option.Option.map,
      IteratorIntoIterBool.next.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeBool,
      bind_ok]
    simp [next_closure_eq L _ hv _ hi]
    refine ⟨⟨hv, by simp [hr2, he]⟩, ?_, ?_⟩
    · unfold intoIterRemaining
      rw [remaining_eq _ _ _ hlt (by simpa using he)]; rfl
    · unfold intoIterRemaining
      rw [remaining_eq _ _ _ hlt (by simpa using he)]
      simp [hr1, hr2]
  · apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec it.range (by omega))
    rintro ⟨o, r⟩ ⟨ho, hr⟩
    simp only [ho, hr, core.option.Option.map, bind_ok]
    simp
    have : intoIterRemaining L it = [] := by
      unfold intoIterRemaining; simp; omega
    exact ⟨⟨hv, he⟩, by simp [this], by simp [this]⟩

theorem next_back_range (r : core.ops.range.Range Usize) (hlt : r.start.val < r.end.val) :
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back core.iter.range.StepUsize r
      ⦃ o r' => ∃ e : Usize, e.val = r.end.val - 1 ∧ o = some e ∧ r' = { r with «end» := e } ⦄ := by
  unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  have h2 : 1 ≤ r.end.val := by omega
  simp [core.iter.range.StepUsize, core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked,
    core.cmp.impls.PartialOrdUsize.lt, hlt, h2]

theorem next_back_range_none (r : core.ops.range.Range Usize) (hge : ¬ r.start.val < r.end.val) :
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back core.iter.range.StepUsize r
      = ok (none, r) := by
  unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
  simp [core.iter.range.StepUsize, core.iter.range.UScalarStep,
    core.cmp.impls.PartialOrdUsize.lt, hge]

theorem remaining_back (l : List Bool) (s e : Nat) (hse : s < e) (he : e ≤ l.length) :
    (l.take e).drop s = (l.take (e - 1)).drop s ++ [l[e - 1]'(by omega)] := by
  have : l.take e = l.take (e - 1) ++ [l[e - 1]'(by omega)] := by
    obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [List.take_add_one]
    simp [List.getElem?_eq_getElem (show k < l.length by omega)]
  rw [this, List.drop_append_of_le_length (by simp; omega)]

theorem next_back_spec (it : IntoIter B) (h : IntoIterValid L it) :
    IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorBool.next_back inst it ⦃ r it' =>
      it'.bit_vec = it.bit_vec ∧ IntoIterValid L it' ∧
      r = (intoIterRemaining L it).getLast? ∧
      intoIterRemaining L it' = (intoIterRemaining L it).dropLast ⦄ := by
  obtain ⟨hv, he⟩ := h
  unfold IntoIter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorBool.next_back
  by_cases hlt : it.range.start.val < it.range.end.val
  · apply spec_bind (next_back_range it.range hlt)
    rintro ⟨o, r⟩ ⟨e, he1, ho, hr⟩
    have hi : e.val < it.bit_vec.nbits.val := by omega
    simp only [ho, hr, core.option.Option.map, bind_ok]
    simp [next_back_closure_eq L _ hv _ hi]
    have hrem := remaining_back (model L it.bit_vec) it.range.start.val it.range.end.val hlt
      (by simpa using he)
    have hee : it.range.end.val - 1 = e.val := by omega
    simp only [hee] at hrem
    refine ⟨⟨hv, by simp; omega⟩, ?_, ?_⟩
    · unfold intoIterRemaining; rw [hrem]; simp
    · unfold intoIterRemaining; rw [hrem]; simp
  · rw [next_back_range_none it.range hlt]
    simp only [core.option.Option.map, bind_ok]
    simp
    have : intoIterRemaining L it = [] := by
      unfold intoIterRemaining; simp; omega
    exact ⟨⟨hv, he⟩, by simp [this], by simp [this]⟩

theorem drain_spec (fuel : Nat) (it : IntoIter B) (h : IntoIterValid L it)
    (hf : (intoIterRemaining L it).length + 1 ≤ fuel) :
    drainNext inst fuel it = ok (intoIterRemaining L it) := by
  induction fuel generalizing it with
  | zero => omega
  | succ f ih =>
    obtain ⟨⟨r, it'⟩, heq, post⟩ := spec_iff_exists.1 (next_spec L it h)
    simp only [uncurry'_pair] at post
    obtain ⟨_, hv', hr, hrem⟩ := post
    simp only [drainNext, heq, bind_ok]
    cases hl : intoIterRemaining L it with
    | nil => simp [hr, hl]
    | cons b bs =>
      rw [hl] at hr hrem hf
      simp only [List.head?_cons] at hr
      simp only [List.tail_cons] at hrem
      subst hr
      have := ih it' hv' (by rw [hrem]; simp at hf; omega)
      simp [this, hrem]

theorem drain_into_iter (v : BitVec B) (hv : Valid L v) :
    drainNext inst (v.nbits.val + 1) { bit_vec := v, range := { start := 0#usize, «end» := v.nbits } } =
      ok (model L v) := by
  have h : IntoIterValid L { bit_vec := v, range := { start := 0#usize, «end» := v.nbits } } :=
    ⟨hv, le_refl _⟩
  have hrem : intoIterRemaining L { bit_vec := v, range := { start := 0#usize, «end» := v.nbits } } =
      model L v := by
    unfold intoIterRemaining; simp
  rw [drain_spec L _ _ h (by rw [hrem]; simp), hrem]

end
end bit_vec.Proofs
