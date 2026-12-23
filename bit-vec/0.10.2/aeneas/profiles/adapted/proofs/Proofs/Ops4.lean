import Proofs.Ops3

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

include L in
theorem blocks_next_eq (it : Blocks B) :
    ∃ r it', adapted.Blocks.next_adapted inst it = ok (r, it') ∧
      r = (blocksRemaining it).head? ∧ blocksRemaining it' = (blocksRemaining it).tail := by
  unfold adapted.Blocks.next_adapted core.slice.iter.IteratorSliceIter.next
  unfold blocksRemaining
  split
  · rename_i h
    refine ⟨some (it.iter.slice[it.iter.i]), { iter := { slice := it.iter.slice, i := it.iter.i + 1 } },
      by simp, ?_, ?_⟩
    · rw [List.head?_drop]; simp [List.getElem?_eq_getElem (show it.iter.i < it.iter.slice.val.length from h)]
      rfl
    · simp [List.tail_drop]
  · rename_i h
    refine ⟨none, { iter := it.iter }, by simp, ?_, ?_⟩
    · have : it.iter.slice.val.length ≤ it.iter.i := by
        have := h; simp only [Slice.len, not_lt] at this; scalar_tac
      simp [List.drop_eq_nil_of_le this]
    · have : it.iter.slice.val.length ≤ it.iter.i := by
        have := h; simp only [Slice.len, not_lt] at this; scalar_tac
      simp [List.drop_eq_nil_of_le this]

include L in
theorem size_hint_eq (it : Iter B) (h : IterValid L it) :
    ∃ n : Usize, adapted.Iter.size_hint_adapted inst it = ok (n, some n) ∧
      n.val = (iterRemaining L it).length := by
  obtain ⟨hv, he⟩ := h
  unfold adapted.Iter.size_hint_adapted iterRemaining
  split
  · rename_i hlt
    have : it.range.start.val < it.range.end.val := by scalar_tac
    obtain ⟨n, hn, hnv⟩ := spec_iff_exists.1 (Usize.sub_spec (x := it.range.end) (y := it.range.start) (by scalar_tac))
    refine ⟨n, by simp [hn], ?_⟩
    rw [hnv.1]; simp; omega
  · rename_i hge
    have : it.range.end.val ≤ it.range.start.val := by scalar_tac
    refine ⟨0#usize, rfl, ?_⟩
    simp; omega

theorem nth_eq (it : Iter B) (k : Usize) (h : IterValid L it) :
    ∃ r it', adapted.Iter.nth_adapted inst it k = ok (r, it') ∧
      it'.bit_vec = it.bit_vec ∧ IterValid L it' ∧
      r = (iterRemaining L it)[k.val]? ∧
      iterRemaining L it' = (iterRemaining L it).drop (k.val + 1) := by
  obtain ⟨hv, he⟩ := h
  have hlen : (iterRemaining L it).length = it.range.end.val - it.range.start.val := by
    unfold iterRemaining; simp; omega
  unfold adapted.Iter.nth_adapted
  have hca := Usize.checked_add_bv_spec it.range.start k
  split at hca
  · rename_i p hp
    obtain ⟨_, hpv, _⟩ := hca
    simp only [lift, hp, bind_ok]
    by_cases hlt : p < it.range.end
    · have hlt' : p.val < it.range.end.val := by scalar_tac
      simp only [hlt, ite_true]
      obtain ⟨p1, hp1, hp1v⟩ := spec_iff_exists.1 (Usize.add_spec (x := p) (y := 1#usize) (by scalar_tac))
      simp only [hp1, bind_ok, bind_tc_ok]
      have hpn : p.val < it.bit_vec.nbits.val := by omega
      refine ⟨(model L it.bit_vec)[p.val]?, { it with range := { it.range with start := p1 } },
        by simp [get_ok L _ _ hv], rfl, ⟨hv, by simpa using he⟩, ?_, ?_⟩
      · unfold iterRemaining
        rw [List.getElem?_drop, List.getElem?_take, if_pos (by omega)]
        congr 1
      · unfold iterRemaining
        simp only [List.drop_drop]
        congr 1; simp at hp1v; omega
    · have hge : it.range.end.val ≤ p.val := by scalar_tac
      simp only [hlt, ite_false, bind_tc_ok]
      refine ⟨none, { it with range := { it.range with start := it.range.end } }, by simp, rfl,
        ⟨hv, by simpa using he⟩, ?_, ?_⟩
      · rw [List.getElem?_eq_none (by omega)]
      · unfold iterRemaining
        simp only [List.drop_eq_nil_of_le (show (List.take it.range.end.val (model L it.bit_vec)).length ≤ it.range.end.val by simp)]
        symm; apply List.drop_eq_nil_of_le
        rw [← iterRemaining, hlen]; omega
  · rename_i hn
    simp only [lift, hn, bind_ok, bind_tc_ok]
    refine ⟨none, { it with range := { it.range with start := it.range.end } }, by simp, rfl,
      ⟨hv, by simpa using he⟩, ?_, ?_⟩
    · rw [List.getElem?_eq_none (by rw [hlen]; scalar_tac)]
    · unfold iterRemaining
      simp only [List.drop_eq_nil_of_le (show (List.take it.range.end.val (model L it.bit_vec)).length ≤ it.range.end.val by simp)]
      symm; apply List.drop_eq_nil_of_le
      rw [← iterRemaining, hlen]; scalar_tac

end
end bit_vec.Proofs
