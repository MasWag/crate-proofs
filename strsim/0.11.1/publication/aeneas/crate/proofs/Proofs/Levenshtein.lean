module
public import StrsimLev
public import Proofs.Spec

public section
open Aeneas Aeneas.Std Aeneas.Std.WP
open Aeneas.Std.alloc.vec
open strsim_lev

namespace StrsimProof

private theorem specResult {α : Type} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ v, m = .ok v ∧ p v := by
  cases m using Result.cases with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem loopSuccess {α β : Type} (body : α → Result (ControlFlow α β))
    (measure : α → Nat) (inv : α → Prop) (post : β → Prop)
    (next : ∀ state, inv state →
      (∃ value, body state = .ok (.done value) ∧ post value) ∨
      (∃ state', body state = .ok (.cont state') ∧ inv state' ∧
        measure state' < measure state))
    (state : α) (hs : inv state) :
    ∃ value, loop body state = .ok value ∧ post value := by
  generalize he : measure state = n
  induction n using Nat.strong_induction_on generalizing state with
  | ind n ih =>
    rcases next state hs with ⟨value, hd, hp⟩ | ⟨state', hc, hs', hm⟩
    · exact ⟨value, by rw [loop.eq_1, hd]; simp only [bind_ok], hp⟩
    · obtain ⟨value, hv, hp⟩ := ih (measure state') (by omega) state' hs' rfl
      exact ⟨value, by rw [loop.eq_1, hc]; simpa only [bind_ok] using hv, hp⟩

private def Initial (cache : Vec Usize) (k : Nat) : Prop :=
  cache.val.length = k ∧
  ∀ c, c < k → (cache.val[c]?).map (fun v => v.val) = some (c + 1)

private theorem initCache (bLen k : Usize) (cache : Vec Usize)
    (hk : k.val ≤ bLen.val) (hi : Initial cache k.val) :
    ∃ out, levenshtein_scalars_loop0 bLen cache k = .ok out ∧ Initial out bLen.val := by
  apply loopSuccess
    (fun (v, p) => levenshtein_scalars_loop0.body bLen v p)
    (fun st => bLen.val - st.2.val)
    (fun st => st.2.val ≤ bLen.val ∧ Initial st.1 st.2.val)
    (Initial · bLen.val) _ (cache, k) ⟨hk, hi⟩
  rintro ⟨v, p⟩ ⟨hp, hv, hc⟩
  dsimp only at hp hv hc ⊢
  by_cases hb : p < bLen
  · right
    have hlt : p.val < bLen.val := hb
    have hbmax := (show bLen.val ≤ Usize.max from by scalar_tac)
    have hsafe : p.val + (1#usize).val ≤ Usize.max := by simp; omega
    obtain ⟨pn, hpn, hpnv⟩ := specResult (Usize.add_spec (x := p) (y := 1#usize) hsafe)
    simp at hpnv
    obtain ⟨vn, hvn, hvnv⟩ := specResult (Vec.push_spec v pn (by omega))
    refine ⟨(vn, pn), ?_, ⟨by change pn.val ≤ bLen.val; omega, ?_⟩, by simp; omega⟩
    · simp [levenshtein_scalars_loop0.body, hb, hpn, hvn, bind_ok]
    · refine ⟨by simp [hvnv, hv, hpnv], ?_⟩
      intro c hcl
      change c < pn.val at hcl
      change ((vn.val[c]?).map (fun v => v.val)) = some (c + 1)
      rw [hvnv, List.getElem?_append]
      split
      · apply hc
        omega
      · have hzero : c - v.val.length = 0 := by omega
        have heq : c = p.val := by omega
        rw [hzero, heq]
        simp [hpnv]
  · left
    have hnp : ¬ p.val < bLen.val := hb
    have he : p.val = bLen.val := by
      omega
    exact ⟨v, by simp [levenshtein_scalars_loop0.body, hb], by rw [← he]; exact ⟨hv, hc⟩⟩

private abbrev distance (a b : Slice Char) := StrsimSpec.levenshtein a.val b.val

/-- The cache contains the new row to the left of the current column and the
    previous row from that column onward. Column zero is held in the scalars. -/
private def Frontier (a b : Slice Char) (row column : Nat) (cache : Vec Usize) : Prop :=
  cache.val.length = b.val.length ∧
  ∀ c, c < b.val.length →
    (cache.val[c]?).map (fun v => v.val) =
      some (distance a b (if c < column then row + 1 else row) (c + 1))

private theorem okIte {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then Result.ok x else Result.ok y) = Result.ok (if p then x else y) := by
  split <;> rfl

private theorem advanceRow (a b : Slice Char) (row : Nat) (ae : Char)
    (ha : a.val[row]? = some ae) (hr : row < a.val.length)
    (hmax : a.val.length + b.val.length ≤ Usize.max)
    (cache : Vec Usize) (result prev col : Usize) (hj : col.val ≤ b.val.length)
    (hc : Frontier a b row col.val cache)
    (hresult : result.val = distance a b (row + 1) col.val)
    (hprev : prev.val = distance a b row col.val) :
    ∃ out, levenshtein_scalars_loop1_loop0 b (Slice.len b) cache result ae prev col = .ok out ∧
      Frontier a b row b.val.length out.1 ∧
      out.2.val = distance a b (row + 1) b.val.length := by
  apply loopSuccess
    (fun (v, r, d, j) => levenshtein_scalars_loop1_loop0.body b (Slice.len b) ae v r d j)
    (fun st => b.val.length - st.2.2.2.val)
    (fun (v, r, d, j) => j.val ≤ b.val.length ∧ Frontier a b row j.val v ∧
      r.val = distance a b (row + 1) j.val ∧ d.val = distance a b row j.val)
    (fun (v, r) => Frontier a b row b.val.length v ∧
      r.val = distance a b (row + 1) b.val.length)
    _ (cache, result, prev, col) ⟨hj, hc, hresult, hprev⟩
  rintro ⟨v, r, d, j⟩ ⟨hj', ⟨hlen, hentries⟩, hrv, hdv⟩
  have hbl : (Slice.len b).val = b.val.length := Slice.len_val b
  by_cases hbranch : j < Slice.len b
  · right
    have hjlt : j.val < b.val.length := by
      have hh : j.val < (Slice.len b).val := hbranch
      omega
    have hjv : j.val < v.val.length := by omega
    obtain ⟨be, hbe, hbev⟩ := specResult (Slice.index_usize_spec b j hjlt)
    have hbo : b.val[j.val]? = some be := by simp [hbev, hjlt]
    obtain ⟨top, htop, htopv⟩ := specResult (Vec.index_usize_spec v j hjv)
    have htopD : top.val = distance a b row (j.val + 1) := by
      simpa [htopv, hjv] using hentries j.val hjlt
    let cost : Usize := if ae != be then 1#usize else 0#usize
    have hcost : cost.val = if a.val[row]? = b.val[j.val]? then 0 else 1 := by
      simp [ha, hbo, cost]
      split <;> simp_all
    have hcostBound : cost.val ≤ 1 := by rw [hcost]; split <;> omega
    have hrBound := StrsimSpec.levenshtein_le_sum a.val b.val (row + 1) j.val
    have hdBound := StrsimSpec.levenshtein_le_sum a.val b.val row j.val
    have htBound := StrsimSpec.levenshtein_le_sum a.val b.val row (j.val + 1)
    change distance a b (row + 1) j.val ≤ row + 1 + j.val at hrBound
    change distance a b row j.val ≤ row + j.val at hdBound
    change distance a b row (j.val + 1) ≤ row + (j.val + 1) at htBound
    obtain ⟨diag, hdiag, hdiagv⟩ := specResult (Usize.add_spec (x := d) (y := cost) (by omega))
    obtain ⟨left, hleft, hleftv⟩ := specResult (Usize.add_spec (x := r) (y := 1#usize) (by simp; omega))
    obtain ⟨up, hup, hupv⟩ := specResult (Usize.add_spec (x := top) (y := 1#usize) (by simp; omega))
    obtain ⟨jn, hjn, hjnv⟩ := specResult (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
    simp at hleftv hupv hjnv
    let small := if diag ≤ up then diag else up
    let cell := if left ≤ small then left else small
    have minVal (x y : Usize) : (if x ≤ y then x else y).val = min x.val y.val := by
      split
      · exact (Nat.min_eq_left (show x.val ≤ y.val from ‹x ≤ y›)).symm
      · exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge
          (show ¬ x.val ≤ y.val from ‹¬ x ≤ y›)))).symm
    have hcell : cell.val = distance a b (row + 1) (j.val + 1) := by
      dsimp only [cell, small]
      rw [minVal, minVal, hdiagv, hleftv, hupv, hrv, hdv, htopD, hcost]
      exact (StrsimSpec.levenshtein.eq_3 a.val b.val row j.val).symm
    obtain ⟨back, hback, hbackv⟩ := specResult (Vec.index_mut_usize_spec v j hjv)
    rcases back with ⟨old, write⟩
    rcases hbackv with ⟨_, rfl⟩
    refine ⟨(v.set j cell, cell, top, jn), ?_, ⟨by omega, ?_, ?_, ?_⟩, by simp; omega⟩
    · simp only [levenshtein_scalars_loop1_loop0.body, hbranch, ite_true, hbe, bind_ok,
        Vec.index_slice_index, htop, hleft, hup, Vec.index_mut_slice_index, hback, hjn, okIte]
      simp only [cost, small, cell, hdiag, bind_ok]
      rfl
    · refine ⟨by simp [hlen], ?_⟩
      intro c hcl
      simp only [Vec.set_val_eq]
      rw [List.getElem?_set]
      by_cases he : c = j.val
      · subst c
        simp [hjv, hjnv, hcell]
      · have hs : (c < jn.val) = (c < j.val) := propext ⟨by omega, by omega⟩
        simpa [he, Ne.symm he, hs] using hentries c hcl
    · simpa [hjnv] using hcell
    · simpa [hjnv] using htopD
  · left
    have hn : ¬ j.val < (Slice.len b).val := hbranch
    have he : j.val = b.val.length := by omega
    exact ⟨(v, r), by simp [levenshtein_scalars_loop1_loop0.body, hbranch],
      by rw [← he]; exact ⟨⟨hlen, hentries⟩, hrv⟩⟩

private theorem advanceRows (a b : Slice Char)
    (hmax : a.val.length + b.val.length ≤ Usize.max)
    (cache : Vec Usize) (result row : Usize) (hi : row.val ≤ a.val.length)
    (hc : Frontier a b row.val 0 cache)
    (hresult : result.val = distance a b row.val b.val.length) :
    ∃ out, levenshtein_scalars_loop1 a b (Slice.len b) cache result row = .ok out ∧
      out.val = distance a b a.val.length b.val.length := by
  apply loopSuccess
    (fun (v, r, i) => levenshtein_scalars_loop1.body a b (Slice.len b) v r i)
    (fun st => a.val.length - st.2.2.val)
    (fun (v, r, i) => i.val ≤ a.val.length ∧ Frontier a b i.val 0 v ∧
      r.val = distance a b i.val b.val.length)
    (fun out => out.val = distance a b a.val.length b.val.length)
    _ (cache, result, row) ⟨hi, hc, hresult⟩
  rintro ⟨v, r, i⟩ ⟨hi', hv, hrv⟩
  have hal : (Slice.len a).val = a.val.length := Slice.len_val a
  by_cases hcontinue : i < Slice.len a
  · right
    have hiLt : i.val < a.val.length := by
      have hh : i.val < (Slice.len a).val := hcontinue
      omega
    obtain ⟨ae, hae, haev⟩ := specResult (Slice.index_usize_spec a i hiLt)
    have ha : a.val[i.val]? = some ae := by simp [haev, hiLt]
    obtain ⟨inext, hinext, hinextv⟩ := specResult
      (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
    simp at hinextv
    have hstart : inext.val = distance a b (i.val + 1) (0#usize).val := by
      simp [hinextv, StrsimSpec.levenshtein]
    have hbase : i.val = distance a b i.val (0#usize).val := by
      cases i.val <;> simp [StrsimSpec.levenshtein]
    obtain ⟨⟨vn, rn⟩, hrun, ⟨hlen, hent⟩, hrv'⟩ :=
      advanceRow a b i.val ae ha hiLt hmax v inext i 0#usize (by simp)
        (by simpa using hv) hstart hbase
    refine ⟨(vn, rn, inext), ?_, ⟨by omega, ⟨hlen, ?_⟩, ?_⟩, by simp; omega⟩
    · simp [levenshtein_scalars_loop1.body, hcontinue, hae, hinext, hrun, bind_ok]
    · intro c hcl
      simpa [hcl, hinextv] using hent c hcl
    · simpa [hinextv] using hrv'
  · left
    have hn : ¬ i.val < (Slice.len a).val := hcontinue
    have he : i.val = a.val.length := by omega
    exact ⟨r, by simp [levenshtein_scalars_loop1.body, hcontinue], by simpa [he] using hrv⟩

/-- The indexed Unicode-scalar adaptation computes the prefix recurrence to
    completion for input lengths whose sum is representable in a machine word. -/
theorem levenshtein_scalars_correct (a b : Slice Char)
    (hmax : a.val.length + b.val.length ≤ Usize.max) :
    ∃ out, levenshtein_scalars a b = .ok out ∧
      out.val = StrsimSpec.levenshtein a.val b.val a.val.length b.val.length := by
  have hinit : Initial (Vec.new Usize) (0#usize).val := by
    simp [Initial, Vec.new]
  have hbl : (Slice.len b).val = b.val.length := Slice.len_val b
  obtain ⟨cache, hcache, hlen, hent⟩ :=
    initCache (Slice.len b) 0#usize (Vec.new Usize) (by simp) hinit
  have hv : Frontier a b (0#usize).val 0 cache := by
    refine ⟨by simpa [hbl] using hlen, ?_⟩
    intro c hcl
    simpa [StrsimSpec.levenshtein] using hent c (by omega)
  have hr : (Slice.len b).val = distance a b (0#usize).val b.val.length := by
    simp [hbl, StrsimSpec.levenshtein]
  obtain ⟨out, hout, hv⟩ := advanceRows a b hmax cache (Slice.len b) 0#usize
    (by simp) hv hr
  exact ⟨out, by simp [levenshtein_scalars, hcache, hout, bind_ok], hv⟩

end StrsimProof
