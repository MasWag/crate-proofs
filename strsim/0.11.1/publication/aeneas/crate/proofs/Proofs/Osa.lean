module

public import StrsimOsa
public import Proofs.Spec

public section
open Aeneas Aeneas.Std Aeneas.Std.WP
open Aeneas.Std.alloc.vec
open strsim_osa

namespace StrsimOsaProof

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

private abbrev distance (a b : Slice Char) := StrsimSpec.osa a.val b.val

private def ordinaryCell (a b : Slice Char) (i j : Nat) : Nat :=
  min (distance a b (i + 1) j + 1)
    (min (distance a b i j + (if a.val[i]? = b.val[j]? then 0 else 1))
      (distance a b i (j + 1) + 1))

private theorem osa_le_ordinary (a b : Slice Char) (i j : Nat) :
    distance a b (i + 1) (j + 1) ≤ ordinaryCell a b i j := by
  unfold distance
  cases i with
  | zero =>
    rw [StrsimSpec.osa.eq_4 a.val b.val 0 j (by simp)]
    exact Nat.le_refl _
  | succ i =>
    cases j with
    | zero =>
      rw [StrsimSpec.osa.eq_4 a.val b.val (i+1) 0 (by simp)]
      exact Nat.le_refl _
    | succ j =>
      rw [StrsimSpec.osa.eq_3 a.val b.val i j]
      split
      · exact Nat.min_le_left _ _
      · exact Nat.le_refl _

private theorem osaBound (a b : Slice Char) (i j : Nat) :
    distance a b i j ≤ i + j := by
  induction i generalizing j with
  | zero => simp [StrsimSpec.osa]
  | succ i ih =>
    cases j with
    | zero => simp [StrsimSpec.osa]
    | succ j =>
      apply Nat.le_trans (osa_le_ordinary a b i j)
      apply Nat.le_trans (Nat.min_le_right _ _)
      apply Nat.le_trans (Nat.min_le_right _ _)
      have := ih (j + 1)
      omega

private theorem diagonalBound (a b : Slice Char) (i j : Nat)
    (he : a.val[i]? = b.val[j]?) :
    distance a b (i + 1) (j + 1) ≤ distance a b i j := by
  apply Nat.le_trans (osa_le_ordinary a b i j)
  apply Nat.le_trans (Nat.min_le_right _ _)
  apply Nat.le_trans (Nat.min_le_left _ _)
  simp [he]

-- If the crossed pair and the current pair both match, the two diagonal
-- steps dominate the candidate that charges for a transposition.
private theorem releaseCell (a b : Slice Char) (i j : Nat) :
    distance a b (i + 1) (j + 1) =
      if 0 < i ∧ 0 < j ∧ a.val[i]? ≠ b.val[j]? ∧
            a.val[i]? = b.val[j-1]? ∧ b.val[j]? = a.val[i-1]? then
        min (ordinaryCell a b i j) (distance a b (i-1) (j-1) + 1)
      else ordinaryCell a b i j := by
  unfold distance
  cases i with
  | zero => rw [StrsimSpec.osa.eq_4 a.val b.val 0 j (by simp)]; simp [ordinaryCell]
  | succ i =>
    cases j with
    | zero => rw [StrsimSpec.osa.eq_4 a.val b.val (i+1) 0 (by simp)]; simp [ordinaryCell]
    | succ j =>
      rw [StrsimSpec.osa.eq_3 a.val b.val i j]
      change (if a.val[i+1]? = b.val[j]? ∧ a.val[i]? = b.val[j+1]? then
        min (ordinaryCell a b (i+1) (j+1)) (distance a b i j + 1)
        else ordinaryCell a b (i+1) (j+1)) = _
      by_cases hcross : a.val[i+1]? = b.val[j]? ∧ a.val[i]? = b.val[j+1]?
      · by_cases he : a.val[i+1]? = b.val[j+1]?
        · have hprev : a.val[i]? = b.val[j]? := hcross.2.trans (he.symm.trans hcross.1)
          have hdiag := diagonalBound a b i j hprev
          have hbound : ordinaryCell a b (i+1) (j+1) ≤ distance a b i j + 1 :=
            Nat.le_trans (Nat.min_le_right _ _)
              (Nat.le_trans (Nat.min_le_left _ _) (by simpa [he] using (show distance a b (i+1) (j+1) ≤ distance a b i j + 1 from by omega)))
          simp [hcross, Nat.min_eq_left hbound]
        · rw [ite_eq_left hcross, ite_eq_left (show 0 < i+1 ∧ 0 < j+1 ∧
                a.val[i+1]? ≠ b.val[j+1]? ∧ a.val[i+1]? = b.val[j+1-1]? ∧
                  b.val[j+1]? = a.val[i+1-1]? from
              ⟨by omega, by omega, he, by simpa only [Nat.add_sub_cancel] using hcross.1,
                by simpa only [Nat.add_sub_cancel] using hcross.2.symm⟩)]
          simp
      · by_cases hc : a.val[i+1]? = b.val[j]?
        · have hd : b.val[j+1]? ≠ a.val[i]? := fun he => hcross ⟨hc, he.symm⟩
          simp [hcross, hd]
        · simp [hc]

private theorem minDistance (x y : Usize) :
    ∃ out, min_distance x y = .ok out ∧ out.val = min x.val y.val := by
  by_cases h : x ≤ y
  · exact ⟨x, by simp [min_distance, h], (Nat.min_eq_left h).symm⟩
  · have hn : ¬ x.val ≤ y.val := h
    exact ⟨y, by simp [min_distance, h], (Nat.min_eq_right (by omega)).symm⟩

-- Columns through k are final for row i. An unfinished row imposes no
-- requirements on the cells that will be overwritten later.
private def RowPrefix (a b : Slice Char) (i k : Nat) (v : Vec Usize) : Prop :=
  v.val.length = b.val.length + 1 ∧
  ∀ c, c ≤ k → (v.val[c]?).map (fun x => x.val) = some (distance a b i c)

private theorem readRow {a b : Slice Char} {i k : Nat} {v : Vec Usize}
    (hv : RowPrefix a b i k v) (j : Usize) (hk : j.val ≤ k) (hj : j.val ≤ b.val.length) :
    ∃ out, Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v j = .ok out ∧
      out.val = distance a b i j.val := by
  have hlt : j.val < v.val.length := by have := hv.1; omega
  obtain ⟨x, hx, hxv⟩ := specResult (Vec.index_usize_spec v j hlt)
  exact ⟨x, by simpa only [Vec.index_slice_index] using hx,
    by simpa [hxv, hlt] using hv.2 j.val hk⟩

private theorem transposeCell (a b : Slice Char) (prev : Vec Usize) (i j : Usize)
    (ae be : Char) (ordinary : Usize) (hi : i.val < a.val.length)
    (hj : j.val < b.val.length)
    (ha : a.val[i.val]? = some ae) (hb : b.val[j.val]? = some be)
    (hprev : RowPrefix a b (i.val - 1) b.val.length prev)
    (hord : ordinary.val = ordinaryCell a b i.val j.val)
    (hmax : a.val.length + b.val.length ≤ Usize.max) :
    ∃ out, with_transposition a b prev i j ae be ordinary = .ok out ∧
      out.val = distance a b (i.val + 1) (j.val + 1) := by
  rw [releaseCell]
  by_cases hip : i > 0#usize
  · have hip' : 0 < i.val := hip
    by_cases hjp : j > 0#usize
    · have hjp' : 0 < j.val := hjp
      by_cases hd : ae ≠ be
      · obtain ⟨jp, hjpEq, hjpv⟩ := specResult (Usize.sub_spec (x := j) (y := 1#usize) (by simp; omega))
        simp at hjpv
        obtain ⟨hjpv, _⟩ := hjpv
        have hjpLt : jp.val < b.val.length := by omega
        obtain ⟨bp, hbp, hbpv⟩ := specResult (Slice.index_usize_spec b jp hjpLt)
        have hbP : b.val[j.val-1]? = some bp := by rw [← hjpv]; simp [hbpv, hjpLt]
        by_cases hc : ae = bp
        · have hd' : bp ≠ be := hc ▸ hd
          obtain ⟨ip, hipEq, hipv⟩ := specResult (Usize.sub_spec (x := i) (y := 1#usize) (by simp; omega))
          simp at hipv
          obtain ⟨hipv, _⟩ := hipv
          have hipLt : ip.val < a.val.length := by omega
          obtain ⟨ap, hap, hapv⟩ := specResult (Slice.index_usize_spec a ip hipLt)
          have haP : a.val[i.val-1]? = some ap := by rw [← hipv]; simp [hapv, hipLt]
          by_cases hcross : be = ap
          · have hd'' : bp ≠ ap := hcross ▸ hd'
            obtain ⟨prior, hprior, hpriorv⟩ :=
              readRow hprev jp (by omega) (by omega)
            have hbound := osaBound a b (i.val-1) jp.val
            obtain ⟨candidate, hcan, hcanv⟩ :=
              specResult (Usize.add_spec (x := prior) (y := 1#usize) (by simp; omega))
            obtain ⟨out, hout, houtv⟩ := minDistance ordinary candidate
            exact ⟨out,
              by simp [with_transposition, hip, hjp, hjpEq, hbp, hc, hipEq, hap,
                hcross, hd'', -Vec.index_slice_index, hprior, hcan, hout, bind_ok],
              by simpa [hip', hjp', ha, hb, haP, hbP, hd, hc, hcross, hd'', hord, hcanv,
                hpriorv, hjpv] using houtv⟩
          · exact ⟨ordinary,
              by simp [with_transposition, hip, hjp, hjpEq, hbp, hc, hipEq, hap, hcross, hd', bind_ok],
              by simp [ha, hb, haP, hcross, hord]⟩
        · exact ⟨ordinary, by simp [with_transposition, hip, hjp, hd, hjpEq, hbp, hc, bind_ok],
            by simp [ha, hb, hbP, hc, hord]⟩
      · exact ⟨ordinary, by simp [with_transposition, hip, hjp, hd],
          by simp [ha, hb, hd, hord]⟩
    · have hjp' : ¬ 0 < j.val := hjp
      exact ⟨ordinary, by simp [with_transposition, hip, hjp], by simp [hjp', hord]⟩
  · have hip' : ¬ 0 < i.val := hip
    exact ⟨ordinary, by simp [with_transposition, hip], by simp [hip', hord]⟩

private def Ramp (v : Vec Usize) (k : Nat) : Prop :=
  v.val.length = k ∧ ∀ c, c < k → (v.val[c]?).map (fun x => x.val) = some c

private theorem appendRamp (v vn : Vec Usize) (k : Usize)
    (hv : Ramp v k.val) (hn : vn.val = v.val ++ [k]) :
    Ramp vn (k.val + 1) := by
  refine ⟨by simp [hn, hv.1], ?_⟩
  intro c hc
  rw [hn, List.getElem?_append]
  split
  · exact hv.2 c (by have := hv.1; omega)
  · have he : c = k.val := by have := hv.1; omega
    simp [he, hv.1]

private theorem initRows (width k : Usize) (v w x : Vec Usize)
    (hk : k.val ≤ width.val) (hv : Ramp v k.val) (hw : Ramp w k.val)
    (hx : x.val.length = k.val) :
    ∃ out, initial_rows_loop width v w x k = .ok out ∧
      Ramp out.1 width.val ∧ Ramp out.2.1 width.val ∧ out.2.2.val.length = width.val := by
  apply loopSuccess
    (fun (v, w, x, k) => initial_rows_loop.body width v w x k)
    (fun st => width.val - st.2.2.2.val)
    (fun (v, w, x, p) => p.val ≤ width.val ∧ Ramp v p.val ∧ Ramp w p.val ∧ x.val.length = p.val)
    (fun (v, w, x) => Ramp v width.val ∧ Ramp w width.val ∧ x.val.length = width.val)
    _ (v, w, x, k) ⟨hk, hv, hw, hx⟩
  rintro ⟨v, w, x, p⟩ ⟨hp, hv, hw, hx⟩
  by_cases ht : p < width
  · right
    have hlt : p.val < width.val := ht
    have hm : width.val ≤ Usize.max := by scalar_tac
    obtain ⟨pn, hpn, hpnv⟩ := specResult (Usize.add_spec (x := p) (y := 1#usize) (by simp; omega))
    simp at hpnv
    obtain ⟨vn, hvn, hvnv⟩ := specResult (Vec.push_spec v p (by have := hv.1; omega))
    obtain ⟨wn, hwn, hwnv⟩ := specResult (Vec.push_spec w p (by have := hw.1; omega))
    obtain ⟨xn, hxn, hxnv⟩ := specResult (Vec.push_spec x 0#usize (by omega))
    exact ⟨(vn, wn, xn, pn), by simp [initial_rows_loop.body, ht, hvn, hwn, hxn, hpn, bind_ok],
      ⟨by omega, by simpa [hpnv] using appendRamp v vn p hv hvnv,
        by simpa [hpnv] using appendRamp w wn p hw hwnv, by simp [hxnv, hx, hpnv]⟩,
      by simp; omega⟩
  · left
    have hnp : ¬ p.val < width.val := ht
    have he : p.val = width.val := by omega
    exact ⟨(v, w, x), by simp [initial_rows_loop.body, ht], by rw [← he]; exact ⟨hv, hw, hx⟩⟩

private theorem updateRow {a b : Slice Char} {i k : Nat} {v : Vec Usize}
    (hv : RowPrefix a b i k v) (j cell : Usize)
    (hj : j.val ≤ b.val.length) (hnext : j.val ≤ k + 1)
    (hc : cell.val = distance a b i j.val) :
    ∃ old write, Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) v j = .ok (old, write) ∧
      RowPrefix a b i j.val (write cell) := by
  have hlt : j.val < v.val.length := by have := hv.1; omega
  obtain ⟨⟨old, write⟩, hwrite, _, hw⟩ := specResult (Vec.index_mut_usize_spec v j hlt)
  subst write
  refine ⟨old, v.set j, by simpa only [Vec.index_mut_slice_index] using hwrite, ?_⟩
  refine ⟨by simp [Vec.set_val_eq, hv.1], ?_⟩
  intro c hcl
  simp only [Vec.set_val_eq]
  rw [List.getElem?_set]
  by_cases he : c = j.val
  · subst c
    simp [hlt, hc]
  · have hck : c ≤ k := by omega
    simpa [he, Ne.symm he] using hv.2 c hck

private theorem okIte {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then Result.ok x else Result.ok y) = Result.ok (if p then x else y) := by
  split <;> rfl

private theorem advanceRow (a b : Slice Char) (previousTwo previous : Vec Usize)
    (i : Usize) (ae : Char) (hi : i.val < a.val.length) (ha : a.val[i.val]? = some ae)
    (hprevTwo : RowPrefix a b (i.val-1) b.val.length previousTwo)
    (hprev : RowPrefix a b i.val b.val.length previous)
    (hmax : a.val.length + b.val.length ≤ Usize.max)
    (current : Vec Usize) (j : Usize) (hj : j.val ≤ b.val.length)
    (hcur : RowPrefix a b (i.val+1) j.val current) :
    ∃ out, osa_distance_scalars_loop0_loop0 a b (Slice.len b) previousTwo previous
        current i ae j = .ok out ∧ RowPrefix a b (i.val+1) b.val.length out := by
  apply loopSuccess
    (fun (v, j) => osa_distance_scalars_loop0_loop0.body a b (Slice.len b)
      previousTwo previous i ae v j)
    (fun st => b.val.length - st.2.val)
    (fun (v, j) => j.val ≤ b.val.length ∧ RowPrefix a b (i.val+1) j.val v)
    (RowPrefix a b (i.val+1) b.val.length) _ (current, j) ⟨hj, hcur⟩
  rintro ⟨v, j⟩ ⟨hj, hv⟩
  have hbl : (Slice.len b).val = b.val.length := Slice.len_val b
  by_cases hbranch : j < Slice.len b
  · right
    have hjlt : j.val < b.val.length := by
      have hh : j.val < (Slice.len b).val := hbranch
      omega
    obtain ⟨be, hbe, hbev⟩ := specResult (Slice.index_usize_spec b j hjlt)
    have hbo : b.val[j.val]? = some be := by simp [hbev, hjlt]
    let cost : Usize := if ae != be then 1#usize else 0#usize
    have hcost : cost.val = if a.val[i.val]? = b.val[j.val]? then 0 else 1 := by
      simp [ha, hbo, cost]
      split <;> simp_all
    have hcostBound : cost.val ≤ 1 := by rw [hcost]; split <;> omega
    obtain ⟨jn, hjn, hjnv⟩ := specResult (Usize.add_spec (x := j) (y := 1#usize) (by simp; omega))
    simp at hjnv
    obtain ⟨left, hleft, hleftv⟩ := readRow hv j (by rfl) (by omega)
    obtain ⟨top, htop, htopv⟩ := readRow hprev jn (by omega) (by omega)
    obtain ⟨diag, hdiag, hdiagv⟩ := readRow hprev j (by omega) (by omega)
    have hleftBound := osaBound a b (i.val+1) j.val
    have htopBound := osaBound a b i.val jn.val
    have hdiagBound := osaBound a b i.val j.val
    obtain ⟨lc, hlc, hlcv⟩ := specResult (Usize.add_spec (x := left) (y := 1#usize) (by simp; omega))
    obtain ⟨tc, htc, htcv⟩ := specResult (Usize.add_spec (x := top) (y := 1#usize) (by simp; omega))
    obtain ⟨dc, hdc, hdcv⟩ := specResult (Usize.add_spec (x := diag) (y := cost) (by omega))
    obtain ⟨small, hsmall, hsmallv⟩ := minDistance tc dc
    obtain ⟨ordinary, hord, hordv⟩ := minDistance lc small
    have hordv' : ordinary.val = ordinaryCell a b i.val j.val := by
      simp [ordinaryCell, hordv, hsmallv, hlcv, htcv, hdcv, hleftv, htopv, hdiagv, hjnv,
        hcost, Nat.min_comm]
    obtain ⟨cell, hcell, hcellv⟩ :=
      transposeCell a b previousTwo i j ae be ordinary hi hjlt ha hbo hprevTwo hordv' hmax
    obtain ⟨old, write, hw, hvnv⟩ := updateRow hv jn cell (by omega) (by omega) (by simpa [hjnv] using hcellv)
    refine ⟨(write cell, jn), ?_, ⟨by omega, hvnv⟩, by simp; omega⟩
    have hdc' : diag + (if ae != be then 1#usize else 0#usize) = Result.ok dc := hdc
    simp only [osa_distance_scalars_loop0_loop0.body, hbranch, ite_true, hbe, bind_ok,
      okIte, hleft, hlc, hjn, htop, htc, hdiag, hdc', hsmall, hord, hcell, hw]
    rfl
  · left
    have hn : ¬ j.val < (Slice.len b).val := hbranch
    have he : j.val = b.val.length := by omega
    exact ⟨v, by simp [osa_distance_scalars_loop0_loop0.body, hbranch], by rw [← he]; exact hv⟩

private theorem advanceRows (a b : Slice Char)
    (hmax : a.val.length + b.val.length ≤ Usize.max)
    (previousTwo previous current : Vec Usize) (row : Usize)
    (hi : row.val ≤ a.val.length)
    (htwo : RowPrefix a b (row.val-1) b.val.length previousTwo)
    (hprev : RowPrefix a b row.val b.val.length previous)
    (hcur : current.val.length = b.val.length + 1) :
    ∃ out, osa_distance_scalars_loop0 a b (Slice.len b) previousTwo previous current row = .ok out ∧
      RowPrefix a b a.val.length b.val.length out := by
  apply loopSuccess
    (fun (u, v, w, i) => osa_distance_scalars_loop0.body a b (Slice.len b) u v w i)
    (fun st => a.val.length - st.2.2.2.val)
    (fun (u, v, w, i) => i.val ≤ a.val.length ∧ RowPrefix a b (i.val-1) b.val.length u ∧
      RowPrefix a b i.val b.val.length v ∧ w.val.length = b.val.length + 1)
    (RowPrefix a b a.val.length b.val.length) _ (previousTwo, previous, current, row)
    ⟨hi, htwo, hprev, hcur⟩
  rintro ⟨u, v, w, i⟩ ⟨hi, hu, hv, hw⟩
  have hal : (Slice.len a).val = a.val.length := Slice.len_val a
  by_cases hbranch : i < Slice.len a
  · right
    have hlt : i.val < a.val.length := by
      have hh : i.val < (Slice.len a).val := hbranch
      omega
    obtain ⟨ae, hae, haev⟩ := specResult (Slice.index_usize_spec a i hlt)
    have ha : a.val[i.val]? = some ae := by simp [haev, hlt]
    obtain ⟨inext, hinext, hinextv⟩ := specResult (Usize.add_spec (x := i) (y := 1#usize) (by simp; omega))
    simp at hinextv
    have hzero : (0#usize).val < w.val.length := by simp [hw]
    obtain ⟨⟨old, write⟩, hwrite, _, hwritev⟩ := specResult (Vec.index_mut_usize_spec w 0#usize hzero)
    subst write
    have hstart : RowPrefix a b (i.val+1) (0#usize).val (w.set 0#usize inext) := by
      refine ⟨by simp [Vec.set_val_eq, hw], ?_⟩
      intro c hc
      have he : c = 0 := by simpa using hc
      subst c
      simp [Vec.set_val_eq, hw, hinextv, StrsimSpec.osa]
    obtain ⟨wn, hwn, hwnv⟩ := advanceRow a b u v i ae hlt ha hu hv hmax
      (w.set 0#usize inext) 0#usize (by simp) hstart
    refine ⟨(v, wn, u, inext), ?_, ⟨by omega, ?_, ?_, hu.1⟩, by simp; omega⟩
    · simp [osa_distance_scalars_loop0.body, hbranch, hae, hinext, hwrite, hwn, bind_ok]
    · simpa [hinextv] using hv
    · simpa [hinextv] using hwnv
  · left
    have hn : ¬ i.val < (Slice.len a).val := hbranch
    have he : i.val = a.val.length := by omega
    exact ⟨v, by simp [osa_distance_scalars_loop0.body, hbranch], by rw [← he]; exact hv⟩

private theorem rampRow (a b : Slice Char) (v : Vec Usize)
    (hv : Ramp v (b.val.length + 1)) : RowPrefix a b 0 b.val.length v := by
  refine ⟨hv.1, ?_⟩
  intro c hc
  simpa [StrsimSpec.osa.eq_1] using hv.2 c (by omega)

/-- The three-row indexed scalar-slice adaptation terminates with the optimal
    string alignment recurrence on inputs with representable row width and
    combined length. -/
theorem osa_distance_scalars_correct (a b : Slice Char)
    (hwidth : b.val.length + 1 ≤ Usize.max)
    (hmax : a.val.length + b.val.length ≤ Usize.max) :
    ∃ out, osa_distance_scalars a b = .ok out ∧
      out.val = StrsimSpec.osa a.val b.val a.val.length b.val.length := by
  have hbl : (Slice.len b).val = b.val.length := Slice.len_val b
  obtain ⟨width, hw, hwv⟩ := specResult
    (Usize.add_spec (x := Slice.len b) (y := 1#usize) (by simpa [hbl] using hwidth))
  simp [hbl] at hwv
  have hinit : Ramp (Vec.new Usize) (0#usize).val := by simp [Ramp, Vec.new]
  obtain ⟨⟨u, v, w⟩, hr, hu, hv, hc⟩ := initRows width 0#usize (Vec.new Usize) (Vec.new Usize)
    (Vec.new Usize) (by simp) hinit hinit (by simp [Vec.new])
  have ht : RowPrefix a b (0#usize).val b.val.length v := by
    simpa using rampRow a b v (by simpa [hwv] using hv)
  have htwo : RowPrefix a b ((0#usize).val - 1) b.val.length u := by
    simpa using rampRow a b u (by simpa [hwv] using hu)
  obtain ⟨finalRow, hfinal, hf⟩ := advanceRows a b hmax u v w 0#usize (by simp) htwo ht
    (by simpa [hwv] using hc)
  obtain ⟨out, hout, hov⟩ := readRow hf (Slice.len b) (by omega) (by omega)
  refine ⟨out, ?_, by simpa [hbl] using hov⟩
  simp only [osa_distance_scalars, initial_rows, hw, hr, bind_ok]
  change (do
    let row ← osa_distance_scalars_loop0 a b (Slice.len b) u v w 0#usize
    Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) row (Slice.len b)) = Result.ok out
  rw [hfinal, bind_ok]
  exact hout

end StrsimOsaProof
