import HeckScanner
import Specs

open Aeneas Aeneas.Std Result ControlFlow

namespace HeckVerification

private theorem byte_eq_one (x : U8) : x.val = 1 ↔ x = 1#u8 := by scalar_tac
private theorem byte_eq_two (x : U8) : x.val = 2 ↔ x = 2#u8 := by scalar_tac

private def updateMode (mode current : U8) : U8 :=
  if current = 1#u8 ∨ current = 2#u8 then current else mode

private theorem updateMode_val (mode current : U8) :
    (updateMode mode current).val =
      if current.val == 1 || current.val == 2 then current.val else mode.val := by
  simp [updateMode, byte_eq_one, byte_eq_two]
  split <;> rfl

private theorem cut_here (mode current : U8) (tail : List U8)
    (h : ¬ (mode = 1#u8 ∧ current = 2#u8)) :
    HeckSpec.cutBefore mode.val current.val (tail.map (fun c => c.val)) = true ↔
      mode = 2#u8 ∧ current = 2#u8 ∧ tail.head? = some 1#u8 := by
  have hm : mode.val = 1 ↔ mode = 1#u8 := byte_eq_one mode
  cases tail <;> simp [HeckSpec.cutBefore, byte_eq_one, byte_eq_two, hm] <;> scalar_tac

private theorem classify_body (classes : Slice U8) (i j : Usize) (mode : U8)
    (current next : U8)
    (hi : i < classes.len) (hj : j ≠ classes.len)
    (hadd : i + 1#usize = Result.ok j)
    (hcurrent : classes.index_usize i = .ok current)
    (hnext : classes.index_usize j = .ok next) :
    heck.next_boundary_loop.body classes i mode =
      .ok (if updateMode mode current = 1#u8 ∧ next = 2#u8 then .done j
        else if mode = 2#u8 ∧ current = 2#u8 ∧ next = 1#u8 then .done i
        else .cont (j, updateMode mode current)) := by
  by_cases hc1 : current = 1#u8 <;> by_cases hc2 : current = 2#u8 <;>
    simp only [heck.next_boundary_loop.body, hi, hadd, hj, hcurrent, hnext,
      hc1, hc2, updateMode, ↓reduceIte, true_or, false_or, bind_ok] <;> split <;> simp_all
  all_goals (repeat' (split <;> simp_all))

/-- A lower-to-upper cut is returned from the preceding iteration. Thus any
continued state satisfies `hentry`. Induction on the actual unread suffix
proves both termination and the first-cut result. -/
private theorem next_boundary_loop_spec (classes : Slice U8) (suffix : List U8)
    (i : Usize) (mode : U8) (within : i.val ≤ classes.val.length)
    (hsuffix : classes.val.drop i.val = suffix)
    (hentry : ¬ (mode = 1#u8 ∧ suffix.head? = some 2#u8)) :
    ∃ stop, heck.next_boundary_loop classes i mode = .ok stop ∧
      stop.val = i.val + HeckSpec.nextBoundary_aux mode.val (suffix.map (fun c => c.val)) := by
  have hl : classes.len.val = classes.val.length := by simp
  induction suffix generalizing i mode with
  | nil =>
    have heq : i.val = classes.val.length :=
      Nat.le_antisymm within (List.drop_eq_nil_iff.mp hsuffix)
    have hn : ¬ i < classes.len := by scalar_tac
    refine ⟨classes.len, ?_, by simpa [HeckSpec.nextBoundary_aux] using hl.trans heq.symm⟩
    unfold heck.next_boundary_loop
    rw [loop.eq_1]
    simp [heck.next_boundary_loop.body, hn, bind_ok]
  | cons current tail ih =>
    have hsize : classes.val.length - i.val = (current :: tail).length := by
      rw [← hsuffix, List.length_drop]
    have hiVal : i.val < classes.val.length := by simp at hsize; omega
    have hi : i < classes.len := by scalar_tac
    have hmax : i.val + (1#usize).val ≤ Usize.max := by
      have := classes.property
      scalar_tac
    have hspec := Usize.add_spec (x := i) (y := 1#usize) hmax
    suffices H : ∃ j : Usize, i + 1#usize = Result.ok j ∧ j.val = i.val + 1 by
      obtain ⟨j, hadd, hjVal⟩ := H
      have hdrop := List.drop_eq_getElem_cons hiVal
      rw [hsuffix] at hdrop
      obtain ⟨hc, ht⟩ := List.cons.inj hdrop
      have ht' : classes.val.drop j.val = tail := by simpa [hjVal] using ht.symm
      have hcut := cut_here mode current tail (by simpa using hentry)
      cases tail with
      | nil =>
        have hj : j = classes.len := by simp at hsize; scalar_tac
        have hno : HeckSpec.cutBefore mode.val current.val [] = false :=
          Bool.eq_false_iff.mpr (by simpa using hcut)
        refine ⟨j, ?_, by simp [HeckSpec.nextBoundary_aux, hno, hjVal]⟩
        unfold heck.next_boundary_loop
        rw [loop.eq_1]
        simp [heck.next_boundary_loop.body, hi, hadd, hj, bind_ok]
      | cons next rest =>
        have hjBound : j.val < classes.val.length := by simp at hsize; omega
        have hj : j ≠ classes.len := by scalar_tac
        have hcur : classes.index_usize i = .ok current := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hiVal, ← hc]
        have hd := List.drop_eq_getElem_cons hjBound
        rw [ht'] at hd
        have hnext : classes.index_usize j = .ok next := by
          simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hjBound,
            ← (List.cons.inj hd).1]
        have hb := classify_body classes i j mode current next hi hj hadd hcur hnext
        have heqLoop : heck.next_boundary_loop classes i mode =
            (do
              let step ← heck.next_boundary_loop.body classes i mode
              match step with
              | .done stop => .ok stop
              | .cont (pos, m) => heck.next_boundary_loop classes pos m) := by
          conv_lhs => unfold heck.next_boundary_loop; rw [loop.eq_1]
          congr 1
          funext step
          cases step with
          | done _ => rfl
          | cont state => cases state; rfl
        by_cases ha : mode = 2#u8 ∧ current = 2#u8 ∧ next = 1#u8
        · have hcut' := hcut.mpr (by simpa using ha)
          exact ⟨i, by rw [heqLoop, hb]; simp [ha, bind_ok],
            by rw [List.map_cons, HeckSpec.nextBoundary_aux, hcut']; simp⟩
        · have hcut' : HeckSpec.cutBefore mode.val current.val
              ((next :: rest).map (fun c => c.val)) = false :=
            Bool.eq_false_iff.mpr (fun ht => ha (by simpa using hcut.mp ht))
          by_cases hlower : updateMode mode current = 1#u8 ∧ next = 2#u8
          · have hlower' : HeckSpec.cutBefore (updateMode mode current).val next.val
                (rest.map (fun c => c.val)) = true := by
              simp [HeckSpec.cutBefore, hlower.1, hlower.2]
            exact ⟨j, by rw [heqLoop, hb]; simp [hlower, bind_ok],
              by
                rw [List.map_cons, HeckSpec.nextBoundary_aux, hcut', ← updateMode_val,
                  List.map_cons, HeckSpec.nextBoundary_aux, hlower']
                simp [hjVal]⟩
          · obtain ⟨stop, hloop, hval⟩ :=
              ih j (updateMode mode current) (by omega) ht' (by simpa using hlower)
            exact ⟨stop, by rw [heqLoop, hb]; simp [ha, hlower, bind_ok, hloop],
              by
                rw [hval, hjVal, List.map_cons (a := current), HeckSpec.nextBoundary_aux,
                  hcut', ← updateMode_val]
                simp [Nat.add_assoc]⟩
    generalize hresult : i + 1#usize = result at hspec ⊢
    cases result using Result.cases
    · rename_i j
      exact ⟨j, rfl, (WP.spec_ok j).mp hspec⟩
    · simp [WP.spec_vis] at hspec
    · simp [WP.spec_div] at hspec

/-- The generated scanner returns the first boundary for the run starting at
`start`. At the end of the slice it returns the length. -/
theorem next_boundary_spec (classes : Slice U8) (start : Usize)
    (within : start.val ≤ classes.val.length) :
    ∃ stop, heck.next_boundary classes start = .ok stop ∧
      stop.val = HeckSpec.nextBoundary (classes.val.map (fun c => c.val)) start.val := by
  simpa [HeckSpec.nextBoundary, List.map_drop] using
    next_boundary_loop_spec classes (classes.val.drop start.val) start 0#u8 within rfl (by simp)

end HeckVerification
