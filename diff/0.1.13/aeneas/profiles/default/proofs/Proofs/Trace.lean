import TraceCore
import Specs.Codec

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace DiffProofs

private theorem specResult {α : Type} {r : Result α} {p : α → Prop}
    (h : r ⦃ x => p x ⦄) : ∃ x, r = .ok x ∧ p x := by
  cases r using Result.cases with
  | ret x => exact ⟨x, rfl, by simpa only [WP.spec_ok] using h⟩
  | vis e k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h


open diff.trace

def moveSpec : Move → DiffSpec.Move
  | .Right => .right
  | .Left => .left
  | .Both => .both
  | .Done => .done

private theorem usize_pos (x : Usize) : x > 0#usize ↔ x.val > 0 := by
  scalar_tac

private theorem scalar_eq {ty} (x y : UScalar ty) : x = y ↔ x.val = y.val := by
  scalar_tac

theorem traceback_step_spec (i j : Usize) (current west north : U32) :
    ∃ move i' j', traceback_step i j current west north = .ok (move, i', j') ∧
      moveSpec move = DiffSpec.step i.val j.val current.val west.val north.val ∧
      i'.val = (match moveSpec move with
        | .left | .both => i.val - 1
        | _ => i.val) ∧
      j'.val = (match moveSpec move with
        | .right | .both => j.val - 1
        | _ => j.val) := by
  simp only [traceback_step, DiffSpec.step, usize_pos, scalar_eq]
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · simp [hi, hj, moveSpec]
    · have jpos : j.val > 0 := by omega
      obtain ⟨j', hj', update⟩ := specResult (Usize.sub_spec
        (x := j) (y := 1#usize) (by scalar_tac))
      simp [hi, jpos, hj', Std.bind_ok, moveSpec, update]
  · have ipos : i.val > 0 := by omega
    obtain ⟨i', hi', iupdate⟩ := specResult (Usize.sub_spec
      (x := i) (y := 1#usize) (by scalar_tac))
    by_cases hj : j.val = 0
    · simp [hi, ipos, hj, hi', Std.bind_ok, moveSpec, iupdate]
    · have jpos : j.val > 0 := by omega
      obtain ⟨j', hj', jupdate⟩ := specResult (Usize.sub_spec
        (x := j) (y := 1#usize) (by scalar_tac))
      by_cases hw : current.val = west.val
      · simp [hi, jpos, hw, hj', Std.bind_ok, moveSpec, jupdate]
      · by_cases hn : current.val = north.val
        · have hwest : north.val ≠ west.val := by
            intro e
            exact hw (hn.trans e)
          simp [hi, ipos, hj, jpos, hn, hwest, hi', Std.bind_ok, moveSpec, iupdate]
        · simp [hi, ipos, hj, jpos, hw, hn, hi', hj', Std.bind_ok, moveSpec, iupdate, jupdate]

theorem traceback_step_progress (i j i' j' : Usize) (current west north : U32)
    (move : Move) (h : traceback_step i j current west north = .ok (move, i', j')) :
    (move = .Done ↔ i.val = 0 ∧ j.val = 0) ∧
      (move ≠ .Done → i'.val + j'.val < i.val + j.val) := by
  obtain ⟨actual, nextI, nextJ, hactual, direction, iUpdate, jUpdate⟩ :=
    traceback_step_spec i j current west north
  rw [h] at hactual
  simp only [Result.ok.injEq, Prod.mk.injEq] at hactual
  obtain ⟨rfl, rfl, rfl⟩ := hactual
  unfold DiffSpec.step at direction
  split at direction
  · cases move <;> (simp_all [moveSpec]; try omega)
  · split at direction
    · cases move <;> (simp_all [moveSpec]; try omega)
    · split at direction <;> cases move <;> simp_all [moveSpec]
      · exact Nat.add_lt_add (Nat.sub_lt (by omega) Nat.one_pos)
          (Nat.sub_lt (by omega) Nat.one_pos)

theorem newline_sentinel_spec (left right : Option U8) :
    ∃ move, newline_sentinel left right = .ok move ∧
      moveSpec move = DiffSpec.newline (left.map UScalar.val) (right.map UScalar.val) := by
  cases left <;> cases right <;>
    simp [newline_sentinel, is_lf, DiffSpec.newline, moveSpec, scalar_eq] <;>
    (split <;> (try split) <;> simp_all)

end DiffProofs
