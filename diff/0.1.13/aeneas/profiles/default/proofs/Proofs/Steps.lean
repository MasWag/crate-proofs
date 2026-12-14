import Proofs.Trace

open Aeneas Aeneas.Std

namespace DiffProofs

open DiffSpec

/-- A generated call with exact table scores and cursor values. -/
def TraceCall (t : Nat → Nat → Nat) (i j : Nat) (direction : Move)
    (nextI nextJ : Nat) : Prop :=
  ∃ (ii jj : Usize) (current west north : U32) (move : diff.trace.Move) (u v : Usize),
    ii.val = i ∧ jj.val = j ∧ current.val = t i j ∧
    west.val = t i (j-1) ∧ north.val = t (i-1) j ∧
    diff.trace.traceback_step ii jj current west north = .ok (move, u, v) ∧
    moveSpec move = direction ∧ u.val = nextI ∧ v.val = nextJ

/-- The calls run from the current cursor toward the origin. The fragments are
returned in the forward order used after the release reverses its output segment. -/
inductive TraceCalls (t : Nat → Nat → Nat) : Nat → Nat → List Fragment → Prop
  | stop : TraceCall t 0 0 .done 0 0 → TraceCalls t 0 0 []
  | left {i j xs} : TraceCall t (i+1) j .left i j → TraceCalls t i j xs →
      TraceCalls t (i+1) j (xs ++ [.left i])
  | right {i j xs} : TraceCall t i (j+1) .right i j → TraceCalls t i j xs →
      TraceCalls t i (j+1) (xs ++ [.right j])
  | both {i j xs} : TraceCall t (i+1) (j+1) .both i j → TraceCalls t i j xs →
      TraceCalls t (i+1) (j+1) (xs ++ [.both i j])

private def nextLeft (direction : Move) (i : Nat) : Nat :=
  match direction with
  | .left | .both => i - 1
  | _ => i

private def nextRight (direction : Move) (j : Nat) : Nat :=
  match direction with
  | .right | .both => j - 1
  | _ => j

private theorem call_of_choose (t : Nat → Nat → Nat) {i j : Nat} {direction : Move}
    (hi : i < 2^UScalarTy.Usize.numBits) (hj : j < 2^UScalarTy.Usize.numBits)
    (ht : ∀ a ≤ i, ∀ b ≤ j, t a b < 2^UScalarTy.U32.numBits)
    (chosen : choose t i j = direction) :
    TraceCall t i j direction (nextLeft direction i) (nextRight direction j) := by
  let ii := Usize.ofNatCore i hi
  let jj := Usize.ofNatCore j hj
  let current := U32.ofNatCore (t i j) (ht i (by omega) j (by omega))
  let west := U32.ofNatCore (t i (j-1)) (ht i (by omega) (j-1) (by omega))
  let north := U32.ofNatCore (t (i-1) j) (ht (i-1) (by omega) j (by omega))
  have vi : ii.val = i := UScalar.ofNatCore_val_eq hi
  have vj : jj.val = j := UScalar.ofNatCore_val_eq hj
  have vc : current.val = t i j := UScalar.ofNatCore_val_eq _
  have vw : west.val = t i (j-1) := UScalar.ofNatCore_val_eq _
  have vn : north.val = t (i-1) j := UScalar.ofNatCore_val_eq _
  obtain ⟨move, u, v, call, decided, du, dv⟩ :=
    traceback_step_spec ii jj current west north
  have same : moveSpec move = direction := by
    unfold choose at chosen
    exact (by simpa only [vi, vj, vc, vw, vn] using decided : _ = _).trans chosen
  change u.val = nextLeft (moveSpec move) ii.val at du
  change v.val = nextRight (moveSpec move) jj.val at dv
  rw [same, vi] at du
  rw [same, vj] at dv
  exact ⟨ii, jj, current, west, north, move, u, v, vi, vj, vc, vw, vn, call, same, du, dv⟩

theorem trace_realized {t : Nat → Nat → Nat} {i j : Nat} {xs : List Fragment}
    (path : Trace t i j xs)
    (hi : i < 2^UScalarTy.Usize.numBits) (hj : j < 2^UScalarTy.Usize.numBits)
    (ht : ∀ a ≤ i, ∀ b ≤ j, t a b < 2^UScalarTy.U32.numBits) :
    TraceCalls t i j xs := by
  induction path with
  | stop chosen => exact .stop (call_of_choose t hi hj ht chosen)
  | left chosen _ ih =>
    exact .left (by simpa [nextLeft, nextRight] using call_of_choose t hi hj ht chosen)
      (ih (by omega) hj (fun a ha b hb => ht a (by omega) b hb))
  | right chosen _ ih =>
    exact .right (by simpa [nextLeft, nextRight] using call_of_choose t hi hj ht chosen)
      (ih hi (by omega) (fun a ha b hb => ht a ha b (by omega)))
  | both chosen _ ih =>
    exact .both (by simpa [nextLeft, nextRight] using call_of_choose t hi hj ht chosen)
      (ih (by omega) (by omega) (fun a ha b hb => ht a (by omega) b (by omega)))

theorem traceback_calls_optimal {eq : Nat → Nat → Bool} {t : Nat → Nat → Nat}
    (m n : Usize) (table : Table eq t m.val n.val)
    (representable : ∀ i ≤ m.val, ∀ j ≤ n.val, t i j < 2^UScalarTy.U32.numBits) :
    ∃ xs, TraceCalls t m.val n.val xs ∧
      xs.filterMap Fragment.first = List.range m.val ∧
      xs.filterMap Fragment.second = List.range n.val ∧
      (∀ f ∈ xs, Fragment.valid eq f) ∧
      Optimal eq m.val n.val (xs.map Fragment.score).sum := by
  obtain ⟨xs, path, left, right, valid, optimal⟩ := table.traceback
  exact ⟨xs, trace_realized path m.hBounds n.hBounds representable, left, right, valid, optimal⟩

end DiffProofs
