import Proofs.DP
import Proofs.Steps
import Specs.Trimming

open Aeneas Aeneas.Std

namespace DiffProofs

open DiffSpec

def tableScore (table : diff.dp.Vec2 U32) (i j : Nat) : Nat :=
  ((DiffDP.entry table i j).map UScalar.val).getD 0

private theorem good_score {eq : Nat → Nat → Bool} {table : diff.dp.Vec2 U32} {i j : Nat}
    (good : DiffDP.Good eq table i j) : Optimal eq i j (tableScore table i j) := by
  obtain ⟨v, read, optimal⟩ := good
  simpa [tableScore, read] using optimal

theorem good_table {eq : Nat → Nat → Bool} {table : diff.dp.Vec2 U32} {m n : Nat}
    (good : ∀ i j, i ≤ m → j ≤ n → DiffDP.Good eq table i j) :
    Table eq (tableScore table) m n := by
  constructor
  · intro j hj
    have := (good_score (good 0 j (Nat.zero_le _) hj)).1.bound.1
    omega
  · intro i hi
    have := (good_score (good i 0 hi (Nat.zero_le _))).1.bound.2
    omega
  · intro i j hi hj
    have curr := good_score (good (i+1) (j+1) hi hj)
    have next := cell_optimal
      (good_score (good i j (by omega) (by omega)))
      (good_score (good i (j+1) (by omega) hj))
      (good_score (good (i+1) j hi (by omega)))
    exact Nat.le_antisymm (next.2 _ curr.1) (curr.2 _ next.1)

theorem good_table_scores_representable {eq : Nat → Nat → Bool}
    {table : diff.dp.Vec2 U32} {m n : Nat}
    (good : ∀ i j, i ≤ m → j ≤ n → DiffDP.Good eq table i j) :
    ∀ i ≤ m, ∀ j ≤ n, tableScore table i j < 2^UScalarTy.U32.numBits := by
  intro i hi j hj
  obtain ⟨v, read, _⟩ := good i j hi hj
  simpa [tableScore, read] using v.hBounds

/-- Successful generated cell updates and traceback steps realize an optimal
alignment of the specified comparison rectangle. -/
theorem row_major_traceback_optimal (eq : Nat → Nat → Bool) (start : diff.dp.Vec2 U32)
    (m n : Usize) (shape : DiffDP.shaped start)
    (hm : m.val < (DiffDP.rows start).val) (hn : n.val < (DiffDP.cols start).val)
    (width : m.val ≤ U32.max ∨ n.val ≤ U32.max)
    (zeroBorder : ∀ i j, i ≤ m.val → j ≤ n.val → (i = 0 ∨ j = 0) →
      DiffDP.entry start i j = some 0#u32) :
    ∃ table fragments, DiffDP.Rows eq n.val start m.val table ∧
      table.len = start.len ∧ DiffDP.shaped table ∧
      TraceCalls (tableScore table) m.val n.val fragments ∧
      fragments.filterMap Fragment.first = List.range m.val ∧
      fragments.filterMap Fragment.second = List.range n.val ∧
      (∀ f ∈ fragments, Fragment.valid eq f) ∧
      Optimal eq m.val n.val (fragments.map Fragment.score).sum := by
  obtain ⟨table, calls, len, shaped, good⟩ :=
    DiffDP.row_major_optimal eq start m.val n.val shape hm hn width zeroBorder
  obtain ⟨fragments, trace, left, right, valid, optimal⟩ :=
    traceback_calls_optimal m n (good_table good) (good_table_scores_representable good)
  exact ⟨table, fragments, calls, len, shaped, trace, left, right, valid, optimal⟩

/-- The generated constructor, row-major cell calls, and traceback calls
together realize an optimal alignment for the comparison rectangle. -/
theorem initialized_traceback_optimal (eq : Nat → Nat → Bool) (m n r c : Usize)
    (hr : r.val = m.val + 1) (hc : c.val = n.val + 1)
    (size : r.val * c.val ≤ Usize.max)
    (width : m.val ≤ U32.max ∨ n.val ≤ U32.max) :
    ∃ start table fragments,
      diff.dp.Vec2.new core.clone.CloneU32 0#u32 (DiffDP.coordinates r c) = .ok start ∧
      DiffDP.Rows eq n.val start m.val table ∧
      DiffDP.rows table = r ∧ DiffDP.cols table = c ∧ DiffDP.shaped table ∧
      TraceCalls (tableScore table) m.val n.val fragments ∧
      fragments.filterMap Fragment.first = List.range m.val ∧
      fragments.filterMap Fragment.second = List.range n.val ∧
      (∀ f ∈ fragments, Fragment.valid eq f) ∧
      Optimal eq m.val n.val (fragments.map Fragment.score).sum := by
  obtain ⟨start, initialized, rows, cols, shape, empty⟩ := DiffDP.vec2_new_zero r c size
  have hm : m.val < (DiffDP.rows start).val := by rw [rows, hr]; omega
  have hn : n.val < (DiffDP.cols start).val := by rw [cols, hc]; omega
  obtain ⟨table, fragments, fills, len, shaped, trace, left, right, valid, optimal⟩ :=
    row_major_traceback_optimal eq start m n shape hm hn width
      (fun i j hi hj _ => empty i j (by omega) (by omega))
  exact ⟨start, table, fragments, initialized, fills,
    by simpa only [DiffDP.rows, len] using rows,
    by simpa only [DiffDP.cols, len] using cols, shaped, trace, left, right, valid, optimal⟩

/-- Restoring matching ends around the generated middle alignment preserves
optimality for the full comparison dimensions. -/
theorem initialized_trimmed_traceback_optimal (eq : Nat → Nat → Bool) (m n r c : Usize)
    (p s : Nat) (hr : r.val = m.val + 1) (hc : c.val = n.val + 1)
    (size : r.val * c.val ≤ Usize.max)
    (width : m.val ≤ U32.max ∨ n.val ≤ U32.max)
    (front : ∀ k, k < p → eq k k = true)
    (back : ∀ k, k < s → eq (p + m.val + k) (p + n.val + k) = true) :
    ∃ start table fragments,
      diff.dp.Vec2.new core.clone.CloneU32 0#u32 (DiffDP.coordinates r c) = .ok start ∧
      DiffDP.Rows (shifted eq p) n.val start m.val table ∧
      TraceCalls (tableScore table) m.val n.val fragments ∧
      fragments.filterMap Fragment.first = List.range m.val ∧
      fragments.filterMap Fragment.second = List.range n.val ∧
      (∀ f ∈ fragments, Fragment.valid (shifted eq p) f) ∧
      Optimal eq (p + m.val + s) (p + n.val + s) (p + (fragments.map Fragment.score).sum + s) := by
  obtain ⟨start, table, fragments, initialized, fills, _, _, _, trace, left, right, valid, middle⟩ :=
    initialized_traceback_optimal (shifted eq p) m n r c hr hc size width
  exact ⟨start, table, fragments, initialized, fills, trace, left, right, valid,
    trimming_optimal middle front back⟩

end DiffProofs
