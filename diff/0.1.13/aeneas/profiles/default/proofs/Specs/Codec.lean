import Std

namespace DiffSpec

def shape (rows cols size : Nat) : Prop := size = rows * cols

def offset (cols i j : Nat) : Nat := i * cols + j

def cell (eq : Bool) (diag up left : Nat) : Nat :=
  if eq then diag + 1 else max up left

inductive Move | right | left | both | done deriving DecidableEq

def step (i j cur left up : Nat) : Move :=
  if j > 0 ∧ (i = 0 ∨ cur = left) then .right
  else if i > 0 ∧ (j = 0 ∨ cur = up) then .left
  else if i > 0 ∧ j > 0 then .both
  else .done

def newline (l r : Option Nat) : Move :=
  if l = some 10 then (if r = some 10 then .both else .left)
  else if r = some 10 then .right else .done

/-- Use forward comparisons for the prefix and backward comparisons on the
remaining slices for the suffix. -/
def commonRun (eq : Nat → Bool) (bound n : Nat) : Prop :=
  n ≤ bound ∧ (∀ k, k < n → eq k = true) ∧ (n < bound → eq n = false)

/-- A monotone path through two prefixes. Only a matching pair scores. -/
inductive Alignment (eq : Nat → Nat → Bool) : Nat → Nat → Nat → Prop where
  | empty : Alignment eq 0 0 0
  | left {i j n} : Alignment eq i j n → Alignment eq (i+1) j n
  | right {i j n} : Alignment eq i j n → Alignment eq i (j+1) n
  | both {i j n} : eq i j = true → Alignment eq i j n → Alignment eq (i+1) (j+1) (n+1)

variable {eq : Nat → Nat → Bool} {i j n d u l : Nat}

def Optimal (eq : Nat → Nat → Bool) (i j n : Nat) : Prop :=
  Alignment eq i j n ∧ ∀ k, Alignment eq i j k → k ≤ n

theorem trimLeft (a : Alignment eq (i+1) j n) :
    ∃ k, Alignment eq i j k ∧ n ≤ k + 1 := by
  induction j generalizing n with
  | zero => cases a with
    | left b => exact ⟨_, b, by omega⟩
  | succ _ ih =>
    cases a with
    | left b => exact ⟨_, b, by omega⟩
    | right b =>
      obtain ⟨k, c, h⟩ := ih b
      exact ⟨k, .right c, h⟩
    | both _ b => exact ⟨_, .right b, by omega⟩

theorem trimRight (a : Alignment eq i (j+1) n) :
    ∃ k, Alignment eq i j k ∧ n ≤ k + 1 := by
  induction i generalizing n with
  | zero => cases a with
    | right b => exact ⟨_, b, by omega⟩
  | succ _ ih =>
    cases a with
    | right b => exact ⟨_, b, by omega⟩
    | left b =>
      obtain ⟨k, c, h⟩ := ih b
      exact ⟨k, .left c, h⟩
    | both _ b => exact ⟨_, .left b, by omega⟩

/-- Local LCS induction step, independent of any table representation. -/
theorem cell_optimal (diag : Optimal eq i j d) (up : Optimal eq i (j+1) u)
    (left : Optimal eq (i+1) j l) :
    Optimal eq (i+1) (j+1) (cell (eq i j) d u l) := by
  unfold cell
  split
  next he =>
    refine ⟨.both he diag.1, ?_⟩
    intro k a
    cases a with
    | left b =>
      obtain ⟨m, c, h⟩ := trimRight b
      exact Nat.le_trans h (Nat.succ_le_succ (diag.2 m c))
    | right b =>
      obtain ⟨m, c, h⟩ := trimLeft b
      exact Nat.le_trans h (Nat.succ_le_succ (diag.2 m c))
    | both _ b => exact Nat.succ_le_succ (diag.2 _ b)
  next he =>
    constructor
    · by_cases h : u ≤ l
      · rw [Nat.max_eq_right h]
        exact .right left.1
      · rw [Nat.max_eq_left (by omega)]
        exact .left up.1
    · intro k a
      cases a with
      | left b => exact Nat.le_trans (up.2 k b) (Nat.le_max_left ..)
      | right b => exact Nat.le_trans (left.2 k b) (Nat.le_max_right ..)
      | both e _ => contradiction

theorem Alignment.bound (a : Alignment eq i j n) : n ≤ i ∧ n ≤ j := by
  induction a <;> omega

private theorem zeroScore (i j : Nat) : Alignment eq i j 0 := by
  induction i with
  | zero =>
    induction j with
    | zero => exact .empty
    | succ _ ih => exact .right ih
  | succ _ ih => exact .left ih

/-- The recurrence only needs to hold on the finite rectangle in question. -/
structure Table (eq : Nat → Nat → Bool) (t : Nat → Nat → Nat) (m n : Nat) : Prop where
  row : ∀ j, j ≤ n → t 0 j = 0
  col : ∀ i, i ≤ m → t i 0 = 0
  update : ∀ i j, i < m → j < n →
    t (i+1) (j+1) = cell (eq i j) (t i j) (t i (j+1)) (t (i+1) j)

variable {t : Nat → Nat → Nat} {m : Nat}

theorem Table.optimal (h : Table eq t m n) (hi : i ≤ m) (hj : j ≤ n) :
    Optimal eq i j (t i j) := by
  induction i generalizing j with
  | zero =>
    rw [h.row j hj]
    exact ⟨zeroScore .., fun _ a => a.bound.1⟩
  | succ i ih =>
    induction j with
    | zero =>
      rw [h.col _ hi]
      exact ⟨zeroScore .., fun _ a => a.bound.2⟩
    | succ j inner =>
      rw [h.update i j hi hj]
      exact cell_optimal (ih (by omega) (by omega)) (ih (by omega) hj) (inner (by omega))

/-- The chosen predecessor explains the complete score of an interior cell. -/
theorem step_score (h : n = cell (eq i j) d u l) :
    match step (i+1) (j+1) n l u with
    | .right => n = l
    | .left => n = u
    | .both => eq i j = true ∧ n = d + 1
    | .done => False := by
  by_cases west : n = l
  · simp [step, west]
  by_cases north : n = u
  · subst u
    simp [step, west]
  simp [step, west, north]
  unfold cell at h
  split at h
  · exact ⟨by assumption, h⟩
  · omega

/-- Fragment indices in forward order after reversing the traceback output. -/
inductive Fragment
  | left (i : Nat)
  | right (j : Nat)
  | both (i j : Nat)

def Fragment.first : Fragment → Option Nat
  | .left i | .both i _ => some i
  | .right _ => none

def Fragment.second : Fragment → Option Nat
  | .right j | .both _ j => some j
  | .left _ => none

def Fragment.score : Fragment → Nat
  | .both .. => 1
  | _ => 0

def Fragment.valid (eq : Nat → Nat → Bool) : Fragment → Prop
  | .both i j => eq i j = true
  | _ => True

def choose (t : Nat → Nat → Nat) (i j : Nat) : Move :=
  step i j (t i j) (t i (j-1)) (t (i-1) j)

/-- Exactly the paths allowed by the deterministic traceback rule. -/
inductive Trace (t : Nat → Nat → Nat) : Nat → Nat → List Fragment → Prop
  | stop : choose t 0 0 = .done → Trace t 0 0 []
  | left {i j xs} : choose t (i+1) j = .left → Trace t i j xs →
      Trace t (i+1) j (xs ++ [.left i])
  | right {i j xs} : choose t i (j+1) = .right → Trace t i j xs →
      Trace t i (j+1) (xs ++ [.right j])
  | both {i j xs} : choose t (i+1) (j+1) = .both → Trace t i j xs →
      Trace t (i+1) (j+1) (xs ++ [.both i j])

theorem trace_exists (t : Nat → Nat → Nat) (i j : Nat) : ∃ xs, Trace t i j xs := by
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => exact ⟨_, .stop (by simp [choose, step])⟩
    | succ j ih =>
      obtain ⟨_, a⟩ := ih
      exact ⟨_, .right (by simp [choose, step]) a⟩
  | succ i ih =>
    induction j with
    | zero =>
      obtain ⟨_, a⟩ := ih 0
      exact ⟨_, .left (by simp [choose, step]) a⟩
    | succ j inner =>
      cases e : choose t (i+1) (j+1) with
      | right =>
        obtain ⟨_, a⟩ := inner
        exact ⟨_, .right e a⟩
      | left =>
        obtain ⟨_, a⟩ := ih (j+1)
        exact ⟨_, .left e a⟩
      | both =>
        obtain ⟨_, a⟩ := ih j
        exact ⟨_, .both e a⟩
      | done =>
        simp [choose, step] at e
        repeat split at e <;> try contradiction

theorem Trace.projections {xs} (a : Trace t i j xs) :
    xs.filterMap Fragment.first = List.range i ∧
    xs.filterMap Fragment.second = List.range j := by
  induction a <;> simp_all [List.range_succ, Fragment.first, Fragment.second]

theorem Trace.score {xs} (a : Trace t i j xs) (h : Table eq t m n) (hi : i ≤ m) (hj : j ≤ n) :
    (∀ f ∈ xs, Fragment.valid eq f) ∧ (xs.map Fragment.score).sum = t i j := by
  induction a with
  | stop => simp [h.row 0 (Nat.zero_le _)]
  | @left i j xs e _ ih =>
    obtain ⟨hv, hs⟩ := ih (by omega) hj
    have same : t (i+1) j = t i j := by
      cases j with
      | zero => rw [h.col _ hi, h.col i (by omega)]
      | succ j =>
        have z := step_score (h.update i j hi hj)
        simp only [choose, Nat.add_sub_cancel] at e
        rw [e] at z
        exact z
    simp [hs, same, Fragment.score]
    rintro f (hf | rfl)
    · exact hv _ hf
    · trivial
  | @right i j xs e _ ih =>
    obtain ⟨hv, hs⟩ := ih hi (by omega)
    have same : t i (j+1) = t i j := by
      cases i with
      | zero => rw [h.row _ hj, h.row j (by omega)]
      | succ i =>
        have z := step_score (h.update i j hi hj)
        simp only [choose, Nat.add_sub_cancel] at e
        rw [e] at z
        exact z
    simp [hs, same, Fragment.score]
    rintro f (hf | rfl)
    · exact hv _ hf
    · trivial
  | @both i j xs e _ ih =>
    obtain ⟨hv, hs⟩ := ih (by omega) (by omega)
    have z := step_score (h.update i j hi hj)
    simp only [choose, Nat.add_sub_cancel] at e
    rw [e] at z
    change eq i j = true ∧ t (i+1) (j+1) = t i j + 1 at z
    simp [hs, z.2, Fragment.score]
    rintro f (hf | rfl)
    · exact hv _ hf
    · exact z.1

theorem Table.traceback (h : Table eq t m n) :
    ∃ xs, Trace t m n xs ∧
      xs.filterMap Fragment.first = List.range m ∧
      xs.filterMap Fragment.second = List.range n ∧
      (∀ f ∈ xs, Fragment.valid eq f) ∧
      Optimal eq m n (xs.map Fragment.score).sum := by
  obtain ⟨xs, a⟩ := trace_exists t m n
  obtain ⟨hv, hs⟩ := a.score h (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨xs, a, a.projections.1, a.projections.2, hv, hs ▸ h.optimal (Nat.le_refl _) (Nat.le_refl _)⟩

end DiffSpec
