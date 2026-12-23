import Specs.Codec

namespace DiffSpec

variable {eq : Nat → Nat → Bool} {i j n p s : Nat}

/-- Compare positions after skipping a prefix of length p on both sides. -/
def shifted (eq : Nat → Nat → Bool) (p : Nat) (i j : Nat) : Bool :=
  eq (p + i) (p + j)

private theorem allSingles (eq : Nat → Nat → Bool) (i j : Nat) :
    Alignment eq i j 0 := by
  induction i with
  | zero =>
    induction j with
    | zero => exact .empty
    | succ _ ih => exact .right ih
  | succ _ ih => exact .left ih

/-- Discarding p initial positions on each side costs at most p pairs.
The last discarded pair has at least one coordinate below p, and all
previous pairs are strictly earlier on that same side. -/
theorem Alignment.dropPrefix (a : Alignment eq i j n) (p : Nat) :
    ∃ k, Alignment (shifted eq p) (i - p) (j - p) k ∧ n ≤ p + k := by
  induction a with
  | empty => exact ⟨0, allSingles .., by omega⟩
  | @left i j n a ih =>
    obtain ⟨k, b, h⟩ := ih
    by_cases hi : p ≤ i
    · rw [show i + 1 - p = i - p + 1 by omega]
      exact ⟨k, .left b, h⟩
    · rw [show i + 1 - p = i - p by omega]
      exact ⟨k, b, h⟩
  | @right i j n a ih =>
    obtain ⟨k, b, h⟩ := ih
    by_cases hj : p ≤ j
    · rw [show j + 1 - p = j - p + 1 by omega]
      exact ⟨k, .right b, h⟩
    · rw [show j + 1 - p = j - p by omega]
      exact ⟨k, b, h⟩
  | @both i j n e a ih =>
    by_cases h : p ≤ i ∧ p ≤ j
    · obtain ⟨k, b, hk⟩ := ih
      rw [show i + 1 - p = i - p + 1 by omega, show j + 1 - p = j - p + 1 by omega]
      have he : shifted eq p (i-p) (j-p) = true := by
        simpa [shifted, Nat.add_sub_of_le h.1, Nat.add_sub_of_le h.2] using e
      exact ⟨_, .both he b, by omega⟩
    · have := a.bound
      exact ⟨0, allSingles .., by omega⟩

private theorem diagonal (h : ∀ k, k < p → eq k k = true) : Alignment eq p p p := by
  induction p with
  | zero => exact .empty
  | succ p ih => exact .both (h p (by omega)) (ih fun k hk => h k (by omega))

theorem Alignment.prepend (a : Alignment (shifted eq p) i j n)
    (h : ∀ k, k < p → eq k k = true) : Alignment eq (p+i) (p+j) (p+n) := by
  induction a with
  | empty => exact diagonal h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | both e _ ih => exact .both e ih

theorem Optimal.prepend (a : Optimal (shifted eq p) i j n)
    (h : ∀ k, k < p → eq k k = true) : Optimal eq (p+i) (p+j) (p+n) := by
  refine ⟨a.1.prepend h, ?_⟩
  intro k b
  obtain ⟨v, c, hc⟩ := b.dropPrefix p
  simp only [Nat.add_sub_cancel_left] at c
  exact Nat.le_trans hc (Nat.add_le_add_left (a.2 v c) p)

theorem Optimal.append (a : Optimal eq i j n)
    (h : ∀ k, k < s → eq (i+k) (j+k) = true) : Optimal eq (i+s) (j+s) (n+s) := by
  induction s with
  | zero => exact a
  | succ s ih =>
    have prev := ih (fun k hk => h k (by omega))
    refine ⟨.both (h s (by omega)) prev.1, ?_⟩
    intro k b
    cases b with
    | left c =>
      obtain ⟨v, d, hd⟩ := trimRight c
      exact Nat.le_trans hd (Nat.succ_le_succ (prev.2 v d))
    | right c =>
      obtain ⟨v, d, hd⟩ := trimLeft c
      exact Nat.le_trans hd (Nat.succ_le_succ (prev.2 v d))
    | both _ c => exact Nat.succ_le_succ (prev.2 _ c)

/-- The two runs need only match and be disjoint. Maximality of either
run and equivalence laws for the comparison are unnecessary. -/
theorem trimming_optimal (middle : Optimal (shifted eq p) i j n)
    (front : ∀ k, k < p → eq k k = true)
    (back : ∀ k, k < s → eq (p+i+k) (p+j+k) = true) :
    Optimal eq (p+i+s) (p+j+s) (p+n+s) :=
  (middle.prepend front).append back

end DiffSpec
