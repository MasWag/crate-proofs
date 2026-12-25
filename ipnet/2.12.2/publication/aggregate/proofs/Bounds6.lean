module
public import Four.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace Aggregate6

abbrev Interval := U128 × U128
def lex (x y : Interval) : Prop :=
  x.1.val < y.1.val ∨ (x.1.val = y.1.val ∧ x.2.val ≤ y.2.val)

abbrev ord := ipnet.Pair.Insts.CoreCmpOrd core.cmp.OrdU128 core.cmp.OrdU128

theorem cmp_ok (x y : Interval) :
    ord.cmp x y = ok (if x.1.val = y.1.val then compare x.2.val y.2.val
      else compare x.1.val y.1.val) := by
  change ipnet.Pair.Insts.CoreCmpOrd.cmp core.cmp.OrdU128 core.cmp.OrdU128 x y = _
  unfold ipnet.Pair.Insts.CoreCmpOrd.cmp
  change (do let c ← ok (compare x.1.val y.1.val)
             match c with
             | .eq => ok (compare x.2.val y.2.val)
             | o => ok o) = _
  rw [bind_tc_ok]
  cases h : compare x.1.val y.1.val
  · simp [(Nat.compare_eq_lt.mp h).ne]
  · simp [Nat.compare_eq_eq.mp h]
  · simp [(Nat.compare_eq_gt.mp h).ne']

theorem lex_iff (x y : Interval) : ipnet.lePair ord x y = true ↔ lex x y := by
  unfold ipnet.lePair lex
  rw [cmp_ok, Result.match.ok]
  by_cases hxy : x.1.val = y.1.val <;> simp only [hxy, ite_true, ite_false]
  · cases h : compare x.2.val y.2.val <;>
      simp only [Nat.compare_eq_eq, Nat.compare_eq_gt, Nat.compare_eq_lt] at h <;> simp <;> omega
  · cases h : compare x.1.val y.1.val <;>
      simp only [Nat.compare_eq_eq, Nat.compare_eq_gt, Nat.compare_eq_lt] at h <;> simp <;> omega

theorem sorted (s : Slice Interval) :
    ∃ t, ipnet.core.slice.Slice.sort_unstable ord s = ok t ∧
      t.val.Perm s.val ∧ t.val.length = s.val.length ∧ t.val.Pairwise lex := by
  refine ⟨_, rfl, ?_⟩
  simp only [Slice.from_val]
  refine ⟨List.mergeSort_perm _ _, List.length_mergeSort _, ?_⟩
  have h : ∀ a b c, ipnet.lePair ord a b = true → ipnet.lePair ord b c = true →
      ipnet.lePair ord a c = true := by
    simp only [lex_iff, lex]
    intros
    omega
  have t : ∀ a b, (ipnet.lePair ord a b || ipnet.lePair ord b a) = true := by
    simp only [Bool.or_eq_true, lex_iff, lex]
    intros
    omega
  exact (List.pairwise_mergeSort h t _).imp (fun {a b} => (lex_iff a b).mp)

theorem last_empty (s : Slice Interval) (h : s.val = []) :
    ∃ back, ipnet.core.slice.Slice.last_mut s = ok (none, back) ∧ back none = s := by
  unfold ipnet.core.slice.Slice.last_mut
  rw [show s.val.getLast? = none by simp [h]]
  exact ⟨_, rfl, rfl⟩

theorem last_some (s : Slice Interval) (xs : List Interval) (x : Interval)
    (h : s.val = xs ++ [x]) :
    ∃ back, ipnet.core.slice.Slice.last_mut s = ok (some x, back) ∧
      back (some x) = s ∧ ∀ y, (back (some y)).val = xs ++ [y] ∧
        (back (some y)).val.length = s.val.length := by
  unfold ipnet.core.slice.Slice.last_mut
  rw [show s.val.getLast? = some x by simp [h]]
  refine ⟨_, rfl, ?_, ?_⟩
  · apply Slice.ext
    simp [h]
  · intro y
    simp [h]

end Aggregate6
