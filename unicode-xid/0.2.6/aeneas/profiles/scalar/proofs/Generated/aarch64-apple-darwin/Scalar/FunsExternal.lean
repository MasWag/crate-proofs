module
public import Aeneas
public import Scalar.Types

@[expose] public section
open Aeneas Aeneas.Std Result

def searchRank : Ordering → Nat
  | .lt => 0
  | .eq => 1
  | .gt => 2

def searchDomain {T : Type _} {F : Type _} (cmp : core.ops.function.FnMut F T Ordering)
    (s : Slice T) (f : F) : Prop :=
  ∃ order : T → Ordering, (∀ p, cmp.call_mut f p = .ok (order p, f)) ∧
    ∀ i j (hi : i < s.val.length) (hj : j < s.val.length), i < j →
      searchRank (order s.val[i]) ≤ searchRank (order s.val[j])

/-- Standard-library observation model for the sole call immediately consumed by
Result::is_ok. The returned index is erased to zero and must never be observed.
Use only for pure state-preserving comparators with a nondecreasing comparison
sequence, as proved at the concrete call sites. -/
noncomputable def core.slice.Slice.binary_search_by
    {T : Type _} {F : Type _} (cmp : core.ops.function.FnMut F T Ordering)
    (s : Slice T) (f : F) : Result (core.result.Result Usize Usize) := by
  classical
  exact if searchDomain cmp s f then
    if ∃ p ∈ s.val, cmp.call_mut f p = .ok (.eq, f)
    then .ok (.Ok 0#usize) else .ok (.Err 0#usize)
  else .fail .panic

