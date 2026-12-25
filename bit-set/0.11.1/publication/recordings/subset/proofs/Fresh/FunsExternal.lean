module
public import Fresh.Base
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_set

/-- Model the default nth in terms of next. Stop immediately at exhaustion. -/
def nth {I X : Type _} (it : core.iter.traits.iterator.Iterator I X)
    (i : I) (n : Nat) : Result (Option X × I) :=
  match n with
  | 0 => it.next i
  | m+1 => do
    let (o,j) ← it.next i
    match o with
    | none => ok (none,j)
    | some _ => nth it j m

def core.iter.adapters.skip.Skip.Insts.CoreIterTraitsIteratorIterator.next
    {I X : Type _} (it : core.iter.traits.iterator.Iterator I X)
    (s : core.iter.adapters.skip.Skip I) :
    Result (Option X × core.iter.adapters.skip.Skip I) := do
  let (o,j) ← nth it s.iter s.n.val
  ok (o,⟨j,0#usize⟩)

end bit_set
