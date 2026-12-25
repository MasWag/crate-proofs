module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_set
def core.iter.traits.iterator.Iterator.all.default {I F B : Type _}
    (it : core.iter.traits.iterator.Iterator I B)
    (fn : core.ops.function.FnMut F B Bool) (i : I) (f : F) :
    Result (Bool × I) := do
  let (o,j) ← it.next i
  match o with
  | none => ok (true,j)
  | some x =>
    let (yes,g) ← fn.call_mut f x
    if yes then core.iter.traits.iterator.Iterator.all.default it fn j g
    else ok (false,j)
partial_fixpoint

def core.option.OptionShared0T.cloned {T : Type _} (c : core.clone.Clone T)
    (o : Option T) : Result (Option T) := do
  match o with
  | none => ok none
  | some x => let y ← c.clone x; ok (some y)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.size_hint
    {T : Type _} (s : core.slice.iter.Iter T) : Result (Std.Usize × Option Std.Usize) :=
  let n : Std.Usize := ⟨s.slice.val.length - s.i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.slice.len.bv.isLt⟩
  ok (n, some n)

end bit_set
