module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_vec

def MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) :
    Result (core.slice.iter.IterMut T × (core.slice.iter.IterMut T → alloc.vec.Vec T)) := do
  let (s, restore) := alloc.vec.Vec.deref_mut v
  let (i, finish) ← core.slice.Slice.iter_mut s
  ok (i, fun j => restore (finish j))
end bit_vec
