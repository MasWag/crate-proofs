module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_set

def core.iter.traits.iterator.Iterator.take_while.default {I P X : Type _}
    (_ : core.iter.traits.iterator.Iterator I X) (_ : core.ops.function.FnMut P X Bool)
    (i : I) (p : P) : Result (core.iter.adapters.take_while.TakeWhile I P) :=
  ok ⟨i,p,false⟩

def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next
    {I P X : Type _} (it : core.iter.traits.iterator.Iterator I X)
    (f : core.ops.function.FnMut P X Bool) (s : core.iter.adapters.take_while.TakeWhile I P) :
    Result (Option X × core.iter.adapters.take_while.TakeWhile I P) := do
  if s.stopped then ok (none,s) else
    let (o,j) ← it.next s.inner
    match o with
    | none => ok (none,⟨j,s.pred,false⟩)
    | some x =>
      let (b,p) ← f.call_mut s.pred x
      if b then ok (some x,⟨j,p,false⟩) else ok (none,⟨j,p,true⟩)

def core.iter.traits.iterator.Iterator.count.default {I X : Type _}
    (it : core.iter.traits.iterator.Iterator I X) (s : I) : Result Usize := do
  let (o,j) ← it.next s
  match o with
  | none => ok 0#usize
  | some _ =>
    let n ← core.iter.traits.iterator.Iterator.count.default it j
    n + 1#usize
partial_fixpoint

def core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT.next_back
    {T : Type _} (s : core.slice.iter.Iter T) :
    Result (Option T × core.slice.iter.Iter T) :=
  match s.slice.val.reverse with
  | [] => ok (none,s)
  | x :: xs =>
    if h : s.i ≤ xs.length ∧ xs.length ≤ Usize.max then
      ok (some x, ⟨Slice.from xs.reverse (by simpa using h.2),s.i⟩)
    else ok (none,s)

def alloc.vec.Vec.truncate {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) (n : Usize) :
    Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.from (v.val.take n.val) ((List.length_take_le' _ _).trans v.property))

def alloc.vec.Vec.shrink_to_fit {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T) := ok v

end bit_set

-- The generated local named bit_vec shadows its namespace for two calls.
open Lean in
macro_rules
  | `($id:ident $args:term*) => do
    let n := id.getId
    unless [`bit_vec.BitVec.set_len, `bit_vec.BitVec.shrink_to_fit].contains n do
      Macro.throwUnsupported
    let fn := mkIdentFrom id (`_root_.bit_set ++ n)
    `($fn $args*)
