-- External Vec operations on copyable words, abstracting allocation and capacity.
module
public import Aeneas
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def alloc.vec.Vec.truncate {T : Type _} (_ : Type _) (v : alloc.vec.Vec T)
    (n : Usize) : Result (alloc.vec.Vec T) :=
  ok <| alloc.vec.Vec.from (v.val.take n.val)
    (by rw [List.length_take]; exact le_trans (min_le_right _ _) v.property)

def alloc.vec.Vec.pop {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) :
    Result (Option T × alloc.vec.Vec T) :=
  ok (v.val.getLast?, alloc.vec.Vec.from v.val.dropLast
    (by rw [List.length_dropLast]; exact le_trans (Nat.sub_le _ _) v.property))

-- Specialize Extend to the only input iterator in this selection, RepeatN.
set_option linter.dupNamespace false in
def core.iter.sources.repeat_n.repeat_n {T : Type _} (_ : core.clone.Clone T)
    (x : T) (n : Usize) : Result (core.iter.sources.repeat_n.RepeatN T) :=
  ok (List.replicate n.val x)

def core.iter.sources.repeat_n.RepeatN.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type _} (_ : core.clone.Clone T) (xs : core.iter.sources.repeat_n.RepeatN T) :
    Result (Option T × core.iter.sources.repeat_n.RepeatN T) := ok (xs.head?, xs.tail)

def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend {T : Type _} (_ : Type _)
    (_ : core.iter.traits.collect.IntoIterator (List T) T (List T))
    (v : alloc.vec.Vec T) (xs : List T) : Result (alloc.vec.Vec T) :=
  if h : (v.val ++ xs).length ≤ Usize.max then
    ok (alloc.vec.Vec.from (v.val ++ xs) h)
  else fail Error.panic

def alloc.vec.Vec.reserve {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) (_ : Usize) :
    Result (alloc.vec.Vec T) := ok v

def alloc.vec.Vec.split_off {T : Type _} {A : Type _} (_ : core.clone.Clone A)
    (v : alloc.vec.Vec T) (n : Usize) : Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  if n.val ≤ v.val.length then
    ok (alloc.vec.Vec.from (v.val.drop n.val)
      (by rw [List.length_drop]; exact le_trans (Nat.sub_le _ _) v.property),
      alloc.vec.Vec.from (v.val.take n.val)
      (by rw [List.length_take]; exact le_trans (min_le_right _ _) v.property))
  else fail Error.panic
namespace bit_vec
def core.num.U8.reverse_bits (b : Std.U8) : Result Std.U8 := ok ⟨b.bv.reverse⟩
end bit_vec
noncomputable section
namespace bit_vec

def MutAVec.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) :
    Result (core.slice.iter.IterMut T × (core.slice.iter.IterMut T → alloc.vec.Vec T)) := do
  let (s, restore) := alloc.vec.Vec.deref_mut v
  let (i, finish) ← core.slice.Slice.iter_mut s
  ok (i, fun j => restore (finish j))
end bit_vec
namespace bit_vec
def core.fmt.DebugUsize : Unit := ()
def core.fmt.rt.Argument.new_debug (_ : Unit) (_ : Std.Usize) :
    Result Aeneas.Std.core.fmt.rt.Argument := ok ()
end bit_vec
namespace bit_vec
set_option linter.dupNamespace false
structure core.fmt.Display (_ : Type) where
  fmt : Unit
def core.fmt.num.imp.DisplayUsize.fmt := ()
def core.fmt.rt.Argument.new_display (_ : core.fmt.Display Std.Usize) (_ : Std.Usize) :
    Result Aeneas.Std.core.fmt.rt.Argument := ok ()
def MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    {T : Type _} (s : Slice T) := core.slice.Slice.iter_mut s
end bit_vec

-- Distinguish Option<&mut T> from Option<&T> in the two borrowing signatures.
namespace bit_vec
structure MutLast (T : Type u) : Type u where
  value : Option T

class GetOption (I : Type u) (O : outParam (Type u)) where
  get : I → Result O

instance {T : Type _} : GetOption (Option T) T where
  get := Aeneas.Std.core.option.Option.unwrap

instance {T : Type u} : GetOption.{u} (MutLast T) (Prod.{u,u} T (T → Option T)) where
  get x := match x.value with
    | some a => ok (a, fun x : T => some x)
    | none => fail .panic

abbrev core.option.Option.unwrap {I O : Type _} [GetOption I O] (x : I) : Result O :=
  GetOption.get x
end bit_vec
namespace bit_vec
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound (T : Type _)
    (_ : core.ops.range.RangeFull) : Result (core.ops.range.Bound T) := ok .Unbounded
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound (T : Type _)
    (_ : core.ops.range.RangeFull) : Result (core.ops.range.Bound T) := ok .Unbounded

def core.slice.Slice.last_mut {T : Type _} (s : Slice T) :
    Result (MutLast T × (Option T → Slice T)) :=
  ok (⟨s.val.getLast?⟩, fun o => match o with
    | none => s
    | some x => s.setAtNat (s.val.length - 1) x)

def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next
    {T A : Type _} (d : alloc.vec.drain.Drain T A) :
    Result (Option T × alloc.vec.drain.Drain T A) :=
  if h : d.i < d.src.val.length then ok (some d.src.val[d.i], {d with i := d.i+1})
  else ok (none, d)

def alloc.vec.Vec.append {T : Type _} (_ : Type _) (v w : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  if h : (v.val ++ w.val).length ≤ Usize.max then
    ok (alloc.vec.Vec.from (v.val ++ w.val) h, Aeneas.Std.alloc.vec.Vec.new T)
  else fail .integerOverflow

def alloc.vec.Vec.drain {T : Type _} (A : Type _)
    (_ : core.ops.range.RangeBounds core.ops.range.RangeFull Usize)
    (v : alloc.vec.Vec T) (_ : core.ops.range.RangeFull) :
    Result (alloc.vec.drain.Drain T A × alloc.vec.Vec T) :=
  ok (⟨v,0⟩, Aeneas.Std.alloc.vec.Vec.new T)
end bit_vec
