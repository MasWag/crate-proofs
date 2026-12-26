-- External Vec operations on copyable words, abstracting allocation and capacity.
module
public import Aeneas
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result

def alloc.vec.Vec.pop {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) :
    Result (Option T × alloc.vec.Vec T) :=
  ok (v.val.getLast?, alloc.vec.Vec.from v.val.dropLast
    (by rw [List.length_dropLast]; exact le_trans (Nat.sub_le _ _) v.property))

namespace bit_vec
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.end_bound (T : Type _)
    (_ : core.ops.range.RangeFull) : Result (core.ops.range.Bound T) := ok .Unbounded
def core.ops.range.RangeFull.Insts.CoreOpsRangeRangeBounds.start_bound (T : Type _)
    (_ : core.ops.range.RangeFull) : Result (core.ops.range.Bound T) := ok .Unbounded

def core.slice.Slice.last_mut {T : Type _} (s : Slice T) :
    Result (Option T × (Option T → Slice T)) :=
  ok (s.val.getLast?, fun o => match o with
    | none => s
    | some x => s.setAtNat (s.val.length - 1) x)

-- Only Option<&mut B>::unwrap is selected in this extraction.
def core.option.Option.unwrap {T : Type _} (o : Option T) :
    Result (T × (T → Option T)) :=
  match o with
  | some x => ok (x, some)
  | none => fail .panic

def alloc.vec.drain.Drain.Insts.CoreIterTraitsIteratorIterator.next
    {T A : Type _} (d : alloc.vec.drain.Drain T A) :
    Result (Option T × alloc.vec.drain.Drain T A) :=
  if h : d.i < d.src.val.length then ok (some d.src.val[d.i], {d with i := d.i+1})
  else ok (none, d)

def alloc.vec.Vec.reserve {T : Type _} (_ : Type _) (v : alloc.vec.Vec T)
    (_ : Usize) : Result (alloc.vec.Vec T) := ok v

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
