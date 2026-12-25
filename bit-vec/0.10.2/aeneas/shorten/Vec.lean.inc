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
