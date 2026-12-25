module
public import Four.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace ipnet

def core.iter.traits.iterator.Iterator.map.default
    {I B F X : Type _} (_ : core.iter.traits.iterator.Iterator I X)
    (_ : core.ops.function.FnMut F X B) (i : I) (f : F) :
    Result (core.iter.adapters.map.Map I F) := ok ⟨i,f⟩

def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next
    {B I F X : Type _} (it : core.iter.traits.iterator.Iterator I X)
    (fn : core.ops.function.FnMut F X B) (m : core.iter.adapters.map.Map I F) :
    Result (Option B × core.iter.adapters.map.Map I F) := do
  let (v,i) ← it.next m.iter
  match v with
  | none => ok (none, ⟨i,m.f⟩)
  | some x =>
    let (b,f) ← fn.call_mut m.f x
    ok (some b, ⟨i,f⟩)

def core.slice.Slice.last_mut {T : Type _} (s : Slice T) :
    Result (Option T × (Option T → Slice T)) :=
  ok (s.val.getLast?, fun o =>
    match o with
    | none => s
    | some x => if h : s.val = [] then s else
        Slice.from (s.val.dropLast ++ [x]) (by
          have := s.property
          have hpos := List.length_pos_iff.mpr h
          simp only [List.length_append, List.length_dropLast, List.length_singleton]
          omega))

def lePair {T : Type _} (ord : core.cmp.Ord T) (x y : T) : Bool :=
  match (ord.cmp x y).match with
  | .ok .lt | .ok .eq => true
  | _ => false

def core.slice.Slice.sort_unstable {T : Type _} (ord : core.cmp.Ord T)
    (s : Slice T) : Result (Slice T) :=
  ok (Slice.from (s.val.mergeSort (lePair ord))
    (by rw [List.length_mergeSort]; exact s.property))

def Pair.Insts.CoreCmpOrd.cmp {U V : Type _}
    (a : core.cmp.Ord U) (b : core.cmp.Ord V) (x y : U × V) : Result Ordering := do
  let r ← a.cmp x.1 y.1
  match r with
  | .eq => b.cmp x.2 y.2
  | o => ok o

def Pair.Insts.CoreCmpPartialOrdPair.partial_cmp {U V : Type _}
    (a : core.cmp.PartialOrd U U) (b : core.cmp.PartialOrd V V)
    (x y : U × V) : Result (Option Ordering) := do
  let r ← a.partial_cmp x.1 y.1
  match r with
  | some .eq => b.partial_cmp x.2 y.2
  | o => ok o

def Pair.Insts.CoreCmpPartialEqPair.eq {U V : Type _}
    (a : core.cmp.PartialEq U U) (b : core.cmp.PartialEq V V)
    (x y : U × V) : Result Bool := do
  let e ← a.eq x.1 y.1
  if e then b.eq x.2 y.2 else ok false

def alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend
    {T : Type _} (_ : Type _) {I J : Type _}
    (it : core.iter.traits.collect.IntoIterator I T J) (v : alloc.vec.Vec T) (input : I) :
    Result (alloc.vec.Vec T) := do
  let iter ← it.into_iter input
  let xs ← alloc.vec.FromIteratorVec.iterToList it.iteratorInst iter []
  if h : (v.val ++ xs).length ≤ Usize.max then ok (.from (v.val ++ xs) h)
  else fail .panic

def SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
    {T : Type _} (_ : Type _) (v : alloc.vec.Vec T) : Result (core.slice.iter.Iter T) :=
  core.slice.Slice.iter v.slice

def Pair.Insts.CoreCmpPartialEqPair.ne {U V : Type _}
    (a : core.cmp.PartialEq U U) (b : core.cmp.PartialEq V V)
    (x y : U × V) : Result Bool := do
  let e ← Pair.Insts.CoreCmpPartialEqPair.eq a b x y
  ok (!e)

def Pair.Insts.CoreCmpPartialOrdPair.le {U V : Type _}
    (a : core.cmp.PartialOrd U U) (b : core.cmp.PartialOrd V V)
    (x y : U × V) : Result Bool := do
  let c ← Pair.Insts.CoreCmpPartialOrdPair.partial_cmp a b x y
  ok (c == some .eq || c == some .lt)

end ipnet
