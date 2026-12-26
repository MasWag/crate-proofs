module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_set
set_option linter.dupNamespace false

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


-- Specialize Extend to the only input iterator in this selection, RepeatN.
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
def core.iter.sources.repeat.repeat {T : Type} (_ : core.clone.Clone T) (v : T) : Result T := ok v
def core.iter.sources.repeat.Repeat.Insts.CoreIterTraitsIteratorIterator.next
    {T : Type} (c : core.clone.Clone T) (x : T) : Result (Option T × T) := do
  let y ← c.clone x
  ok (some y,x)
def core.iter.traits.iterator.Iterator.skip.default {I T : Type}
    (_ : core.iter.traits.iterator.Iterator I T) (i : I) (n : Usize) :
    Result (core.iter.adapters.skip.Skip I) := ok ⟨i,n⟩
def core.iter.traits.iterator.Iterator.chain.default {A U T B : Type}
    (_ : core.iter.traits.iterator.Iterator A T)
    (m : core.iter.traits.collect.IntoIterator U T B) (a : A) (u : U) :
    Result (core.iter.adapters.chain.Chain A B) := do
  let b ← m.into_iter u
  ok ⟨some a,b⟩
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {A B T : Type}
    (p : core.iter.traits.iterator.Iterator A T) (q : core.iter.traits.iterator.Iterator B T)
    (c : core.iter.adapters.chain.Chain A B) :
    Result (Option T × core.iter.adapters.chain.Chain A B) := do
  let tail : Result (Option T × core.iter.adapters.chain.Chain A B) := do
    let (w,b') ← q.next c.second
    ok (w,⟨none,b'⟩)
  match c.first with
  | none => tail
  | some a =>
    let (v,a') ← p.next a
    match v with
    | none => tail
    | some x => ok (some x,⟨some a',c.second⟩)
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
