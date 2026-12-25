module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_vec

def core.iter.adapters.map.Map.new {I F : Type _} (i : I) (f : F) :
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

def core.option.OptionShared0T.cloned {T : Type _} (c : core.clone.Clone T)
    (o : Option T) : Result (Option T) := do
  match o with
  | none => ok none
  | some x => let y ← c.clone x; ok (some y)

def fold64 {I : Type _} (it : core.iter.traits.iterator.Iterator I Std.U64)
    (i : I) (acc : Std.U64) : Result Std.U64 := do
  let (x,j) ← it.next i
  match x with
  | none => ok acc
  | some a =>
    let b ← acc + a
    fold64 it j b
partial_fixpoint

def U64.Insts.CoreIterTraitsAccumSumU64.sum {I : Type _}
    (it : core.iter.traits.iterator.Iterator I Std.U64) (i : I) :
    Result Std.U64 := fold64 it i 0#u64

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.size_hint
    {T : Type _} (s : core.slice.iter.Iter T) : Result (Std.Usize × Option Std.Usize) :=
  let n : Std.Usize := ⟨s.slice.val.length - s.i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.slice.len.bv.isLt⟩
  ok (n, some n)

end bit_vec
namespace bit_vec
def core.fmt.DebugUsize : Unit := ()
def core.fmt.rt.Argument.new_debug (_ : Unit) (_ : Std.Usize) :
    Result Aeneas.Std.core.fmt.rt.Argument := ok ()
end bit_vec
