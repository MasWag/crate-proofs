module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_vec

def core.option.OptionShared0T.cloned {T : Type _} (c : core.clone.Clone T)
    (o : Option T) : Result (Option T) := do
  match o with
  | none => ok none
  | some x => let y ← c.clone x; ok (some y)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.size_hint
    {T : Type _} (s : core.slice.iter.Iter T) : Result (Std.Usize × Option Std.Usize) :=
  let n : Std.Usize := ⟨s.slice.val.length - s.i, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.slice.len.bv.isLt⟩
  ok (n, some n)

/-- Short-circuiting Iterator::all. Return the final capture as well as
    the advanced iterator so the mutable borrow can be returned. -/
def runAll {I F B : Type _} (it : core.iter.traits.iterator.Iterator I B)
    (call : F → B → Result (Bool × F)) (i : I) (f : F) : Result (Bool × I × F) := do
  let (x,j) ← it.next i
  match x with
  | none => ok (true,j,f)
  | some a =>
    let (b,g) ← call f a
    if b then runAll it call j g else ok (false,j,g)
partial_fixpoint

def core.iter.traits.iterator.Iterator.all.default {I F B : Type _}
    (it : core.iter.traits.iterator.Iterator I B)
    (fn : core.ops.function.FnMut F B Bool) (i : I) (f : F) : Result (Bool × I) := do
  let (b,j,_) ← runAll it fn.call_mut i f
  ok (b,j)

-- The Aeneas FnOnce and FnMut dictionaries cannot store the extra results
-- emitted for this mutable capture. Keep every generated field and result.
structure CapturedOnce (F B O : Type _) where
  call_once : F → B → Result (O × F)

structure CapturedMut (F B O : Type _) where
  FnOnceInst : CapturedOnce F B O
  call_mut : F → B → Result (O × F × (F → F))

def allCaptured {I F B : Type _} (it : core.iter.traits.iterator.Iterator I B)
    (fn : CapturedMut F B Bool) (i : I) (f : F) : Result (Bool × I × F) :=
  runAll it (fun c x => do
    let (b,g,back) ← fn.call_mut c x
    ok (b,back g)) i f

end bit_vec

-- Select these library signatures only for BitVec.all.closure. The
-- generated call_once, call_mut and outer method still supply every body.
open Lean in
macro_rules
  | `($id:ident ($cl:ident $b:term) $x:term $o:term) => do
    unless cl.getId == `BitVec.all.closure do Macro.throwUnsupported
    if id.getId == `core.ops.function.FnMut then
      `(bit_vec.CapturedMut ($cl $b) $x $o)
    else if id.getId == `core.ops.function.FnOnce then
      `(bit_vec.CapturedOnce ($cl $b) $x $o)
    else Macro.throwUnsupported
  | `($id:ident $it:term ($fn:ident $inst:term) $i:term $f:term) => do
    unless id.getId == `core.iter.traits.iterator.Iterator.all.default &&
      fn.getId == `BitVec.all.closure.Insts.CoreOpsFunctionFnMutTupleBBool do Macro.throwUnsupported
    `(bit_vec.allCaptured $it ($fn $inst) $i $f)
