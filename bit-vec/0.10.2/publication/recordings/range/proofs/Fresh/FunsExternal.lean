module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_vec

def core.ops.range.Range.Insts.CoreCloneClone.clone (_ : core.clone.Clone Usize)
    (r : core.ops.range.Range Usize) : Result (core.ops.range.Range Usize) := ok r

def core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.size_hint
    (_ : core.iter.range.Step Usize) (r : core.ops.range.Range Usize) :
    Result (Usize × Option Usize) :=
  let n : Usize := ⟨r.end.val - r.start.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.end.bv.isLt⟩
  ok (n, some n)

def core.ops.range.Range.Insts.CoreIterTraitsIteratorIterator.nth
    (_ : core.iter.range.Step Usize) (r : core.ops.range.Range Usize) (k : Usize) :
    Result (Option Usize × core.ops.range.Range Usize) :=
  if h : r.start.val + k.val < r.end.val then
    let p : Usize := ⟨r.start.val + k.val, lt_trans h r.end.bv.isLt⟩
    let q : Usize := ⟨r.start.val + k.val + 1, Nat.lt_of_le_of_lt h r.end.bv.isLt⟩
    ok (some p, {r with start := q})
  else ok (none, {r with start := r.end})

def core.option.Option.and_then {T U F : Type _}
    (f : core.ops.function.FnOnce F T (Option U)) (o : Option T) (c : F) : Result (Option U) :=
  match o with
  | some t => f.call_once c t
  | none => ok none
end bit_vec
