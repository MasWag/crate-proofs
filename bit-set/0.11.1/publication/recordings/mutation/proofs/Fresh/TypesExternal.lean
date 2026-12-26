module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
noncomputable section
namespace bit_set
set_option linter.dupNamespace false
structure core.iter.adapters.chain.Chain (A B : Type) where
  first : Option A
  second : B
structure core.iter.adapters.skip.Skip (I : Type) where
  iter : I
  n : Usize
abbrev core.iter.sources.repeat.Repeat (T : Type) := T
abbrev core.iter.sources.repeat_n.RepeatN (T : Type) := List T
structure core.iter.adapters.take_while.TakeWhile (I P : Type _) where
  inner : I
  pred : P
  stopped : Bool
end bit_set
