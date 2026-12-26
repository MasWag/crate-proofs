module
public import Aeneas
@[expose] public section
abbrev core.iter.sources.repeat_n.RepeatN (A : Type _) := List A
open Aeneas Aeneas.Std Result
structure alloc.vec.drain.Drain (T : Type _) (_ : Type _) where
  src : alloc.vec.Vec T
  i : Nat
