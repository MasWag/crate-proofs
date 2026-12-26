module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result
structure alloc.vec.drain.Drain (T : Type _) (_ : Type _) where
  src : alloc.vec.Vec T
  i : Nat
