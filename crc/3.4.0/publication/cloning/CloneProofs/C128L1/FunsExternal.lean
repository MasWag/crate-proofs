module
public import Aeneas
public import CloneProofs.C128L1.Types
@[expose] public section
open Aeneas Aeneas.Std

-- Trusted core::array Clone model for this Copy element type.
def ArrayArrayU1282561.Insts.CoreCloneClone.clone
    (a : Array (Array Std.U128 256#usize) 1#usize) : Result (Array (Array Std.U128 256#usize) 1#usize) := .ok a
