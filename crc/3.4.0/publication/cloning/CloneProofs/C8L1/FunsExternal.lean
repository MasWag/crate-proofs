module
public import Aeneas
public import CloneProofs.C8L1.Types
@[expose] public section
open Aeneas Aeneas.Std

-- Trusted core::array Clone model for this Copy element type.
def ArrayArrayU82561.Insts.CoreCloneClone.clone
    (a : Array (Array Std.U8 256#usize) 1#usize) : Result (Array (Array Std.U8 256#usize) 1#usize) := .ok a
