module
public import Aeneas
public import CloneProofs.C16L0.Types
@[expose] public section
open Aeneas Aeneas.Std

-- Trusted core::array Clone model for this Copy element type.
def ArrayArrayU162560.Insts.CoreCloneClone.clone
    (a : Array (Array Std.U16 256#usize) 0#usize) : Result (Array (Array Std.U16 256#usize) 0#usize) := .ok a
