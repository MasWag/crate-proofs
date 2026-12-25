module
public import Aeneas
public import CloneProofs.C16L1.Types
@[expose] public section
open Aeneas Aeneas.Std

-- Trusted core::array Clone model for this Copy element type.
def ArrayArrayU162561.Insts.CoreCloneClone.clone
    (a : Array (Array Std.U16 256#usize) 1#usize) : Result (Array (Array Std.U16 256#usize) 1#usize) := .ok a
