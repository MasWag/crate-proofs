module
public import Aeneas
public import CloneProofs.C8L16.Types
@[expose] public section
open Aeneas Aeneas.Std

-- Trusted core::array Clone model for this Copy element type.
def ArrayArrayU825616.Insts.CoreCloneClone.clone
    (a : Array (Array Std.U8 256#usize) 16#usize) : Result (Array (Array Std.U8 256#usize) 16#usize) := .ok a
