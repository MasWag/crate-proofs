module
public import Aeneas
public import CloneProofs.C64L16.Types
@[expose] public section
open Aeneas Aeneas.Std

-- Trusted core::array Clone model for this Copy element type.
def ArrayArrayU6425616.Insts.CoreCloneClone.clone
    (a : Array (Array Std.U64 256#usize) 16#usize) : Result (Array (Array Std.U64 256#usize) 16#usize) := .ok a
