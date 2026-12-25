module
public import Aeneas
public import WriterCore.Types
@[expose] public section
open Aeneas Aeneas.Std

/-- Model Rust str::as_bytes by identity on the Aeneas byte slice. -/
def core.str.Str.as_bytes (s : Str) : Result (Slice U8) := .ok s
