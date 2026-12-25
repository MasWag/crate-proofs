module
public import Release.Types
@[expose] public section
open Aeneas Aeneas.Std Result anstyle_parse

namespace ByteEnum

class Tags (α : Type) where
  values : List α
  tag : α → U8

instance : Tags state.definitions.State where
  values := [.Anywhere, .CsiEntry, .CsiIgnore, .CsiIntermediate, .CsiParam, .DcsEntry,
    .DcsIgnore, .DcsIntermediate, .DcsParam, .DcsPassthrough, .Escape,
    .EscapeIntermediate, .Ground, .OscString, .SosPmApcString, .Utf8]
  tag := fun s => read_discriminant s

instance : Tags state.definitions.Action where
  values := [.Nop, .Clear, .Collect, .CsiDispatch, .EscDispatch, .Execute, .Hook, .Ignore,
    .OscEnd, .OscPut, .OscStart, .Param, .Print, .Put, .Unhook, .BeginUtf8]
  tag := fun a => read_discriminant a

end ByteEnum

/-- Restricted to byte-sized, fieldless enums. Invalid tags are rejected.
    The actual release calls are separately proved never to reach this case. -/
def core.intrinsics.transmute (Dst : Type) [ByteEnum.Tags Dst] (b : U8) : Result Dst :=
  match (ByteEnum.Tags.values (α := Dst)).find? (fun x => decide (ByteEnum.Tags.tag x = b)) with
  | some x => ok x
  | none => fail .panic

/- Resolve only seven fully specified global references shadowed by the Rust
    argument named state or params. All other identifiers retain ordinary resolution. -/
open Lean in
macro_rules
  | `($id:ident) => do
    let n := id.getId
    unless [`params.ParamsIter, `state.table.STATE_CHANGES, `state.definitions.State,
      `state.definitions.Action, `state.definitions.State.Anywhere,
      `state.state_change_, `state.definitions.unpack].contains n do
      Macro.throwUnsupported
    return mkIdentFrom id (`_root_.anstyle_parse ++ n)

open Lean in
macro_rules
  | `($id:ident $args:term*) => do
    let n := id.getId
    unless [`state.state_change_, `state.definitions.unpack].contains n do
      Macro.throwUnsupported
    let fn := mkIdentFrom id (`_root_.anstyle_parse ++ n)
    `($fn $args*)
