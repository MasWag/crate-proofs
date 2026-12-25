import Release.Funs
open Aeneas Aeneas.Std Result anstyle_parse

deriving instance DecidableEq for anstyle_parse.state.definitions.State
deriving instance DecidableEq for anstyle_parse.state.definitions.Action

namespace AnstyleParseAdaptedSpec

abbrev State := state.definitions.State
abbrev Action := state.definitions.Action

/-! ## 1. State table from the `generate_state_changes!` input -/

/-- One `lo..=hi => (next, action)` line of the macro input. -/
structure Entry where
  lo : Nat
  hi : Nat
  next : State
  act : Action

/-- Shorthand for one macro line. -/
def ent (lo hi : Nat) (s : State) (a : Action) : Entry := ⟨lo, hi, s, a⟩

/-- The macro input of `src/state/codegen.rs`, row by row, in source order.
`Utf8` has no row (all entries unspecified). -/
def macroRow : State → List Entry
  | .Anywhere =>
    [ ent 0x18 0x18 .Ground .Execute,
      ent 0x1a 0x1a .Ground .Execute,
      ent 0x1b 0x1b .Escape .Nop ]
  | .Ground =>
    [ ent 0x00 0x17 .Anywhere .Execute,
      ent 0x19 0x19 .Anywhere .Execute,
      ent 0x1c 0x1f .Anywhere .Execute,
      ent 0x20 0x7f .Anywhere .Print,
      ent 0x80 0x8f .Anywhere .Execute,
      ent 0x91 0x9a .Anywhere .Execute,
      ent 0x9c 0x9c .Anywhere .Execute,
      ent 0xc2 0xdf .Utf8 .BeginUtf8,
      ent 0xe0 0xef .Utf8 .BeginUtf8,
      ent 0xf0 0xf4 .Utf8 .BeginUtf8 ]
  | .Escape =>
    [ ent 0x00 0x17 .Anywhere .Execute,
      ent 0x19 0x19 .Anywhere .Execute,
      ent 0x1c 0x1f .Anywhere .Execute,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x20 0x2f .EscapeIntermediate .Collect,
      ent 0x30 0x4f .Ground .EscDispatch,
      ent 0x51 0x57 .Ground .EscDispatch,
      ent 0x59 0x59 .Ground .EscDispatch,
      ent 0x5a 0x5a .Ground .EscDispatch,
      ent 0x5c 0x5c .Ground .EscDispatch,
      ent 0x60 0x7e .Ground .EscDispatch,
      ent 0x5b 0x5b .CsiEntry .Nop,
      ent 0x5d 0x5d .OscString .Nop,
      ent 0x50 0x50 .DcsEntry .Nop,
      ent 0x58 0x58 .SosPmApcString .Nop,
      ent 0x5e 0x5e .SosPmApcString .Nop,
      ent 0x5f 0x5f .SosPmApcString .Nop ]
  | .EscapeIntermediate =>
    [ ent 0x00 0x17 .Anywhere .Execute,
      ent 0x19 0x19 .Anywhere .Execute,
      ent 0x1c 0x1f .Anywhere .Execute,
      ent 0x20 0x2f .Anywhere .Collect,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x30 0x7e .Ground .EscDispatch ]
  | .CsiEntry =>
    [ ent 0x00 0x17 .Anywhere .Execute,
      ent 0x19 0x19 .Anywhere .Execute,
      ent 0x1c 0x1f .Anywhere .Execute,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x20 0x2f .CsiIntermediate .Collect,
      ent 0x30 0x39 .CsiParam .Param,
      ent 0x3a 0x3b .CsiParam .Param,
      ent 0x3c 0x3f .CsiParam .Collect,
      ent 0x40 0x7e .Ground .CsiDispatch ]
  | .CsiIgnore =>
    [ ent 0x00 0x17 .Anywhere .Execute,
      ent 0x19 0x19 .Anywhere .Execute,
      ent 0x1c 0x1f .Anywhere .Execute,
      ent 0x20 0x3f .Anywhere .Ignore,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x40 0x7e .Ground .Nop ]
  | .CsiParam =>
    [ ent 0x00 0x17 .Anywhere .Execute,
      ent 0x19 0x19 .Anywhere .Execute,
      ent 0x1c 0x1f .Anywhere .Execute,
      ent 0x30 0x39 .Anywhere .Param,
      ent 0x3a 0x3b .Anywhere .Param,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x3c 0x3f .CsiIgnore .Nop,
      ent 0x20 0x2f .CsiIntermediate .Collect,
      ent 0x40 0x7e .Ground .CsiDispatch ]
  | .CsiIntermediate =>
    [ ent 0x00 0x17 .Anywhere .Execute,
      ent 0x19 0x19 .Anywhere .Execute,
      ent 0x1c 0x1f .Anywhere .Execute,
      ent 0x20 0x2f .Anywhere .Collect,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x30 0x3f .CsiIgnore .Nop,
      ent 0x40 0x7e .Ground .CsiDispatch ]
  | .DcsEntry =>
    [ ent 0x00 0x17 .Anywhere .Ignore,
      ent 0x19 0x19 .Anywhere .Ignore,
      ent 0x1c 0x1f .Anywhere .Ignore,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x20 0x2f .DcsIntermediate .Collect,
      ent 0x30 0x39 .DcsParam .Param,
      ent 0x3a 0x3b .DcsParam .Param,
      ent 0x3c 0x3f .DcsParam .Collect,
      ent 0x40 0x7e .DcsPassthrough .Nop ]
  | .DcsIntermediate =>
    [ ent 0x00 0x17 .Anywhere .Ignore,
      ent 0x19 0x19 .Anywhere .Ignore,
      ent 0x1c 0x1f .Anywhere .Ignore,
      ent 0x20 0x2f .Anywhere .Collect,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x30 0x3f .DcsIgnore .Nop,
      ent 0x40 0x7e .DcsPassthrough .Nop ]
  | .DcsIgnore =>
    [ ent 0x00 0x17 .Anywhere .Ignore,
      ent 0x19 0x19 .Anywhere .Ignore,
      ent 0x1c 0x1f .Anywhere .Ignore,
      ent 0x20 0x7f .Anywhere .Ignore,
      ent 0x9c 0x9c .Ground .Nop ]
  | .DcsParam =>
    [ ent 0x00 0x17 .Anywhere .Ignore,
      ent 0x19 0x19 .Anywhere .Ignore,
      ent 0x1c 0x1f .Anywhere .Ignore,
      ent 0x30 0x39 .Anywhere .Param,
      ent 0x3a 0x3b .Anywhere .Param,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x3c 0x3f .DcsIgnore .Nop,
      ent 0x20 0x2f .DcsIntermediate .Collect,
      ent 0x40 0x7e .DcsPassthrough .Nop ]
  | .DcsPassthrough =>
    [ ent 0x00 0x17 .Anywhere .Put,
      ent 0x19 0x19 .Anywhere .Put,
      ent 0x1c 0x1f .Anywhere .Put,
      ent 0x20 0x7e .Anywhere .Put,
      ent 0x7f 0x7f .Anywhere .Ignore,
      ent 0x9c 0x9c .Ground .Nop ]
  | .SosPmApcString =>
    [ ent 0x00 0x17 .Anywhere .Ignore,
      ent 0x19 0x19 .Anywhere .Ignore,
      ent 0x1c 0x1f .Anywhere .Ignore,
      ent 0x20 0x7f .Anywhere .Ignore,
      ent 0x9c 0x9c .Ground .Nop ]
  | .OscString =>
    [ ent 0x00 0x06 .Anywhere .Ignore,
      ent 0x07 0x07 .Ground .Nop,
      ent 0x08 0x17 .Anywhere .Ignore,
      ent 0x19 0x19 .Anywhere .Ignore,
      ent 0x1c 0x1f .Anywhere .Ignore,
      ent 0x20 0xff .Anywhere .OscPut ]
  | .Utf8 => []

/-- The macro's entry for `(s, b)`, if any. Later lines win, as in the macro expansion
(assignments in source order); the input has no overlapping ranges. -/
def rowLookup (s : State) (b : Nat) : Option (State × Action) :=
  ((macroRow s).reverse.find? (fun x => decide (x.lo ≤ b ∧ b ≤ x.hi))).map
    (fun x => (x.next, x.act))

/-- Specified transition: the `Anywhere` row is consulted first; otherwise the current
state's row; an unspecified entry means `(Anywhere, Nop)`. A returned `Anywhere` state
means "stay in the current state and run only the action" (`state_change` docs). -/
def specTransition (s : State) (b : Nat) : State × Action :=
  match rowLookup .Anywhere b with
  | some r => r
  | none => (rowLookup s b).getD (.Anywhere, .Nop)

/-- Documented discriminants of `State` (`Anywhere = 0` … `Utf8 = 15`). -/
def stateOfNat : Nat → Option State
  | 0 => some .Anywhere | 1 => some .CsiEntry | 2 => some .CsiIgnore
  | 3 => some .CsiIntermediate | 4 => some .CsiParam | 5 => some .DcsEntry
  | 6 => some .DcsIgnore | 7 => some .DcsIntermediate | 8 => some .DcsParam
  | 9 => some .DcsPassthrough | 10 => some .Escape | 11 => some .EscapeIntermediate
  | 12 => some .Ground | 13 => some .OscString | 14 => some .SosPmApcString
  | 15 => some .Utf8 | _ => none

/-- Documented discriminants of `Action` (`Nop = 0` … `BeginUtf8 = 15`). -/
def actionOfNat : Nat → Option Action
  | 0 => some .Nop | 1 => some .Clear | 2 => some .Collect | 3 => some .CsiDispatch
  | 4 => some .EscDispatch | 5 => some .Execute | 6 => some .Hook | 7 => some .Ignore
  | 8 => some .OscEnd | 9 => some .OscPut | 10 => some .OscStart | 11 => some .Param
  | 12 => some .Print | 13 => some .Put | 14 => some .Unhook | 15 => some .BeginUtf8
  | _ => none

/-! ## 2. Params abstraction (same definitions as the default profile) -/

def groupStart (gs : List (List Nat)) (i : Nat) : Nat :=
  ((gs.take i).map List.length).sum

def totalValues (gs : List (List Nat)) : Nat := (gs.map List.length).sum

/-- See the default profile: `p` stores the parameter groups `gs`. -/
def ParamsRepr (p : params.Params) (gs : List (List Nat)) : Prop :=
  (∀ g ∈ gs, g ≠ []) ∧
  p.len.val = totalValues gs ∧
  p.len.val ≤ 32 ∧
  (p.params.val.take p.len.val).map (·.val) = gs.flatten ∧
  (∀ i g, gs[i]? = some g →
    (p.subparams.val[groupStart gs i]?).map (·.val) = some g.length)

/-- `ParamsRepr` plus the open-group counter `k` (values of the last group still open for
subparameters; `0` when all groups are closed). -/
def ParamsOpen (p : params.Params) (gs : List (List Nat)) (k : Nat) : Prop :=
  ParamsRepr p gs ∧ p.current_subparams.val = k ∧
  (k ≠ 0 → (gs.getLast?).map List.length = some k)

def IterAt (it : params.ParamsIter) (gs : List (List Nat)) (k : Nat) : Prop :=
  ParamsRepr it.params gs ∧ k ≤ gs.length ∧ it.index.val = groupStart gs k

/-! ## 3. Abstract parser state -/

/-- Abstract parser state.
* `state`: current state of the vt100.net machine (never `Anywhere`).
* `intermediates`: collected intermediate/private-marker bytes (at most 2).
* `ignoring`: the ignore flag passed to dispatches.
* `groups`, `openLen`: collected parameter groups; the last `openLen` values form a group
  still open for subparameters (`0`: none open).
* `param`: decimal accumulator of the parameter being read.
* `oscFields`, `oscCur`: completed OSC fields (at most 16) and the bytes of the current
  field.
* `utf8`: the character accumulator. -/
structure Model (C : Type) where
  state : State
  intermediates : List Nat
  ignoring : Bool
  groups : List (List Nat)
  openLen : Nat
  param : Nat
  oscFields : List (List Nat)
  oscCur : List Nat
  utf8 : C

/-- Initial abstract state for an accumulator value `c0`. -/
def initModel {C : Type} (c0 : C) : Model C :=
  { state := .Ground, intermediates := [], ignoring := false, groups := [], openLen := 0,
    param := 0, oscFields := [], oscCur := [], utf8 := c0 }

/-- OSC storage represents `fields` (completed) followed by `cur` (current field). -/
def OscRepr {C : Type} (p : Parser C) (fields : List (List Nat)) (cur : List Nat) : Prop :=
  p.osc_num_params.val = fields.length ∧ fields.length ≤ 16 ∧
  p.osc_raw.val.map (·.val) = fields.flatten ++ cur ∧
  ∀ i f, fields[i]? = some f →
    (p.osc_params.val[i]?).map (fun q => (q.1.val, q.2.val))
      = some (groupStart fields i, groupStart fields i + f.length)

/-- Abstraction and representation invariant of `Parser C`. -/
def Abs {C : Type} (p : Parser C) (m : Model C) : Prop :=
  p.state = m.state ∧ m.state ≠ .Anywhere ∧
  p.intermediate_idx.val = m.intermediates.length ∧ m.intermediates.length ≤ 2 ∧
  (p.intermediates.val.take m.intermediates.length).map (·.val) = m.intermediates ∧
  ParamsOpen p.params m.groups m.openLen ∧
  p.param.val = m.param ∧
  OscRepr p m.oscFields m.oscCur ∧
  p.ignoring = m.ignoring ∧
  p.utf8_parser = m.utf8

/-! ## 4. Performer calls and the one-byte step -/

/-- Specified performer call. Bytes and values are natural numbers; `hook` and
`csiDispatch` carry the parameter-group view. -/
inductive Call where
  | print (c : Char)
  | execute (b : Nat)
  | hook (groups : List (List Nat)) (intermediates : List Nat) (ignore : Bool) (b : Nat)
  | put (b : Nat)
  | unhook
  | oscDispatch (fields : List (List Nat)) (bellTerminated : Bool)
  | csiDispatch (groups : List (List Nat)) (intermediates : List Nat) (ignore : Bool) (b : Nat)
  | escDispatch (intermediates : List Nat) (ignore : Bool) (b : Nat)

/-- A call as made on a `Perform` instance in the generated model. -/
inductive ActualCall where
  | print (c : Char)
  | execute (b : Std.U8)
  | hook (p : params.Params) (intermediates : Slice Std.U8) (ignore : Bool) (b : Std.U8)
  | put (b : Std.U8)
  | unhook
  | oscDispatch (fields : Slice (Slice Std.U8)) (bellTerminated : Bool)
  | csiDispatch (p : params.Params) (intermediates : Slice Std.U8) (ignore : Bool) (b : Std.U8)
  | escDispatch (intermediates : Slice Std.U8) (ignore : Bool) (b : Std.U8)

def bytesOf (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- An actual call matches a specified call: same method, same scalar arguments, the
`Params` argument stores the specified groups, slices hold the specified bytes. -/
def ActualCall.Matches : ActualCall → Call → Prop
  | .print c, .print c' => c = c'
  | .execute b, .execute b' => b.val = b'
  | .hook p s i b, .hook gs is i' b' => ParamsRepr p gs ∧ bytesOf s = is ∧ i = i' ∧ b.val = b'
  | .put b, .put b' => b.val = b'
  | .unhook, .unhook => True
  | .oscDispatch fs bell, .oscDispatch fields bell' =>
      fs.val.map bytesOf = fields ∧ bell = bell'
  | .csiDispatch p s i b, .csiDispatch gs is i' b' =>
      ParamsRepr p gs ∧ bytesOf s = is ∧ i = i' ∧ b.val = b'
  | .escDispatch s i b, .escDispatch is i' b' => bytesOf s = is ∧ i = i' ∧ b.val = b'
  | _, _ => False

def AllMatch : List ActualCall → List Call → Prop
  | [], [] => True
  | a :: rest, c :: cs => a.Matches c ∧ AllMatch rest cs
  | _, _ => False

/-- Run one actual call on a performer. -/
def ActualCall.run {P : Type} (perf : Perform P) (x : P) : ActualCall → Result P
  | .print c => perf.print x c
  | .execute b => perf.execute x b
  | .hook p s i b => perf.hook x p s i b
  | .put b => perf.put x b
  | .unhook => perf.unhook x
  | .oscDispatch fs bell => perf.osc_dispatch x fs bell
  | .csiDispatch p s i b => perf.csi_dispatch x p s i b
  | .escDispatch s i b => perf.esc_dispatch x s i b

/-- Replay calls in order; a failing or diverging call stops the replay. -/
def replay {P : Type} (perf : Perform P) (x : P) : List ActualCall → Result P
  | [] => ok x
  | a :: rest => do
    let y ← a.run perf x
    replay perf y rest

/-- Saturating decimal accumulation into a `u16`. -/
def satDecimal (acc d : Nat) : Nat := min 65535 (10 * acc + d)

/-- Append a value to the last group (creating it if there is none). -/
def appendToLast (gs : List (List Nat)) (v : Nat) : List (List Nat) :=
  gs.dropLast ++ [(gs.getLast?.getD []) ++ [v]]

section Step
variable {C : Type}

/-- Store the current parameter and close its group (`;` and dispatch). -/
def closeValue (m : Model C) : Model C :=
  { m with
    groups := if m.openLen = 0 then m.groups ++ [[m.param]] else appendToLast m.groups m.param,
    openLen := 0 }

/-- Store the current parameter and keep its group open for subparameters (`:`). -/
def extendValue (m : Model C) : Model C :=
  { m with
    groups := if m.openLen = 0 then m.groups ++ [[m.param]] else appendToLast m.groups m.param,
    openLen := m.openLen + 1 }

/-- Before `hook`/`csi_dispatch`: store the last parameter, or set the ignore flag if 32
values are already stored. -/
def finishParams (m : Model C) : Model C :=
  if totalValues m.groups = 32 then { m with ignoring := true } else closeValue m

def clearPure (m : Model C) : Model C :=
  { m with intermediates := [], ignoring := false, param := 0, groups := [], openLen := 0 }

def hookPure (m : Model C) (b : Nat) : List Call × Model C :=
  let m' := finishParams m
  ([.hook m'.groups m'.intermediates m'.ignoring b], m')

def oscStartPure (m : Model C) : Model C := { m with oscFields := [], oscCur := [] }

/-- `osc_end`: close the current field unless 16 fields are complete, then dispatch;
`bellTerminated` is `b = 0x07`. -/
def oscEndPure (m : Model C) (b : Nat) : List Call × Model C :=
  let room := decide (m.oscFields.length < 16)
  let fields := if room then m.oscFields ++ [m.oscCur] else m.oscFields
  let cur := if room then [] else m.oscCur
  ([.oscDispatch fields (decide (b = 0x07))], { m with oscFields := fields, oscCur := cur })

/-- Use of the accumulator's result `o` (`none`: the accumulator was not called).
Returns calls, model and whether a character was produced. -/
def accumulate (m : Model C) (o : Option (Option Char × C)) : List Call × Model C × Bool :=
  match o with
  | some (some c, c') => ([.print c], { m with utf8 := c' }, true)
  | some (none, c') => ([], { m with utf8 := c' }, false)
  | none => ([], m, false)

/-- One vt100.net action. The Boolean reports a character produced by `BeginUtf8`. -/
def actionPure (m : Model C) (a : Action) (b : Nat) (o : Option (Option Char × C)) :
    List Call × Model C × Bool :=
  match a with
  | .Nop => ([], m, false)
  | .Ignore => ([], m, false)
  | .Print => ([.print (Char.ofNat b)], m, false)
  | .Execute => ([.execute b], m, false)
  | .Put => ([.put b], m, false)
  | .Unhook => ([.unhook], m, false)
  | .Hook => let r := hookPure m b; (r.1, r.2, false)
  | .CsiDispatch =>
    let m' := finishParams m
    ([.csiDispatch m'.groups m'.intermediates m'.ignoring b], m', false)
  | .EscDispatch => ([.escDispatch m.intermediates m.ignoring b], m, false)
  | .Collect =>
    if m.intermediates.length = 2 then ([], { m with ignoring := true }, false)
    else ([], { m with intermediates := m.intermediates ++ [b] }, false)
  | .Param =>
    if totalValues m.groups = 32 then ([], { m with ignoring := true }, false)
    else if b = 0x3b then ([], { closeValue m with param := 0 }, false)
    else if b = 0x3a then ([], { extendValue m with param := 0 }, false)
    else ([], { m with param := satDecimal m.param (b - 0x30) }, false)
  | .Clear => ([], clearPure m, false)
  | .OscStart => ([], oscStartPure m, false)
  | .OscPut =>
    if b = 0x3b then
      if m.oscFields.length < 16 then
        ([], { m with oscFields := m.oscFields ++ [m.oscCur], oscCur := [] }, false)
      else ([], m, false)
    else ([], { m with oscCur := m.oscCur ++ [b] }, false)
  | .OscEnd => let r := oscEndPure m b; (r.1, r.2, false)
  | .BeginUtf8 => accumulate m o

/-- Exit action of the state being left. -/
def exitPure (m : Model C) (b : Nat) : List Call × Model C :=
  match m.state with
  | .DcsPassthrough => ([.unhook], m)
  | .OscString => oscEndPure m b
  | _ => ([], m)

/-- Entry action of the state being entered. -/
def entryPure (s : State) (m : Model C) (b : Nat) : List Call × Model C :=
  match s with
  | .CsiEntry => ([], clearPure m)
  | .DcsEntry => ([], clearPure m)
  | .Escape => ([], clearPure m)
  | .DcsPassthrough => hookPure m b
  | .OscString => ([], oscStartPure m)
  | _ => ([], m)

/-- Does the step for byte `b` call the accumulator? (`Utf8` state, or `BeginUtf8`.) -/
def needsAdd (m : Model C) (b : Nat) : Bool :=
  match m.state with
  | .Utf8 => true
  | s => decide ((specTransition s b).2 = .BeginUtf8)

/-- Specified calls and next model for one byte, given the accumulator result `o`.
* `Utf8`: the byte goes to the accumulator; a produced character is printed and the
  parser returns to `Ground`; otherwise it stays in `Utf8`.
* Otherwise, `specTransition`: on `Anywhere` only the action runs; on a state change the
  exit action of the old state, the transition action and the entry action of the new
  state run in this order (vt100.net), and the new state is assumed — except that a
  character completed by `BeginUtf8` returns the parser to `Ground` (natural contract,
  design point 3). -/
def specPure (m : Model C) (b : Nat) (o : Option (Option Char × C)) : List Call × Model C :=
  match m.state with
  | .Utf8 =>
    let (cs, m1, produced) := accumulate m o
    (cs, if produced then { m1 with state := .Ground } else m1)
  | s =>
    let (nx, a) := specTransition s b
    match nx with
    | .Anywhere =>
      let (cs, m1, produced) := actionPure m a b o
      (cs, if produced then { m1 with state := .Ground } else m1)
    | nx =>
      let (c1, m1) := exitPure m b
      let (c2, m2, produced) := actionPure m1 a b o
      let (c3, m3) := entryPure nx m2 b
      (c1 ++ c2 ++ c3, { m3 with state := if produced then .Ground else nx })

/-- Same as `specPure`, but a character completed by `BeginUtf8` leaves the parser in
`Utf8` (what the release code does). Used only by the restricted variant below to
locate the difference; it is not a contract. -/
def specPureRelease (m : Model C) (b : Nat) (o : Option (Option Char × C)) :
    List Call × Model C :=
  match m.state with
  | .Utf8 => specPure m b o
  | s =>
    let (nx, a) := specTransition s b
    match nx with
    | .Anywhere => specPure m b o
    | nx =>
      let (c1, m1) := exitPure m b
      let (c2, m2, _) := actionPure m1 a b o
      let (c3, m3) := entryPure nx m2 b
      (c1 ++ c2 ++ c3, { m3 with state := nx })

/-- The accumulator call of the step (if any). -/
def addStep (acc : CharAccumulator C) (m : Model C) (b : Std.U8) :
    Result (Option (Option Char × C)) :=
  if needsAdd m b.val then do
    let r ← acc.add m.utf8 b
    ok (some r)
  else ok none

end Step

/-- `res` is the result of: call the accumulator if the step needs it (`addStep`), then
replay calls matching `spec o` and return a parser abstracting to the model of `spec o`. -/
def StepRealizes {C P : Type} (acc : CharAccumulator C) (perf : Perform P) (m : Model C)
    (x : P) (b : Std.U8) (spec : Option (Option Char × C) → List Call × Model C)
    (res : Result (Parser C × P)) : Prop :=
  ∃ F : Option (Option Char × C) → List ActualCall × Parser C,
    (∀ o, addStep acc m b = ok o →
      AllMatch (F o).1 (spec o).1 ∧ Abs (F o).2 (spec o).2) ∧
    res = (do
      let o ← addStep acc m b
      let y ← replay perf x (F o).1
      ok ((F o).2, y))

/-- `state_change` returns `specTransition` for every state (including `Anywhere` and
`Utf8`) and every byte. -/
def StateChange_spec : Prop :=
  ∀ (s : State) (b : Std.U8), state.state_change s b = ok (specTransition s b.val)

/-- `TryFrom<u8> for State`: `Ok` with the documented discriminant order for `0..=15`,
`Err(raw)` otherwise. -/
def State_try_from_spec : Prop :=
  ∀ raw : Std.U8, state.definitions.State.Insts.CoreConvertTryFromU8U8.try_from raw =
    ok (match stateOfNat raw.val with
        | some s => core.result.Result.Ok s
        | none => core.result.Result.Err raw)

/-- `TryFrom<u8> for Action`, as for `State`. -/
def Action_try_from_spec : Prop :=
  ∀ raw : Std.U8, state.definitions.Action.Insts.CoreConvertTryFromU8U8.try_from raw =
    ok (match actionOfNat raw.val with
        | some a => core.result.Result.Ok a
        | none => core.result.Result.Err raw)

/-! ### Params iteration -/

/-- `Params::iter` returns an iterator over the given value positioned before the first
group. -/
def Params_iter_spec : Prop :=
  ∀ p gs, ParamsRepr p gs →
    ∃ it, params.Params.iter p = ok it ∧ it.params = p ∧ IterAt it gs 0

/-- `IntoIterator for &Params` is `iter`. -/
def Params_into_iter_spec : Prop :=
  ∀ p gs, ParamsRepr p gs →
    ∃ it, SharedAParams.Insts.CoreIterTraitsCollectIntoIteratorSharedASliceU16ParamsIter.into_iter p = ok it ∧ it.params = p ∧ IterAt it gs 0

end AnstyleParseAdaptedSpec
