import AnstyleParse

/-!
# anstyle-parse 1.0.1, default profile: contracts

Contracts over the Aeneas model of unchanged release bodies
(`Generated/aarch64-apple-darwin/AnstyleParse.lean`). The prose specification is
`../specification.md`. Every contract is a named `def … : Prop`; nothing here is proved.

Models use `Nat` for bytes and parameter values. The relation `ParamsRepr` is the
representation invariant and abstraction of `Params`: a value satisfies it for exactly one
list of parameter groups, and every `Params` reachable through the crate satisfies it.
-/

open Aeneas Aeneas.Std Result anstyle_parse

deriving instance DecidableEq for anstyle_parse.state.definitions.State
deriving instance DecidableEq for anstyle_parse.state.definitions.Action

namespace AnstyleParseSpec

abbrev State := state.definitions.State
abbrev Action := state.definitions.Action

/-! ## Params: observable model -/

/-- Offset of group `i` in the flattened value list. -/
def groupStart (gs : List (List Nat)) (i : Nat) : Nat :=
  ((gs.take i).map List.length).sum

/-- Total number of stored values (parameters and subparameters). -/
def totalValues (gs : List (List Nat)) : Nat := (gs.map List.length).sum

/-- Representation invariant and abstraction of `Params`.

`ParamsRepr p gs` says that `p` stores the parameter groups `gs`: each group is a
parameter followed by its subparameters (nonempty), at most 32 values in total, the
first `len` value slots hold the flattened groups, and the subparameter-count slot at the
start of each group holds the group length. Slots beyond `len` and count slots at
subparameter positions are unconstrained (stale storage). `current_subparams` is not
constrained here; see `ParamsOpen`. -/
def ParamsRepr (p : params.Params) (gs : List (List Nat)) : Prop :=
  (∀ g ∈ gs, g ≠ []) ∧
  p.len.val = totalValues gs ∧
  p.len.val ≤ 32 ∧
  (p.params.val.take p.len.val).map (·.val) = gs.flatten ∧
  (∀ i g, gs[i]? = some g →
    (p.subparams.val[groupStart gs i]?).map (·.val) = some g.length)

/-- `ParamsRepr` plus the open-group counter: `k` is the number of values in the last group
that are still open for further subparameters (`0` when every group is closed). -/
def ParamsOpen (p : params.Params) (gs : List (List Nat)) (k : Nat) : Prop :=
  ParamsRepr p gs ∧ p.current_subparams.val = k ∧
  (k ≠ 0 → (gs.getLast?).map List.length = some k)

/-- A `ParamsIter` positioned before group `k` of `gs`. Reachable iterators are exactly
those created by `Params::iter` and advanced by `next`. -/
def IterAt (it : params.ParamsIter) (gs : List (List Nat)) (k : Nat) : Prop :=
  ParamsRepr it.params gs ∧ k ≤ gs.length ∧ it.index.val = groupStart gs k

/-! ## Params contracts -/

/-- `Params::default` is the empty parameter list with no open group. -/
def Params_default_spec : Prop :=
  ∃ p, params.Params.Insts.CoreDefaultDefault.default = ok p ∧ ParamsOpen p [] 0

/-- `Params::clone` returns an identical value. -/
def Params_clone_spec : Prop :=
  ∀ p : params.Params, params.Params.Insts.CoreCloneClone.clone p = ok p

/-- `Params::len` returns the number of parameters (groups), as its documentation states
("Returns the number of parameters"). Natural reading; suspected violation (the release
returns the number of stored values). -/
def Params_len_counts_parameters : Prop :=
  ∀ p gs, ParamsRepr p gs →
    ∃ n, params.Params.impl.len p = ok n ∧ n.val = gs.length

/-- Alternative reading taken from the private field documentation ("Total number of
parameters and subparameters"). Recorded so the ambiguity can be settled by proof; it is
not a substitute for `Params_len_counts_parameters`. -/
def Params_len_counts_values : Prop :=
  ∀ p gs, ParamsRepr p gs →
    ∃ n, params.Params.impl.len p = ok n ∧ n.val = totalValues gs

/-- `Params::is_empty` holds exactly when there are no parameters. -/
def Params_is_empty_spec : Prop :=
  ∀ p gs, ParamsRepr p gs →
    params.Params.is_empty p = ok (decide (gs = []))

/-- `PartialEq for Params` is extensional: two values are equal exactly when they hold the
same parameter groups (the only state observable through `len`, `iter` and `Debug`).
Suspected violation: the derived implementation also compares stale storage and the
open-group counter. -/
def Params_eq_spec : Prop :=
  ∀ p q gp gq, ParamsRepr p gp → ParamsRepr q gq →
    params.Params.Insts.CoreCmpPartialEqParams.eq p q = ok (decide (gp = gq))

/-- Soundness direction of `Params_eq_spec`: equality implies equal parameter groups. -/
def Params_eq_sound : Prop :=
  ∀ p q gp gq, ParamsRepr p gp → ParamsRepr q gq →
    ∃ r, params.Params.Insts.CoreCmpPartialEqParams.eq p q = ok r ∧
      (r = true → gp = gq)

/-- `ParamsIter::next` yields the next parameter group (a parameter with its
subparameters) and then `None` forever, without changing the borrowed `Params`. -/
def ParamsIter_next_spec : Prop :=
  ∀ it gs k, IterAt it gs k →
    ∃ r, params.ParamsIter.Insts.CoreIterTraitsIteratorIteratorSharedASliceU16.next it = ok r ∧
      r.2.params = it.params ∧
      match gs[k]? with
      | some g => ∃ s, r.1 = some s ∧ s.val.map (·.val) = g ∧ IterAt r.2 gs (k + 1)
      | none => r.1 = none ∧ IterAt r.2 gs k

/-- `ParamsIter::size_hint` satisfies the `Iterator::size_hint` contract: the lower bound
does not exceed, and the upper bound (if any) is not below, the number of items that `next`
will still yield (`gs.length - k`). Suspected violation when subparameters are present. -/
def ParamsIter_size_hint_spec : Prop :=
  ∀ it gs k, IterAt it gs k →
    ∃ lo hi,
      params.ParamsIter.Insts.CoreIterTraitsIteratorIteratorSharedASliceU16.size_hint it
        = ok (lo, hi) ∧
      lo.val ≤ gs.length - k ∧
      ∀ u, hi = some u → gs.length - k ≤ u.val

/-! ## State, Action, AsciiParser derives -/

def State_default_spec : Prop :=
  state.definitions.State.Insts.CoreDefaultDefault.default = ok .Ground

def State_clone_spec : Prop :=
  ∀ s : State, state.definitions.State.Insts.CoreCloneClone.clone s = ok s

def State_eq_spec : Prop :=
  ∀ s t : State, state.definitions.State.Insts.CoreCmpPartialEqState.eq s t = ok (decide (s = t))

def Action_default_spec : Prop :=
  state.definitions.Action.Insts.CoreDefaultDefault.default = ok .Nop

def Action_clone_spec : Prop :=
  ∀ a : Action, state.definitions.Action.Insts.CoreCloneClone.clone a = ok a

def Action_eq_spec : Prop :=
  ∀ a b : Action,
    state.definitions.Action.Insts.CoreCmpPartialEqAction.eq a b = ok (decide (a = b))

def AsciiParser_default_spec : Prop :=
  AsciiParser.Insts.CoreDefaultDefault.default = ok ()

def AsciiParser_clone_spec : Prop :=
  ∀ a : AsciiParser, AsciiParser.Insts.CoreCloneClone.clone a = ok a

def AsciiParser_eq_spec : Prop :=
  ∀ a b : AsciiParser, AsciiParser.Insts.CoreCmpPartialEqAsciiParser.eq a b = ok true

/-! ## Parser: Clone -/

/-- `Clone for Parser<C>` returns an identical parser whenever `C::clone` returns an
identical value. -/
def Parser_clone_spec : Prop :=
  ∀ {C : Type} (cl : core.clone.Clone C), (∀ c, cl.clone c = ok c) →
    ∀ p : Parser C, Parser.Insts.CoreCloneClone.clone cl p = ok p

/-! ## Sanity checks of the model (not contracts) -/

example : groupStart [[1, 2], [3], [4, 5, 6]] 2 = 3 := by decide
example : totalValues [[1, 2], [3], [4, 5, 6]] = 6 := by decide

end AnstyleParseSpec
