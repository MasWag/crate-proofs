/-
  Shared observation definitions linking the Aeneas model of sha1_smol to the
  independent specification `Sha1Spec`. These are definitions only (no proof
  content); every public contract theorem is stated in terms of them.
-/
import Sha1Smol
import Sha1Spec

namespace Sha1Proofs
open Aeneas Aeneas.Std Result
open sha1_smol Sha1Spec

/-- Observed bytes of a byte slice. -/
def bytesOf (x : Slice Std.U8) : List Sha1Spec.Byte := x.val.map (·.bv)

/-- The five chaining words of a `Sha1State`, in index order. -/
def stateWords (s : Sha1State) : List Sha1Spec.Word := s.state.val.map (·.bv)

/-- `Rep(s, m)` of the specification: the raw hasher fields represent "has
    absorbed exactly the message `m`" (stale buffer bytes unconstrained). -/
def Rep (s : Sha1) (m : List Sha1Spec.Byte) : Prop :=
  Absorbed (stateWords s.state) s.len.val s.blocks.len.val
    (s.blocks.block.val.map (·.bv)) m

/-- Helper obligation (spec, "Sha1State::process ... is total for every state
    and every block; the new state is `compress H block`"), stated for the
    adapted body `process_adapted` (index loop instead of `iter_mut().enumerate()`). -/
def ProcessCorrect : Prop :=
  ∀ (s : Sha1State) (H : HashValue) (block : Array Std.U8 64#usize),
    stateWords s = H.toList →
    ∃ s', adapted.Sha1State.process_adapted s block = ok s' ∧
      stateWords s' = (compress H (block.val.map (·.bv))).toList

end Sha1Proofs
