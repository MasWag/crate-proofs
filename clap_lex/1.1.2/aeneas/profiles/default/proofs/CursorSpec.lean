import ClapLex

open Aeneas Aeneas.Std

namespace clap_lex

def signed64 (value : Nat) : Int :=
  if value < 2^63 then value else (value : Int) - 2^64

def seekPosition (length current : Nat) (position : core.io.seek.SeekFrom) : Nat :=
  min length <|
    match position with
    | .Start offset => offset.val
    | .End offset => (max 0 (min (2^63 - 1) (signed64 length + offset.val))).toNat
    | .Current offset => (max 0 (min (2^63 - 1) (signed64 current + offset.val))).toNat

end clap_lex
