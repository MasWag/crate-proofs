import Std

namespace Utf8Iter.Spec

/-- Byte positions are measured in the original input. -/
structure Token where
  start : Nat
  bytes : List UInt8
  scalar : Option Nat
  deriving Repr, DecidableEq

def between (x lo hi : Nat) : Bool := lo ≤ x && x ≤ hi

/-- Number of bytes required by a legal leading byte. -/
def width (lead : Nat) : Option Nat :=
  if lead ≤ 0x7f then some 1
  else if between lead 0xc2 0xdf then some 2
  else if between lead 0xe0 0xef then some 3
  else if between lead 0xf0 0xf4 then some 4
  else none

def allowedSecond (lead byte : Nat) : Bool :=
  match lead with
  | 0xe0 => between byte 0xa0 0xbf
  | 0xed => between byte 0x80 0x9f
  | 0xf0 => between byte 0x90 0xbf
  | 0xf4 => between byte 0x80 0x8f
  | _ => between byte 0x80 0xbf

def scalarValue (lead n : Nat) (continuations : List UInt8) : Nat :=
  let payload := if n = 1 then lead else lead % (2 ^ (7 - n))
  continuations.foldl (fun acc byte => 64 * acc + byte.toNat % 64) payload

def continuations (lead : Nat) (candidates : List UInt8) : List UInt8 :=
  match candidates with
  | [] => []
  | b :: bs =>
    if allowedSecond lead b.toNat then
      b :: bs.takeWhile (fun x => between x.toNat 0x80 0xbf)
    else []

/-- Width and optional scalar of the first token in a nonempty input. -/
def first (lead : UInt8) (rest : List UInt8) : Nat × Option Nat :=
  match width lead.toNat with
  | none => (1, none)
  | some n =>
    let prefixBytes := continuations lead.toNat (rest.take (n - 1))
    let consumed := 1 + prefixBytes.length
    (consumed, if consumed = n then some (scalarValue lead.toNat n prefixBytes) else none)

def partitionFrom (pos : Nat) (input : List UInt8) : List Token :=
  match input with
  | [] => []
  | b :: bs =>
    let (n, cp) := first b bs
    { start := pos, bytes := b :: bs.take (n - 1), scalar := cp } ::
      partitionFrom (pos + n) (bs.drop (n - 1))
termination_by input.length
decreasing_by simp_all [List.length_drop]; omega

def partition (input : List UInt8) := partitionFrom 0 input

def replacement (t : Token) : Nat := t.scalar.getD 0xfffd

/-- Failure and decoded U+FFFD have distinct reporting results. -/
def reporting (t : Token) : Except Unit Nat := t.scalar.elim (.error ()) .ok

inductive End where | front | back

/-- The same forward partition supplies both ends, including error spans. -/
def step (side : End) (pending : List Token) : Option (Token × List Token) :=
  match side with
  | .front => pending.head?.map (fun t => (t, pending.drop 1))
  | .back => pending.getLast?.map (fun t => (t, pending.dropLast))

end Utf8Iter.Spec
