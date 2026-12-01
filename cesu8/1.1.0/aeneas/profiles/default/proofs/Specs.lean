import Std

namespace Cesu8.Spec

inductive Variant where
  | standard
  | java
  deriving DecidableEq

/-- Expected sequence width for an initial octet. Zero designates an invalid lead. -/
def width (b : Nat) : Nat :=
  if b < 0x80 then 1
  else if 0xC2 ≤ b ∧ b ≤ 0xDF then 2
  else if 0xE0 ≤ b ∧ b ≤ 0xEF then 3
  else if 0xF0 ≤ b ∧ b ≤ 0xF4 then 4
  else 0

def cont (n : Nat) : Nat := 0x80 + n % 64

/-- Encode one UTF-16 code unit, including surrogate code units. -/
def unitBytes (u : Nat) : List Nat :=
  if u < 0x80 then [u]
  else if u < 0x800 then [0xC0 + u / 64, cont u]
  else [0xE0 + u / 4096, cont (u / 64), cont u]

def surrogateUnit (second third : Nat) : Nat :=
  0xD000 + 64 * (second % 64) + third % 64

def pairScalar (high low : Nat) : Nat :=
  0x10000 + 1024 * (high - 0xD800) + (low - 0xDC00)

def utf8Scalar (c : Nat) : List Nat :=
  if c < 0x10000 then unitBytes c
  else [0xF0 + c / 262144, cont (c / 4096), cont (c / 64), cont c]

def encodeScalar (v : Variant) (c : Nat) : List Nat :=
  if v = .java ∧ c = 0 then [0xC0, 0x80]
  else if c < 0x10000 then unitBytes c
  else
    let d := c - 0x10000
    unitBytes (0xD800 + d / 1024) ++ unitBytes (0xDC00 + d % 1024)

abbrev Text := List Char

def utf8 (s : Text) : List Nat := s.flatMap (fun c => utf8Scalar c.toNat)

def encode (v : Variant) (s : Text) : List Nat :=
  s.flatMap (fun c => encodeScalar v c.toNat)

def compatible (v : Variant) (s : Text) : Prop :=
  ∀ c ∈ s, c.toNat < 0x10000 ∧ (v = .java → c.toNat ≠ 0)

inductive Storage where
  | borrowed
  | owned
  deriving DecidableEq

/-- Copied bytes and the observable allocation branch for a successful encoder. -/
def encoderResult (v : Variant) (s : Text) (k : Storage) (bytes : List Nat) : Prop :=
  bytes = encode v s ∧ (k = .borrowed ↔ compatible v s)

/-- Canonical CESU-8 or Java modified UTF-8. The error clause excludes every possible text. -/
def strictResult (v : Variant) (bytes : List Nat) (out : Option Text) : Prop :=
  match out with
  | some s => bytes = encode v s
  | none => ∀ s, bytes ≠ encode v s

/-- Release contract, including the whole-input UTF-8 fast path and Cow variant. -/
def releaseResult (v : Variant) (bytes : List Nat) (out : Option (Storage × Text)) : Prop :=
  match out with
  | some (.borrowed, s) => bytes = utf8 s
  | some (.owned, s) => (∀ t, bytes ≠ utf8 t) ∧ bytes = encode v s
  | none => (∀ s, bytes ≠ utf8 s) ∧ (∀ s, bytes ≠ encode v s)

/-- Expansion over ordinary UTF-8, measured independently of the encoded bytes. -/
def expansion (v : Variant) (s : Text) : Nat :=
  2 * (s.filter (fun c => c.toNat ≥ 0x10000)).length +
    (if v = .java then (s.filter (fun c => c.toNat = 0)).length else 0)

def encodedSize (v : Variant) (s : Text) : Nat := (utf8 s).length + expansion v s

/-- Slice and Vec<u8> allocation sizes for a target with a positive pointer width. -/
def fitsByteObject (pointerBits n : Nat) : Prop :=
  0 < pointerBits ∧ n < 2 ^ (pointerBits - 1)

/-- The conversion followed by the release decoder must recover the original text
    and use exactly the storage branch determined by compatibility. -/
def roundTripResult (v : Variant) (s : Text) (out : Option (Storage × Text)) : Prop :=
  ∃ k, out = some (k, s) ∧ (k = .borrowed ↔ compatible v s)

/-- Fallback decoder observation. The caller discards partial progress on rejection. -/
def fallbackResult (v : Variant) (input initial finalBytes remaining : List Nat)
    (accepted : Bool) : Prop :=
  if accepted then
    ∃ s, input = encode v s ∧ finalBytes = initial ++ utf8 s ∧ remaining = []
  else
    ∀ s, input ≠ encode v s

end Cesu8.Spec
