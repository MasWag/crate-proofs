import Std

namespace Cesu8.IndexedSpec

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

/-- The indexed scanner tests for four-byte UTF-8 leaders and, in Java mode,
    literal NUL. Its byte-level behavior is defined even for malformed input. -/
def byteCompatible (v : Variant) (bytes : List Nat) : Prop :=
  ∀ b ∈ bytes, (b < 0xF0 ∨ 0xF4 < b) ∧ (v = .java → b ≠ 0)

def asciiInput (bytes : List Nat) : Prop := ∀ b ∈ bytes, b < 0x80

def cont (n : Nat) : Nat := 0x80 + n % 64

/-- Shortest CESU-8 bytes of one UTF-16 code unit, including a surrogate. -/
def unitBytes (u : Nat) : List Nat :=
  if u < 0x80 then [u]
  else if u < 0x800 then [0xC0 + u / 64, cont u]
  else [0xE0 + u / 4096, cont (u / 64), cont u]

/-- Canonical UTF-8 for a scalar in the range U+10000 to U+10FFFF. -/
def utf8Four (c : Nat) : List Nat :=
  [0xF0 + c / 262144, cont (c / 4096), cont (c / 64), cont c]

def surrogateUnit (second third : Nat) : Nat :=
  0xD000 + 64 * (second % 64) + third % 64

def pairScalar (high low : Nat) : Nat :=
  0x10000 + 1024 * (high - 0xD800) + (low - 0xDC00)

/-- Canonical CESU-8 of a supplementary scalar via its two UTF-16 units. -/
def cesuSurrogates (c : Nat) : List Nat :=
  let d := c - 0x10000
  unitBytes (0xD800 + d / 1024) ++ unitBytes (0xDC00 + d % 1024)

def utf8Scalar (c : Nat) : List Nat :=
  if c < 0x10000 then unitBytes c else utf8Four c

def encodeScalar (v : Variant) (c : Nat) : List Nat :=
  if v = .java ∧ c = 0 then [0xC0, 0x80]
  else if c < 0x10000 then unitBytes c else cesuSurrogates c

abbrev Text := List Char

/-- Unicode scalars whose UTF-8 bytes are already canonical in the variant. -/
def compatible (v : Variant) (text : Text) : Prop :=
  ∀ c ∈ text, c.toNat < 0x10000 ∧ (v = .java → c.toNat ≠ 0)

def utf8 (text : Text) : List Nat := text.flatMap (fun c => utf8Scalar c.toNat)

def encode (v : Variant) (text : Text) : List Nat :=
  text.flatMap (fun c => encodeScalar v c.toNat)

/-- A canonical CESU-8 token and its ordinary UTF-8 rendering. This grammar
    mentions only octet ranges and arithmetic, independently of the Rust parser. -/
inductive CanonicalChunk (v : Variant) : List Nat → List Nat → Prop where
  | ascii (b : Nat) (hb : b < 0x80) (hv : v = .java → b ≠ 0) :
      CanonicalChunk v [b] [b]
  | javaNul (hv : v = .java) : CanonicalChunk v [0xC0, 0x80] [0]
  | two (a b : Nat) (ha : 0xC2 ≤ a ∧ a ≤ 0xDF) (hb : 0x80 ≤ b ∧ b ≤ 0xBF) :
      CanonicalChunk v [a,b] [a,b]
  | three (a b c : Nat) (hb : 0x80 ≤ b ∧ b ≤ 0xBF) (hc : 0x80 ≤ c ∧ c ≤ 0xBF)
      (hab : (a = 0xE0 ∧ 0xA0 ≤ b) ∨ (0xE1 ≤ a ∧ a ≤ 0xEC) ∨
             (a = 0xED ∧ b ≤ 0x9F) ∨ (0xEE ≤ a ∧ a ≤ 0xEF)) :
      CanonicalChunk v [a,b,c] [a,b,c]
  | pair (b c e f : Nat) (hb : 0xA0 ≤ b ∧ b ≤ 0xAF) (hc : 0x80 ≤ c ∧ c ≤ 0xBF)
      (he : 0xB0 ≤ e ∧ e ≤ 0xBF) (hf : 0x80 ≤ f ∧ f ≤ 0xBF) :
      CanonicalChunk v [0xED,b,c,0xED,e,f]
        (utf8Four (pairScalar (surrogateUnit b c) (surrogateUnit e f)))

/-- Concatenation of zero or more canonical tokens with their UTF-8 output. -/
inductive CanonicalDecode (v : Variant) : List Nat → List Nat → Prop where
  | nil : CanonicalDecode v [] []
  | cons {first output rest tail : List Nat} (h : CanonicalChunk v first output)
      (hs : CanonicalDecode v rest tail) :
      CanonicalDecode v (first ++ rest) (output ++ tail)

/-- Exact private fallback verdict on arbitrary bytes, with the caller's observable
    output on success and its discarded partial vector on rejection. -/
def fallbackResult (v : Variant) (bytes initial finalBytes : List Nat)
    (accepted : Bool) : Prop :=
  if accepted then
    ∃ output, CanonicalDecode v bytes output ∧ finalBytes = initial ++ output
  else
    ∀ output, ¬ CanonicalDecode v bytes output

/-- The same observable fallback behavior stated directly in terms of scalar text. -/
def fallbackTextResult (v : Variant) (bytes initial finalBytes : List Nat)
    (accepted : Bool) : Prop :=
  if accepted then
    ∃ text, bytes = encode v text ∧ finalBytes = initial ++ utf8 text
  else
    ∀ text, bytes ≠ encode v text

/-- Reference output for an ASCII string supplied as ordinary UTF-8 bytes. -/
def encodeAscii (v : Variant) (bytes : List Nat) : List Nat :=
  bytes.flatMap (fun b => if v = .java ∧ b = 0 then [0xC0, 0x80] else [b])

/-- Observable result of the fallback decoder on an all-ASCII input.
    A caller discards the partial output when the fallback reports failure. -/
def fallbackAsciiResult (v : Variant) (bytes initial finalBytes : List Nat)
    (accepted : Bool) : Prop :=
  (accepted = true ↔ (v = .java → 0 ∉ bytes)) ∧
    (accepted = true → finalBytes = initial ++ bytes)

end Cesu8.IndexedSpec
