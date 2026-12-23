/-
  Table abstraction for the standard encodings (C-CONST-PARAMS bridge).

  `Valid t P` says that the byte table `t` (the contents of an `Encoding`) is the
  documented encoding `P` of `SpecModel.lean`, in the layout read by the release
  accessors `sym`, `val`, `pad`, `ctb`, `msb`, `bit`, `wrap` and `has_ignore`.
  It is stated over `List Nat` so that it is independent of the extracted model;
  each constant's instance is closed by kernel evaluation. This file is
  byte-identical in the default and adapted profiles.
-/
import SpecModel

namespace DataEncodingProofs
open DataEncodingSpec

/-- The `values` byte for a character class (INVALID = 128, IGNORE = 129, PADDING = 130). -/
def classByte : CharClass → Nat
  | .symbol v => v
  | .padding => 130
  | .ignored => 129
  | .invalid => 128

/-- Header byte 513: bit width, `msb` flag (8) and effective trailing-bit check (16). -/
def headerByte (P : Params) : Nat :=
  P.bit + (if P.msb then 8 else 0) + (if P.ctbEff then 16 else 0)

/-- Expected table length: 514 bytes, plus the wrap/ignore suffix. -/
def tableTail (P : Params) : List Nat :=
  match P.wrap with
  | some (w, sep) => w :: sep
  | none => if P.ignored.isEmpty then [] else [0]

def Valid (t : List Nat) (P : Params) : Bool :=
  1 ≤ P.bit && P.bit ≤ 6 &&
  t.length == 514 + (tableTail P).length &&
  (List.range 256).all (fun i => t.getD i 0 == P.symbols.getD (i % 2 ^ P.bit) 0) &&
  (List.range 256).all (fun c => t.getD (256 + c) 0 == classByte (P.classify c)) &&
  (List.range 256).all (fun c => match P.classify c with | .symbol v => v < 2 ^ P.bit | _ => true) &&
  t.getD 512 0 == P.pad.getD 128 && P.pad.all (· < 128) &&
  t.getD 513 0 == headerByte P &&
  t.drop 514 == tableTail P &&
  (match P.wrap with
   | some (w, sep) => 0 < w && w < 256 && !sep.isEmpty && sep.length < 256 &&
       w % decLen P.bit == 0 && sep.length ≤ w
   | none => true)

end DataEncodingProofs
