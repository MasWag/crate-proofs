/-
  data-encoding 2.11.1 — independent executable specification model.

  Written by the specification author from RFC 4648 (sections 3, 4, 5, 6, 7, 8, 10)
  and the crate's rustdoc only. It does not import Aeneas or any generated code and
  makes no reference to the implementation's internal tables or helper functions.

  Conventions
  * A byte is a `Nat` below 256. A symbol (encoded character) is its ASCII code as a
    `Nat`. Byte strings and symbol strings are `List Nat`.
  * `b` is the bit width (1..6), i.e. the alphabet has `2^b` symbols.
  * `msb = true`  : RFC 4648 order. Every byte contributes its bits most significant
                    first to one bit stream; each group of `b` consecutive bits is a
                    symbol value read most significant bit first.
    `msb = false` : the crate's `BitOrder::LeastSignificantFirst`. Every byte
                    contributes its bits least significant first; each group of `b`
                    bits is a value whose first bit is its least significant bit.
                    Equivalently the input is the little-endian base-256 number and the
                    output its base-2^b digits, least significant digit first.
  * Recursive helpers use structural recursion (explicit fuel where needed) so that
    every check below is closed by `decide` in the kernel.
-/

namespace DataEncodingSpec

/-! ## Block sizes (lcm(8, b) bits per block) -/

/-- Bytes per block: `lcm(8, b) / 8`. -/
def encLen (b : Nat) : Nat := Nat.lcm 8 b / 8

/-- Symbols per block: `lcm(8, b) / b`. -/
def decLen (b : Nat) : Nat := Nat.lcm 8 b / b

/-- Ceiling division. -/
def ceilDiv (x m : Nat) : Nat := (x + m - 1) / m

example : (encLen 1, encLen 2, encLen 3, encLen 4, encLen 5, encLen 6)
    = (1, 1, 3, 1, 5, 3) := by decide
example : (decLen 1, decLen 2, decLen 3, decLen 4, decLen 5, decLen 6)
    = (8, 4, 8, 2, 8, 4) := by decide

/-! ## Generic list helpers -/

/-- Split into consecutive pieces of `n` elements; the last one may be shorter.
`fuel` only bounds the recursion (`chunks` passes the list length, enough for `n ≥ 1`). -/
def chunksFuel {α : Type} (n : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, l => l.take n :: chunksFuel n fuel (l.drop n)

def chunks {α : Type} (n : Nat) (l : List α) : List (List α) := chunksFuel n l.length l

/-- Index of the first occurrence of `c` in `l`. -/
def indexOf? (l : List Nat) (c : Nat) : Option Nat :=
  match l with
  | [] => none
  | x :: xs => if x = c then some 0 else (indexOf? xs c).map (· + 1)

/-- Index of the first element satisfying `p`. -/
def findIdx? {α : Type} (p : α → Bool) : List α → Option Nat
  | [] => none
  | x :: xs => if p x then some 0 else (findIdx? p xs).map (· + 1)

/-- `ascii "AB"` is `[65, 66]`. -/
def ascii (s : String) : List Nat := s.toList.map Char.toNat

/-! ## Bits -/

/-- Bit `i` (weight `2^i`) of `x`. -/
def bitAt (x i : Nat) : Bool := (x / 2 ^ i) % 2 == 1

/-- The `w` low bits of `x`, in the stream order selected by `msb`. -/
def bitsOf (msb : Bool) (w x : Nat) : List Bool :=
  let lowFirst := (List.range w).map (bitAt x)
  if msb then lowFirst.reverse else lowFirst

/-- The value of a group of bits listed in stream order.
`msb`: the first bit is the most significant. `¬msb`: the first bit is the least significant. -/
def groupValue (msb : Bool) (bits : List Bool) : Nat :=
  if msb then bits.foldl (fun acc x => 2 * acc + (if x then 1 else 0)) 0
  else bits.foldr (fun x acc => 2 * acc + (if x then 1 else 0)) 0

/-- Bit stream of a byte string. -/
def byteStream (msb : Bool) (input : List Nat) : List Bool :=
  input.flatMap (bitsOf msb 8)

example : bitsOf true 8 0b01010011 = [false, true, false, true, false, false, true, true] := by decide
example : bitsOf false 8 0b01010011 = [true, true, false, false, true, false, true, false] := by decide
example : groupValue true [true, false, false, false, false] = 16 := by decide
example : groupValue false [true, false, false, false, false] = 1 := by decide

/-! ## Encoding (RFC 4648 §§4–8, crate `Specification` theory) -/

/-- Encode at most one block (`input.length ≤ encLen b`): take the `8k` input bits,
fill with zero bits up to a multiple of `b`, emit one symbol per `b`-bit group, i.e.
`ceilDiv (8k) b` symbols. No padding. -/
def encodeBlock (b : Nat) (msb : Bool) (symbols : List Nat) (input : List Nat) : List Nat :=
  let bits := byteStream msb input
  let nsym := ceilDiv (8 * input.length) b
  let filled := bits ++ List.replicate (nsym * b - bits.length) false
  (chunks b filled).map (fun g => symbols.getD (groupValue msb g) 0)

/-- Unwrapped encoding. Input is cut into blocks of `encLen b` bytes, each encoded by
`encodeBlock`; when `pad = some p`, every block's output is completed with `p` up to
`decLen b` symbols (only the last block can be short). -/
def encode (b : Nat) (msb : Bool) (symbols : List Nat) (pad : Option Nat)
    (input : List Nat) : List Nat :=
  (chunks (encLen b) input).flatMap fun blk =>
    let s := encodeBlock b msb symbols blk
    match pad with
    | none => s
    | some p => s ++ List.replicate (decLen b - s.length) p

/-- Whole-stream variant without blocks (cross-check of `encode` for `pad = none`). -/
def encodeStream (b : Nat) (msb : Bool) (symbols : List Nat) (input : List Nat) : List Nat :=
  encodeBlock b msb symbols input

/-- Wrapping as documented on `Specification::wrap`: cut the encoded text into lines of
`width` symbols (last line may be shorter) and put `sep` after every line, the last line
included. Disabled when `width = 0` or `sep = []`. The empty text has no line. -/
def wrap (width : Nat) (sep : List Nat) (s : List Nat) : List Nat :=
  if width = 0 ∨ sep = [] then s else (chunks width s).flatMap (· ++ sep)

/-! ## Closed-form lengths -/

def encodedLenBase (b n : Nat) : Nat := ceilDiv (8 * n) b
def encodedLenPad (b n : Nat) : Nat := ceilDiv n (encLen b) * decLen b
def encodedLenUnwrapped (b : Nat) (pad : Bool) (n : Nat) : Nat :=
  if pad then encodedLenPad b n else encodedLenBase b n
def encodedLenWrap (width sepLen len : Nat) : Nat := len + sepLen * ceilDiv len width

/-! ## Encoding parameters (`Specification` fields) -/

structure Params where
  bit : Nat
  msb : Bool := true
  symbols : List Nat
  pad : Option Nat := none
  /-- `check_trailing_bits`; documented as ignored (effectively true) for b ∈ {1,2,4}. -/
  ctb : Bool := true
  ignore : List Nat := []
  /-- `(width, separator)`; `none` when width = 0 or separator is empty. -/
  wrap : Option (Nat × List Nat) := none
  translateFrom : List Nat := []
  translateTo : List Nat := []
  deriving Repr

def Params.encode (P : Params) (input : List Nat) : List Nat :=
  let s := DataEncodingSpec.encode P.bit P.msb P.symbols P.pad input
  match P.wrap with
  | none => s
  | some (w, sep) => DataEncodingSpec.wrap w sep s

def Params.encodedLen (P : Params) (n : Nat) : Nat :=
  let l := encodedLenUnwrapped P.bit P.pad.isSome n
  match P.wrap with
  | none => l
  | some (w, sep) => encodedLenWrap w sep.length l

/-- `encode_align`: bytes per block, or bytes per full line when wrapping. -/
def Params.align (P : Params) : Nat :=
  match P.wrap with
  | none => encLen P.bit
  | some (w, _) => w / decLen P.bit * encLen P.bit

/-- Effective trailing-bit check (the field is ignored for b ∈ {1,2,4}). -/
def Params.ctbEff (P : Params) : Bool := P.ctb || 8 % P.bit == 0

/-- `is_canonical` per its rustdoc: false iff trailing bits are not checked, padding is
used, characters are ignored (wrapping separators are ignored characters) or translated. -/
def Params.canonical (P : Params) : Bool :=
  P.ctbEff && P.pad.isNone && P.ignore.isEmpty && P.wrap.isNone && P.translateFrom.isEmpty

/-- Ignored characters: the `ignore` set plus the wrapping separator characters. -/
def Params.ignored (P : Params) : List Nat :=
  P.ignore ++ (match P.wrap with | none => [] | some (_, sep) => sep)

/-! ## Character interpretation (`Encoding::interpret_byte`) -/

inductive CharClass where
  | symbol (value : Nat)
  | padding
  | ignored
  | invalid
  deriving DecidableEq, Repr

/-- Classification of a character without translation. -/
def Params.classifyBase (P : Params) (c : Nat) : CharClass :=
  match indexOf? P.symbols c with
  | some v => .symbol v
  | none =>
    if P.pad = some c then .padding
    else if P.ignored.contains c then .ignored
    else .invalid

/-- Translation applied before decoding: `from[j] ↦ to[j]`. -/
def Params.translate (P : Params) (c : Nat) : Nat :=
  match indexOf? P.translateFrom c with
  | some j => P.translateTo.getD j c
  | none => c

def Params.classify (P : Params) (c : Nat) : CharClass := P.classifyBase (P.translate c)

/-! ## Decoding (ignore-free, translation-free core) -/

inductive Kind where
  | length | symbol | trailing | padding
  deriving DecidableEq, Repr

inductive DecodeResult where
  | ok (out : List Nat)
  | err (kind : Kind) (position : Nat)
  deriving DecidableEq, Repr

/-- An unpadded encoded length `l` is the output length of some input length:
`∃ k, ceilDiv (8k) b = l`, equivalently `(l * b) % 8 < b`. -/
def validUnpadLen (b l : Nat) : Bool := (l * b) % 8 < b

/-- Greatest valid unpadded length `≤ l` (0 is always valid). -/
def greatestValidUnpad (b : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => if validUnpadLen b (l + 1) then l + 1 else greatestValidUnpad b l

inductive LenResult where
  | ok (maxLen : Nat)
  | lengthErr (position : Nat)
  deriving DecidableEq, Repr

/-- `decode_len` model. Ignore-free encodings: `ok` the maximal decoded length if the
length is valid, else a `Length` error at the greatest valid length. Encodings with
ignored characters accept every length. -/
def Params.decodeLen (P : Params) (len : Nat) : LenResult :=
  let b := P.bit
  match P.pad with
  | some _ =>
    if len % decLen b = 0 ∨ ¬P.ignored.isEmpty then .ok (len / decLen b * encLen b)
    else .lengthErr (len / decLen b * decLen b)
  | none =>
    if validUnpadLen b len ∨ ¬P.ignored.isEmpty then .ok (len * b / 8)
    else .lengthErr (greatestValidUnpad b len)

/-- Decode a run of symbols of valid unpadded length, reporting positions shifted by
`off`. Symbol error at the first non-symbol; then, if trailing bits are checked,
Trailing error at the last character when the `(len*b) % 8` final bits are not zero. -/
def decodeRun (b : Nat) (msb : Bool) (symbols : List Nat) (ctb : Bool)
    (s : List Nat) (off : Nat) : DecodeResult :=
  match findIdx? (fun c => (indexOf? symbols c).isNone) s with
  | some i => .err .symbol (off + i)
  | none =>
    let vals := s.map (fun c => (indexOf? symbols c).getD 0)
    let bits := vals.flatMap (bitsOf msb b)
    let nbytes := s.length * b / 8
    let trailing := bits.drop (8 * nbytes)
    if ctb && trailing.any id then .err .trailing (off + s.length - 1)
    else .ok ((chunks 8 (bits.take (8 * nbytes))).map (groupValue msb))

/-- Number of trailing padding characters. -/
def countTrailing (p : Nat) (s : List Nat) : Nat :=
  (s.reverse.takeWhile (· == p)).length

/-- Decode one padded block of exactly `decLen b` characters starting at `off`.
Error order is by position: a non-symbol before the trailing padding run (Symbol), then an
invalid padding length (Padding, at the first padding character), then Trailing. -/
def decodePadBlock (b : Nat) (msb : Bool) (symbols : List Nat) (ctb : Bool) (p : Nat)
    (blk : List Nat) (off : Nat) : DecodeResult :=
  let L := blk.length - countTrailing p blk
  let data := blk.take L
  match findIdx? (fun c => (indexOf? symbols c).isNone) data with
  | some i => .err .symbol (off + i)
  | none =>
    if L = 0 ∨ ¬validUnpadLen b L then .err .padding (off + L)
    else decodeRun b msb symbols ctb data off

/-- Concatenate block results, the first error wins. -/
def seqBlocks : List DecodeResult → DecodeResult
  | [] => .ok []
  | .err k i :: _ => .err k i
  | .ok o :: rest =>
    match seqBlocks rest with
    | .ok o' => .ok (o ++ o')
    | e => e

/-- Decoding model for encodings without ignored characters and without translation
(the input is assumed already translated). Padded inputs are a concatenation of padded
blocks (the crate documents concatenated padded inputs as accepted). -/
def decode (b : Nat) (msb : Bool) (symbols : List Nat) (pad : Option Nat) (ctb : Bool)
    (s : List Nat) : DecodeResult :=
  match pad with
  | none =>
    if validUnpadLen b s.length then decodeRun b msb symbols ctb s 0
    else .err .length (greatestValidUnpad b s.length)
  | some p =>
    let d := decLen b
    if s.length % d = 0 then
      seqBlocks ((List.range (s.length / d)).map fun k =>
        decodePadBlock b msb symbols ctb p ((s.drop (k * d)).take d) (k * d))
    else .err .length (s.length / d * d)

/-- Full decoding model for ignore-free encodings (translation applied first). -/
def Params.decode (P : Params) (s : List Nat) : DecodeResult :=
  DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff (s.map P.translate)

/-- Success-only model for every encoding: translate, drop ignored characters, decode. -/
def Params.decodeOpt (P : Params) (s : List Nat) : Option (List Nat) :=
  let t := (s.map P.translate).filter (fun c => !P.ignored.contains c)
  match DataEncodingSpec.decode P.bit P.msb P.symbols P.pad P.ctbEff t with
  | .ok o => some o
  | .err _ _ => none

/-! ## The 18 standard encodings (rustdoc "static version of" blocks) -/

def symHexLower  := ascii "0123456789abcdef"
def symHexUpper  := ascii "0123456789ABCDEF"
def symBase32    := ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZ234567"
def symBase32Hex := ascii "0123456789ABCDEFGHIJKLMNOPQRSTUV"
def symDnssec    := ascii "0123456789abcdefghijklmnopqrstuv"
def symDnscurve  := ascii "0123456789bcdfghjklmnpqrstuvwxyz"
def symBase64    := ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
def symBase64Url := ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
def eq := '='.toNat

def HEXLOWER : Params := { bit := 4, symbols := symHexLower }
def HEXLOWER_PERMISSIVE : Params :=
  { bit := 4, symbols := symHexLower, translateFrom := ascii "ABCDEF", translateTo := ascii "abcdef" }
def HEXUPPER : Params := { bit := 4, symbols := symHexUpper }
def HEXUPPER_PERMISSIVE : Params :=
  { bit := 4, symbols := symHexUpper, translateFrom := ascii "abcdef", translateTo := ascii "ABCDEF" }
def BASE32 : Params := { bit := 5, symbols := symBase32, pad := some eq }
def BASE32_NOPAD : Params := { bit := 5, symbols := symBase32 }
def BASE32_NOPAD_NOCASE : Params :=
  { bit := 5, symbols := symBase32,
    translateFrom := ascii "abcdefghijklmnopqrstuvwxyz", translateTo := ascii "ABCDEFGHIJKLMNOPQRSTUVWXYZ" }
def BASE32_NOPAD_VISUAL : Params :=
  { bit := 5, symbols := symBase32, translateFrom := ascii "01l8", translateTo := ascii "OIIB" }
def BASE32HEX : Params := { bit := 5, symbols := symBase32Hex, pad := some eq }
def BASE32HEX_NOPAD : Params := { bit := 5, symbols := symBase32Hex }
def BASE32_DNSSEC : Params :=
  { bit := 5, symbols := symDnssec,
    translateFrom := ascii "ABCDEFGHIJKLMNOPQRSTUV", translateTo := ascii "abcdefghijklmnopqrstuv" }
def BASE32_DNSCURVE : Params :=
  { bit := 5, msb := false, symbols := symDnscurve,
    translateFrom := ascii "BCDFGHJKLMNPQRSTUVWXYZ", translateTo := ascii "bcdfghjklmnpqrstuvwxyz" }
def BASE64 : Params := { bit := 6, symbols := symBase64, pad := some eq }
def BASE64_NOPAD : Params := { bit := 6, symbols := symBase64 }
def BASE64_MIME : Params :=
  { bit := 6, symbols := symBase64, pad := some eq, wrap := some (76, ascii "\r\n") }
def BASE64_MIME_PERMISSIVE : Params :=
  { bit := 6, symbols := symBase64, pad := some eq, wrap := some (76, ascii "\r\n"), ctb := false }
def BASE64URL : Params := { bit := 6, symbols := symBase64Url, pad := some eq }
def BASE64URL_NOPAD : Params := { bit := 6, symbols := symBase64Url }

def standard : List (String × Params) :=
  [("HEXLOWER", HEXLOWER), ("HEXLOWER_PERMISSIVE", HEXLOWER_PERMISSIVE),
   ("HEXUPPER", HEXUPPER), ("HEXUPPER_PERMISSIVE", HEXUPPER_PERMISSIVE),
   ("BASE32", BASE32), ("BASE32_NOPAD", BASE32_NOPAD),
   ("BASE32_NOPAD_NOCASE", BASE32_NOPAD_NOCASE), ("BASE32_NOPAD_VISUAL", BASE32_NOPAD_VISUAL),
   ("BASE32HEX", BASE32HEX), ("BASE32HEX_NOPAD", BASE32HEX_NOPAD),
   ("BASE32_DNSSEC", BASE32_DNSSEC), ("BASE32_DNSCURVE", BASE32_DNSCURVE),
   ("BASE64", BASE64), ("BASE64_NOPAD", BASE64_NOPAD),
   ("BASE64_MIME", BASE64_MIME), ("BASE64_MIME_PERMISSIVE", BASE64_MIME_PERMISSIVE),
   ("BASE64URL", BASE64URL), ("BASE64URL_NOPAD", BASE64URL_NOPAD)]

example : standard.length = 18 := by decide

/-! ## Sanity checks -/

/-- RFC 4648 §10 inputs. -/
def rfcInputs : List (List Nat) :=
  ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map ascii

-- RFC 4648 §10, BASE64
example : rfcInputs.map BASE64.encode =
    ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"].map ascii := by decide
-- RFC 4648 §10, BASE32
example : rfcInputs.map BASE32.encode =
    ["", "MY======", "MZXQ====", "MZXW6===", "MZXW6YQ=", "MZXW6YTB", "MZXW6YTBOI======"].map ascii := by
  decide
-- RFC 4648 §10, BASE32-HEX
example : rfcInputs.map BASE32HEX.encode =
    ["", "CO======", "CPNG====", "CPNMU===", "CPNMUOG=", "CPNMUOJ1", "CPNMUOJ1E8======"].map ascii := by
  decide
-- RFC 4648 §10, BASE16
example : rfcInputs.map HEXUPPER.encode =
    ["", "66", "666F", "666F6F", "666F6F62", "666F6F6261", "666F6F626172"].map ascii := by decide
-- BASE64URL agrees with BASE64 on these (no '+' or '/' in the outputs)
example : rfcInputs.map BASE64URL.encode = rfcInputs.map BASE64.encode := by decide

-- RFC 4648 §10 vectors decode back
example : (["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"].map ascii).map BASE64.decode
    = rfcInputs.map .ok := by decide
example : (["", "MY======", "MZXQ====", "MZXW6===", "MZXW6YQ=", "MZXW6YTB", "MZXW6YTBOI======"].map ascii).map
    BASE32.decode = rfcInputs.map .ok := by decide
example : (["", "CO======", "CPNG====", "CPNMU===", "CPNMUOG=", "CPNMUOJ1", "CPNMUOJ1E8======"].map ascii).map
    BASE32HEX.decode = rfcInputs.map .ok := by decide
example : (["", "66", "666F", "666F6F", "666F6F62", "666F6F6261", "666F6F626172"].map ascii).map
    HEXUPPER.decode = rfcInputs.map .ok := by decide

-- BitOrder rustdoc: msb.encode(&[0b01010011]) == "01010011", lsb gives "11001010"
def binMsb : Params := { bit := 1, symbols := ascii "01" }
def binLsb : Params := { bit := 1, msb := false, symbols := ascii "01" }
example : binMsb.encode [0b01010011] = ascii "01010011" := by decide
example : binLsb.encode [0b01010011] = ascii "11001010" := by decide

-- BitOrder::LeastSignificantFirst rustdoc: DNSCURVE [0x64, 0x88] <-> "4321"
example : BASE32_DNSCURVE.encode [0x64, 0x88] = ascii "4321" := by decide
example : BASE32_DNSCURVE.decode (ascii "4321") = .ok [0x64, 0x88] := by decide

-- Crate-level and Specification rustdoc examples
example : BASE64.encode (ascii "Hello world") = ascii "SGVsbG8gd29ybGQ=" := by decide
example : BASE64.decode (ascii "SGVsbA==byB3b3JsZA==") = .ok (ascii "Hello world") := by decide
example : BASE32.decode (ascii "JBSWY3DPEB3W64TMMQ======") = .ok (ascii "Hello world") := by decide
def octal : Params := { bit := 3, symbols := ascii "01234567" }
def octalPad : Params := { octal with pad := some eq }
example : binMsb.encode (ascii "Bit") = ascii "010000100110100101110100" := by decide
example : octal.encode (ascii "Bit") = ascii "20464564" := by decide
example : BASE64_NOPAD.encode (ascii "B") = ascii "Qg" := by decide
example : octal.encode (ascii "B") = ascii "204" := by decide
example : BASE64.encode (ascii "B") = ascii "Qg==" := by decide
example : octalPad.encode (ascii "B") = ascii "204=====" := by decide
example : octalPad.encode (ascii "it") = ascii "322720==" := by decide
example : BASE64.decode (ascii "Qg==aXQ=") = .ok (ascii "Bit") := by decide
example : octalPad.decode (ascii "204=====322720==") = .ok (ascii "Bit") := by decide
-- Wrap example: width 8, separator " "
def base64Wrap8 : Params := { BASE64 with wrap := some (8, ascii " ") }
example : base64Wrap8.encode (ascii "Hey you") = ascii "SGV5IHlv dQ== " := by decide
-- Ignore example: HEXLOWER with ignore " \t"
def hexIgnore : Params := { HEXLOWER with ignore := ascii " \t" }
example : hexIgnore.decodeOpt (ascii "42 69 74") = hexIgnore.decodeOpt (ascii "426974") := by decide
example : hexIgnore.decodeOpt (ascii "42 69 74") = some (ascii "Bit") := by decide
-- Translate example: HEXLOWER with ABCDEFOIl -> abcdef011
def hexTr : Params := { HEXLOWER with translateFrom := ascii "ABCDEFOIl", translateTo := ascii "abcdef011" }
example : hexTr.decode (ascii "BOIl") = hexTr.decode (ascii "b011") := by decide
-- Constant examples
example : HEXLOWER.decode (ascii "deadbeef") = .ok [0xde, 0xad, 0xbe, 0xef] := by decide
example : HEXLOWER.encode [0xde, 0xad, 0xbe, 0xef] = ascii "deadbeef" := by decide
example : HEXLOWER_PERMISSIVE.decode (ascii "DeadBeef") = .ok [0xde, 0xad, 0xbe, 0xef] := by decide
example : HEXUPPER_PERMISSIVE.decode (ascii "DeadBeef") = .ok [0xde, 0xad, 0xbe, 0xef] := by decide
example : HEXUPPER.decode (ascii "deadbeef") = .err .symbol 0 := by decide

-- Crate-level decoding table (BASE64)
example : BASE64.decode (ascii "AAB=") = .err .trailing 2 := by decide
example : BASE64.decode (ascii "AA\nB=") = .err .length 4 := by decide
example : BASE64.decode (ascii "AAB") = .err .length 0 := by decide
example : BASE64.decode (ascii "AAA") = .err .length 0 := by decide
example : BASE64.decode (ascii "A\rA\nB=") = .err .length 4 := by decide
example : BASE64.decode (ascii "-_\r\n") = .err .symbol 0 := by decide
example : BASE64.decode (ascii "AA==AA==") = .ok [0, 0] := by decide

-- decode_len model on the same inputs
example : BASE64.decodeLen 4 = .ok 3 := by decide
example : BASE64.decodeLen 5 = .lengthErr 4 := by decide
example : BASE64_NOPAD.decodeLen 3 = .ok 2 := by decide
example : BASE64_NOPAD.decodeLen 5 = .lengthErr 4 := by decide
example : BASE64_MIME.decodeLen 5 = .ok 3 := by decide

-- Position-ordered errors of the model (see candidate finding F-ERR-ORDER)
example : BASE64.decode (ascii "!===") = .err .symbol 0 := by decide
example : BASE64.decode (ascii "A===") = .err .padding 1 := by decide
example : BASE64.decode (ascii "====") = .err .padding 0 := by decide
example : BASE64.decode (ascii "AA=A") = .err .symbol 2 := by decide
example : BASE32.decode (ascii "A!A=====") = .err .symbol 1 := by decide
example : BASE32.decode (ascii "AAA=====") = .err .padding 3 := by decide

-- The checks below are exhaustive over small domains; `#guard` evaluates them with the
-- interpreter (sanity checks, not kernel proofs).

-- Unpadded block encoding equals whole-stream encoding
#guard (List.range 256).all (fun x =>
    encode 5 true symBase32 none [x, 255 - x, x] == encodeStream 5 true symBase32 [x, 255 - x, x])
#guard (List.range 256).all (fun x =>
    encode 5 false symDnscurve none [x, 255 - x, x, 7, x] ==
      encodeStream 5 false symDnscurve [x, 255 - x, x, 7, x])

-- Encoded length closed forms for n ∈ [0, 20)
#guard standard.all (fun (_, P) => (List.range 20).all fun n =>
    (P.encode (List.replicate n 0xA5)).length == P.encodedLen n)
#guard (List.range 200).all (fun n =>
    (BASE64_MIME.encode (List.replicate n 0xA5)).length == BASE64_MIME.encodedLen n)

-- Round trip on all one-byte inputs and some two-byte inputs, for every standard encoding
#guard standard.all (fun (_, P) => (List.range 256).all fun x =>
    P.decodeOpt (P.encode [x]) == some [x])
#guard standard.all (fun (_, P) => (List.range 256).all fun x =>
    P.decodeOpt (P.encode [x, 255 - x, 3 * x % 256]) == some [x, 255 - x, 3 * x % 256])

-- encode_align: inputs whose first part is a multiple of `align` encode by concatenation
#guard standard.all (fun (_, P) => (List.range 4).all fun k => (List.range 7).all fun m =>
    let x := List.replicate (k * P.align) 0x5A
    let y := List.replicate m 0xC3
    P.encode (x ++ y) == P.encode x ++ P.encode y)
-- ... and `align` is the least positive such length (witness y = [0xFF])
#guard standard.all (fun (_, P) => (List.range P.align).all fun a =>
    a == 0 || P.encode (List.replicate a 0x5A ++ [0xFF]) != P.encode (List.replicate a 0x5A) ++ P.encode [0xFF])

-- Padded encodings decode concatenations of encodings
#guard [BASE32, BASE32HEX, BASE64, BASE64URL, octalPad].all (fun P => (List.range 7).all fun m =>
    (List.range 7).all fun n =>
      let x := (List.range m).map (· * 37 % 256)
      let y := (List.range n).map (· * 91 % 256)
      P.decode (P.encode x ++ P.encode y) == .ok (x ++ y))

-- decode_len bounds the decoded length of every accepted input of that length
#guard standard.all (fun (_, P) => (List.range 40).all fun n =>
    let s := P.encode ((List.range n).map (· * 13 % 256))
    match P.decodeLen s.length with
    | .ok m => n ≤ m
    | .lengthErr _ => false)
-- unpadded ignore-free encodings: every valid length decodes to exactly decode_len bytes
#guard [HEXLOWER, BASE32_NOPAD, BASE64_NOPAD, BASE32_DNSCURVE].all (fun P => (List.range 40).all fun n =>
    P.decodeLen (P.encode (List.replicate n 1)).length == .ok n)
-- Length errors: the position is the greatest valid length and is below the input length
#guard standard.all (fun (_, P) => (List.range 60).all fun l =>
    match P.decodeLen l with
    | .ok _ => true
    | .lengthErr q => q < l && (P.decodeLen q == .ok (match P.decodeLen q with | .ok m => m | _ => 0)) &&
        (List.range (l - q - 1)).all fun i => match P.decodeLen (q + 1 + i) with
          | .ok _ => false | .lengthErr _ => true)

-- Canonicity on all two-symbol strings: for canonical encodings, decode then encode is
-- the identity on accepted inputs (small exhaustive instance of C-DEC-CANON)
def allPairs (syms : List Nat) : List (List Nat) := syms.flatMap fun a => syms.map fun c => [a, c]
#guard [BASE64_NOPAD, BASE32_NOPAD, BASE32HEX_NOPAD, HEXLOWER].all (fun P =>
    (allPairs (P.symbols ++ [eq, 0x61])).all fun s =>
      match P.decode s with
      | .ok x => P.encode x == s
      | .err _ _ => true)
-- Not canonical: translation (HEXLOWER_PERMISSIVE accepts "AB" but re-encodes as "ab")
example : HEXLOWER_PERMISSIVE.decode (ascii "AB") = .ok [0xab] := by decide
-- Not canonical: trailing bits unchecked (BASE64_MIME_PERMISSIVE accepts "AB==")
example : BASE64_MIME_PERMISSIVE.decodeOpt (ascii "AB==") = some [0] := by decide
example : BASE64.decode (ascii "AB==") = .err .trailing 1 := by decide

-- Canonical flags expected from the rustdoc of `is_canonical`
example : standard.map (fun (_, P) => P.canonical) =
    [true, false, true, false, false, true, false, false, false, true, false, false,
     false, true, false, false, false, true] := by decide

-- encode_align
example : standard.map (fun (_, P) => P.align) =
    [1, 1, 1, 1, 5, 5, 5, 5, 5, 5, 5, 5, 3, 3, 57, 57, 3, 3] := by decide

-- Empty input with wrapping produces no separator (see candidate finding F-WRAP-EMPTY)
example : BASE64_MIME.encode [] = [] := by decide

-- interpret_byte model on a few characters
example : BASE64_MIME.classify 10 = .ignored := by decide
example : BASE64_MIME.classify 13 = .ignored := by decide
example : BASE64.classify eq = .padding := by decide
example : BASE64.classify ('/'.toNat) = .symbol 63 := by decide
example : BASE64URL.classify ('/'.toNat) = .invalid := by decide
example : BASE32_NOPAD_VISUAL.classify ('0'.toNat) = .symbol 14 := by decide
example : BASE32_NOPAD_VISUAL.classify ('l'.toNat) = .symbol 8 := by decide
example : HEXLOWER.classify 200 = .invalid := by decide

end DataEncodingSpec
