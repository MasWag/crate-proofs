/-
  Independent mathematical specification of SHA-1 for sha1_smol 1.0.1.

  Source of truth: FIPS PUB 180-4 (Secure Hash Standard), sections
  3.2 (ROTL), 4.1.1 (functions f_t), 4.2.1 (constants K_t), 5.1.1 (padding),
  5.2.1 (parsing), 5.3.1 (initial hash value), 6.1.1/6.1.2 (preprocessing and
  hash computation).  This file deliberately follows the standard's
  one-round-at-a-time formulation, NOT the crate's four-round SIMD-emulating
  structure.

  Core Lean only (no Mathlib, no Aeneas).  Every definition is total and
  computable.  Byte-aligned messages only (the crate's API is byte-oriented).

  Bridge to Aeneas: a Rust `u8` / `u32` value `x` corresponds to `x.bv`
  (`BitVec 8` / `BitVec 32`), i.e. to `Byte` / `Word` below; a Rust `u64` or
  `u32` counter corresponds to its `.val : Nat`.
-/

namespace Sha1Spec

abbrev Byte := BitVec 8
abbrev Word := BitVec 32

/-! ## FIPS 180-4 §3.2: rotate left -/

/-- `ROTL^n(x) = (x << n) ∨ (x >> (w - n))`, for `0 ≤ n < 32` (FIPS 180-4 §3.2). -/
def ROTL (n : Nat) (x : Word) : Word :=
  (x <<< n) ||| (x >>> (32 - n))

/-! ## FIPS 180-4 §4.1.1: the functions f_t -/

/-- `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`. -/
def Ch (x y z : Word) : Word := (x &&& y) ^^^ (~~~x &&& z)

/-- `Parity(x, y, z) = x ⊕ y ⊕ z`. -/
def Parity (x y z : Word) : Word := x ^^^ y ^^^ z

/-- `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`. -/
def Maj (x y z : Word) : Word := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- `f_t` for `0 ≤ t ≤ 79`. -/
def f (t : Nat) (x y z : Word) : Word :=
  if t ≤ 19 then Ch x y z
  else if t ≤ 39 then Parity x y z
  else if t ≤ 59 then Maj x y z
  else Parity x y z

/-! ## FIPS 180-4 §4.2.1: the constants K_t -/

def K (t : Nat) : Word :=
  if t ≤ 19 then 0x5a827999#32
  else if t ≤ 39 then 0x6ed9eba1#32
  else if t ≤ 59 then 0x8f1bbcdc#32
  else 0xca62c1d6#32

/-! ## Hash values (five 32-bit words) and FIPS 180-4 §5.3.1 -/

/-- A SHA-1 hash value / chaining value `H_0 … H_4`. -/
structure HashValue where
  h0 : Word
  h1 : Word
  h2 : Word
  h3 : Word
  h4 : Word
  deriving DecidableEq, Repr

/-- The five words in order `[H_0, H_1, H_2, H_3, H_4]`. -/
def HashValue.toList (H : HashValue) : List Word := [H.h0, H.h1, H.h2, H.h3, H.h4]

/-- Initial hash value `H^(0)` (FIPS 180-4 §5.3.1). -/
def H0 : HashValue :=
  { h0 := 0x67452301#32, h1 := 0xefcdab89#32, h2 := 0x98badcfe#32,
    h3 := 0x10325476#32, h4 := 0xc3d2e1f0#32 }

/-! ## Big-endian byte/word conversions (FIPS 180-4 §3.1 item 2: big-endian) -/

/-- The 32-bit word whose big-endian encoding is `b0 b1 b2 b3`. -/
def wordOfBytesBE (b0 b1 b2 b3 : Byte) : Word :=
  b0 ++ b1 ++ b2 ++ b3

/-- Big-endian encoding of a word: most significant byte first (4 bytes). -/
def wordToBytesBE (x : Word) : List Byte :=
  [x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8]

/-- Big-endian encoding of a 64-bit value: most significant byte first (8 bytes). -/
def u64ToBytesBE (x : BitVec 64) : List Byte :=
  [x.extractLsb' 56 8, x.extractLsb' 48 8, x.extractLsb' 40 8, x.extractLsb' 32 8,
   x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8]

/-! ## FIPS 180-4 §5.2.1 / §6.1.2 step 1: message schedule -/

/-- A message block `M^(i)` is a list of exactly 64 bytes (`IsBlock`).
    Functions on blocks are total; on lists of other lengths they read missing
    bytes as zero, which is never relevant under the `IsBlock` premise. -/
def IsBlock (b : List Byte) : Prop := b.length = 64

/-- The sixteen words `M^(i)_0 … M^(i)_15` of a 64-byte block, big-endian. -/
def blockWords (b : List Byte) : List Word :=
  (List.range 16).map fun j =>
    wordOfBytesBE (b.getD (4*j) 0) (b.getD (4*j+1) 0) (b.getD (4*j+2) 0) (b.getD (4*j+3) 0)

/-- Extend a prefix `W_0 … W_{t-1}` (with `t = W.length ≥ 16`) by `n` further
    schedule words: `W_t = ROTL^1(W_{t-3} ⊕ W_{t-8} ⊕ W_{t-14} ⊕ W_{t-16})`. -/
def extendSchedule : Nat → List Word → List Word
  | 0, W => W
  | n+1, W =>
    let t := W.length
    let w := ROTL 1 (W.getD (t-3) 0 ^^^ W.getD (t-8) 0 ^^^ W.getD (t-14) 0 ^^^ W.getD (t-16) 0)
    extendSchedule n (W ++ [w])

/-- The message schedule `W_0 … W_79` of a block (a list of length 80). -/
def schedule (b : List Byte) : List Word :=
  extendSchedule 64 (blockWords b)

/-! ## FIPS 180-4 §6.1.2 steps 2–4: compression -/

/-- The working variables `a, b, c, d, e`. -/
structure Vars where
  a : Word
  b : Word
  c : Word
  d : Word
  e : Word
  deriving DecidableEq, Repr

/-- One round `t` with schedule word `w = W_t` (FIPS 180-4 §6.1.2 step 3):
    `T = ROTL^5(a) + f_t(b,c,d) + e + K_t + W_t; e = d; d = c; c = ROTL^30(b); b = a; a = T`. -/
def round (t : Nat) (w : Word) (v : Vars) : Vars :=
  let T := ROTL 5 v.a + f t v.b v.c v.d + v.e + K t + w
  { a := T, b := v.a, c := ROTL 30 v.b, d := v.c, e := v.d }

/-- Rounds `0 … 79` applied in order to the given working variables. -/
def rounds (W : List Word) (v : Vars) : Vars :=
  (List.range 80).foldl (fun v t => round t (W.getD t 0) v) v

/-- The SHA-1 compression function: `H^(i) = compress H^(i-1) M^(i)`
    (FIPS 180-4 §6.1.2 steps 1–4, including the five final modular additions). -/
def compress (H : HashValue) (block : List Byte) : HashValue :=
  let v := rounds (schedule block) { a := H.h0, b := H.h1, c := H.h2, d := H.h3, e := H.h4 }
  { h0 := v.a + H.h0, h1 := v.b + H.h1, h2 := v.c + H.h2, h3 := v.d + H.h3, h4 := v.e + H.h4 }

/-! ## FIPS 180-4 §5.1.1: padding (byte-aligned messages) -/

/-- The FIPS 180-4 SHA-1 domain: messages of fewer than `2^64` bits. -/
def inDomain (m : List Byte) : Prop := 8 * m.length < 2^64

instance (m : List Byte) : Decidable (inDomain m) := by
  unfold inDomain; infer_instance

/-- Number of zero BYTES `k` appended after the `0x80` byte for a message of
    `n` bytes: the least `k ≥ 0` with `(n + 1 + k) % 64 = 56`.
    (Byte-aligned instance of FIPS's `ℓ + 1 + k ≡ 448 (mod 512)`, whose `1`
    bit and the first 7 zero bits are the byte `0x80`.) -/
def padZeroCount (n : Nat) : Nat := (56 + 64 - (n + 1) % 64) % 64

/-- `padZeroCount n` satisfies the congruence ... -/
theorem padZeroCount_spec (n : Nat) : (n + 1 + padZeroCount n) % 64 = 56 := by
  unfold padZeroCount; omega

/-- ... and is the least such `k`. -/
theorem padZeroCount_minimal (n k : Nat) (h : (n + 1 + k) % 64 = 56) :
    padZeroCount n ≤ k := by
  unfold padZeroCount; omega

/-- Padding: `m ‖ 0x80 ‖ 0^k ‖ be64(8·|m|)`.  The length field is `8·|m|`
    as a 64-bit big-endian integer; it is exact exactly when `inDomain m`
    (outside the domain `BitVec.ofNat` reduces it mod `2^64`, which FIPS does
    not define and no contract relies on). -/
def pad (m : List Byte) : List Byte :=
  m ++ [0x80#8] ++ List.replicate (padZeroCount m.length) 0#8
    ++ u64ToBytesBE (BitVec.ofNat 64 (8 * m.length))

/-! ## FIPS 180-4 §5.2.1: parsing into 64-byte blocks -/

/-- The complete 64-byte blocks of `l`, in order: block `i` is bytes
    `64i … 64i+63`.  A trailing partial block (if any) is not included; for a
    padded message there is none. -/
def blocksOf (l : List Byte) : List (List Byte) :=
  (List.range (l.length / 64)).map fun i => (l.drop (64 * i)).take 64

/-! ## FIPS 180-4 §6.1.2: iterated hash and output -/

/-- Fold the compression function over a sequence of blocks. -/
def hashBlocks (H : HashValue) (bs : List (List Byte)) : HashValue :=
  bs.foldl compress H

/-- The 160-bit message digest `H_0 ‖ H_1 ‖ H_2 ‖ H_3 ‖ H_4`, each word
    big-endian: 20 bytes. -/
def digestBytes (H : HashValue) : List Byte :=
  H.toList.flatMap wordToBytesBE

/-- SHA-1 of a byte-aligned message (meaningful when `inDomain m`). -/
def sha1 (m : List Byte) : List Byte :=
  digestBytes (hashBlocks H0 (blocksOf (pad m)))

/-- The final hash value (five words) of a message, before serialization. -/
def sha1Words (m : List Byte) : HashValue :=
  hashBlocks H0 (blocksOf (pad m))

theorem sha1_eq_digestBytes_sha1Words (m : List Byte) :
    sha1 m = digestBytes (sha1Words m) := rfl

/-! ## Streaming observation model

  `Absorbed h len bufLen buf m` says that the raw fields of a `Sha1` hasher
  represent "has absorbed exactly message `m`":

  * `h`      : the five chaining words (`Sha1.state.state : [u32; 5]`, as `.bv`);
  * `len`    : bytes already compressed (`Sha1.len : u64`, as `.val`);
  * `bufLen` : bytes buffered (`Sha1.blocks.len : u32`, as `.val`);
  * `buf`    : the buffer (`Sha1.blocks.block : [u8; 64]`, as `.bv`).

  Conditions: the buffer has its fixed length 64; fewer than 64 bytes are
  buffered; `len` is a multiple of 64 (whole blocks only); `m` is the
  processed prefix of length `len` followed by the first `bufLen` buffer
  bytes; the chaining words are the iterated compression of `H^(0)` over
  exactly the processed blocks.  Buffer bytes at positions `≥ bufLen` are
  unconstrained (stale).  The FIPS-domain bound is NOT part of `Absorbed`;
  contracts state it separately as `inDomain`. -/
def Absorbed (h : List Word) (len bufLen : Nat) (buf : List Byte) (m : List Byte) : Prop :=
  buf.length = 64 ∧
  bufLen < 64 ∧
  len % 64 = 0 ∧
  m.length = len + bufLen ∧
  m.drop len = buf.take bufLen ∧
  h = (hashBlocks H0 (blocksOf (m.take len))).toList

/-! ## Hexadecimal text (for `Digest`'s `FromStr` / `Display` contracts) -/

/-- Value of an ASCII hexadecimal digit; accepts `0-9`, `a-f` and `A-F`
    (upper case acceptance is an inferred decision, see specification.md). -/
def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Big-endian value of a list of hex digits, if all are hex digits. -/
def hexValue? (cs : List Char) : Option Nat :=
  cs.foldl (fun acc c => acc.bind fun v => (hexDigitVal? c).map (16 * v + ·)) (some 0)

/-- Intended parse of a digest string (as its list of characters): defined
    exactly when it consists of exactly 40 ASCII hex digits; word `i` is the
    big-endian value of digits `8i … 8i+7`. -/
def parseDigestHex? (s : List Char) : Option HashValue :=
  if s.length = 40 then
    match hexValue? (s.take 8), hexValue? ((s.drop 8).take 8),
          hexValue? ((s.drop 16).take 8), hexValue? ((s.drop 24).take 8),
          hexValue? ((s.drop 32).take 8) with
    | some a, some b, some c, some d, some e =>
      some { h0 := BitVec.ofNat 32 a, h1 := BitVec.ofNat 32 b, h2 := BitVec.ofNat 32 c,
             h3 := BitVec.ofNat 32 d, h4 := BitVec.ofNat 32 e }
    | _, _, _, _, _ => none
  else none

/-- Lower-case hex digit for a value `< 16`. -/
def hexDigitLower (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

/-- Lower-case 40-digit hexadecimal rendering of the 20 digest bytes
    (the format `Display for Digest` is documented/observed to produce). -/
def renderDigestHex (H : HashValue) : List Char :=
  (digestBytes H).flatMap fun b => [hexDigitLower (b.toNat / 16), hexDigitLower (b.toNat % 16)]

/-! ## Test vectors (FIPS 180-4 examples / NIST CSRC example values),
    checked by kernel evaluation (`decide +kernel`; no `native_decide`). -/

/-- Bytes of a string (UTF-8; all test inputs are ASCII). -/
def strBytes (s : String) : List Byte :=
  s.toUTF8.toList.map (·.toBitVec)

/-- Bytes denoted by a string of hex digit pairs (helper for expected values). -/
def hexBytes (s : String) : List Byte :=
  let rec go : List Char → List Byte
    | c1 :: c2 :: rest =>
      BitVec.ofNat 8 (16 * (hexDigitVal? c1).getD 0 + (hexDigitVal? c2).getD 0) :: go rest
    | _ => []
  go s.toList

example : sha1 (strBytes "") = hexBytes "da39a3ee5e6b4b0d3255bfef95601890afd80709" := by
  decide +kernel

example : sha1 (strBytes "abc") = hexBytes "a9993e364706816aba3e25717850c26c9cd0d89d" := by
  decide +kernel

example : sha1 (strBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
    = hexBytes "84983e441c3bd26ebaae4aa1f95129e5e54670f1" := by
  decide +kernel

/-- Sanity: the 56-byte vector pads to two blocks. -/
example : (blocksOf (pad (strBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"))).length = 2 := by
  decide +kernel

/-- Sanity: the crate's documented example (`Hello World!`). -/
example : sha1 (strBytes "Hello World!") = hexBytes "2ef7bde608ce5404e97d5f042f95f89f1c232871" := by
  decide +kernel

/-- Sanity: lower-case rendering parses back to the same words. -/
example : parseDigestHex? (renderDigestHex (sha1Words (strBytes "abc"))) = some (sha1Words (strBytes "abc")) := by
  decide +kernel

/-- Sanity: `Absorbed` holds for the fresh hasher state (fields of `Sha1::new`). -/
example : Absorbed H0.toList 0 0 (List.replicate 64 0#8) [] := by
  unfold Absorbed; decide +kernel

end Sha1Spec
