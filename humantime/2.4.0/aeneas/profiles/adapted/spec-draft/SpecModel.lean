/-!
# humantime 2.4.0 — independent specification model (draft)

Written by the specification agent from the crate documentation, RFC 3339 and the
public API, before any proof of the adapted profile existed. It imports nothing
from Aeneas or Mathlib: bytes and Unicode scalar values are natural numbers and
strings are their UTF-8 byte lists.

The style is deliberately unlike the Rust code: the calendar is defined by
summation over years and months (no 4/100/400 closed formula, no 400-year
cycle arithmetic), seconds-to-date is characterised relationally, the duration
grammar is a two-phase tokenizer + evaluator, and timestamps are described by a
grammar (`tsText`) plus a checking function.

The `observed` models were compared with the native release (debug,
aarch64-apple-darwin, cargo 1.94.1) on 31 052 duration inputs, 59 632
timestamp inputs and 3 007 × 5 formatter inputs, with no mismatch; the
model-level relations of §3.3 and §4.1 held on the same corpora.

Every `sorry` below is a **specification sanity obligation**: a property of the
model itself, stated so that a wrong model is detected. None may be used,
imported, or left open in the maintained proof tree. `#guard` lines are test
vectors evaluated by the Lean interpreter; each one was also observed on the
native release (debug, aarch64-apple-darwin) unless it is marked `doc`.

Labels used in comments:
* `doc`      — follows the crate documentation / RFC 3339.
* `release`  — an undocumented detail fixed from the release source.
* `observed` — release behaviour that deviates from `doc`; exists only so the
               deviation can be stated precisely. Never a contract by itself.
-/

namespace HumantimeSpec

/-- Outcome of a Rust operation returning `Result<α, ε>`. -/
inductive Res (ε α : Type) where
  | ok (value : α)
  | err (error : ε)
  deriving DecidableEq, Repr

def U64MAX : Nat := 2 ^ 64 - 1
def NS : Nat := 1000000000

/-- ASCII bytes of a string literal (test vectors and constants only). -/
def bs (s : String) : List Nat := s.toUTF8.toList.map (·.toNat)

/-! ## 1. Calendar (proleptic Gregorian, from 1970) -/

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def yearLength (y : Nat) : Nat := if isLeap y then 366 else 365

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 => 31 | 2 => if isLeap y then 29 else 28 | 3 => 31 | 4 => 30
  | 5 => 31 | 6 => 30 | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31
  | 11 => 30 | 12 => 31 | _ => 0

/-- Days in the `k` years 1970, 1971, …, 1970+k-1. -/
def daysInFirstYears : Nat → Nat
  | 0 => 0
  | k + 1 => daysInFirstYears k + yearLength (1970 + k)

/-- Days from 1970-01-01 to `y`-01-01 (`y ≥ 1970`), by summation over years. -/
def daysBeforeYear (y : Nat) : Nat := daysInFirstYears (y - 1970)

/-- Days from `y`-01-01 to the first day of month `m` (1-based). -/
def daysBeforeMonth (y : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | m + 1 => daysBeforeMonth y m + daysInMonth y m

/-- Day number of `y-m-d` counted from 1970-01-01 = 0. -/
def daysFromCivil (y m d : Nat) : Nat := daysBeforeYear y + daysBeforeMonth y m + (d - 1)

/-- A calendar date the crate supports (`doc`: SystemTime after the epoch;
`release`: years before 1970 are rejected). -/
def ValidDate (y m d : Nat) : Prop := 1970 ≤ y ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m

instance (y m d : Nat) : Decidable (ValidDate y m d) := by unfold ValidDate; exact inferInstance

structure Civil where
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving DecidableEq, Repr

def secsOfCivil (c : Civil) : Nat :=
  daysFromCivil c.year c.month c.day * 86400 + c.hour * 3600 + c.minute * 60 + c.second

/-- `c` is the UTC civil time `secs` seconds after 1970-01-01T00:00:00 (no leap seconds). -/
def CivilOf (secs : Nat) (c : Civil) : Prop :=
  ValidDate c.year c.month c.day ∧ c.hour < 24 ∧ c.minute < 60 ∧ c.second < 60 ∧
  secsOfCivil c = secs

instance (secs : Nat) (c : Civil) : Decidable (CivilOf secs c) := by
  unfold CivilOf; exact inferInstance

/-- Executable witness: walk forward year by year, then month by month. -/
def yearOf : Nat → Nat → Nat → Nat × Nat
  | 0, y, days => (y, days)
  | fuel + 1, y, days =>
    if days < yearLength y then (y, days) else yearOf fuel (y + 1) (days - yearLength y)

def monthOf (y : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, m, days => (m, days)
  | fuel + 1, m, days =>
    if days < daysInMonth y m then (m, days) else monthOf y fuel (m + 1) (days - daysInMonth y m)

def civilOfSecs (secs : Nat) : Civil :=
  let days := secs / 86400
  let tod := secs % 86400
  let (y, doy) := yearOf (days + 1) 1970 days
  let (m, dom) := monthOf y 12 1 doy
  { year := y, month := m, day := dom + 1,
    hour := tod / 3600, minute := tod % 3600 / 60, second := tod % 60 }

/-- First second of year 10000; the formatter's documented range ends before it. -/
def FMT_LIMIT : Nat := 253402300800

theorem civilOf_unique (secs : Nat) (c c' : Civil) :
    CivilOf secs c → CivilOf secs c' → c = c' := by sorry
theorem civilOfSecs_spec (secs : Nat) : CivilOf secs (civilOfSecs secs) := by sorry
theorem civilOfSecs_year_lt (secs : Nat) :
    secs < FMT_LIMIT ↔ (civilOfSecs secs).year ≤ 9999 := by sorry
/-- Cross-check against the closed formula, which the model itself never uses. -/
theorem daysBeforeYear_closed (y : Nat) (h : 1970 ≤ y) :
    daysBeforeYear y =
      (y - 1970) * 365 + ((y - 1) / 4 - 492) - ((y - 1) / 100 - 19) + ((y - 1) / 400 - 4) := by
  sorry

example : daysBeforeYear 1973 = 1096 := by decide
example : daysFromCivil 1972 3 1 = 790 := by decide
example : isLeap 2000 = true ∧ isLeap 1900 = false ∧ isLeap 2024 = true ∧ isLeap 2023 = false := by
  decide
#guard daysFromCivil 2018 2 13 * 86400 + 23 * 3600 + 8 * 60 + 32 == 1518563312
#guard daysFromCivil 2012 1 1 * 86400 == 1325376000
#guard civilOfSecs 1518563312 == { year := 2018, month := 2, day := 13, hour := 23, minute := 8, second := 32 }
#guard civilOfSecs (FMT_LIMIT - 1) == { year := 9999, month := 12, day := 31, hour := 23, minute := 59, second := 59 }
#guard (civilOfSecs FMT_LIMIT).year == 10000
#guard daysBeforeYear 10000 * 86400 == FMT_LIMIT

/-! ## 2. RFC 3339 output (`Rfc3339Timestamp: Display`) -/

/-- `w` decimal digits of `n mod 10^w` as ASCII, most significant first. -/
def digitsPad : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => digitsPad w (n / 10) ++ [48 + n % 10]

/-- Precision codes of the adapted formatter: 0 Smart, 1 Seconds, 2 Millis,
3 Micros, 4 Nanos (`format_rfc3339`, `_seconds`, `_millis`, `_micros`, `_nanos`). -/
def fracText (prec nanos : Nat) : List Nat :=
  match prec with
  | 0 => if nanos = 0 then [] else 46 :: digitsPad 9 nanos   -- doc: "smart"
  | 1 => []
  | 2 => 46 :: digitsPad 3 (nanos / 1000000)                  -- truncation
  | 3 => 46 :: digitsPad 6 (nanos / 1000)
  | _ => 46 :: digitsPad 9 nanos

def renderCivil (c : Civil) (prec nanos : Nat) : List Nat :=
  digitsPad 4 c.year ++ [45] ++ digitsPad 2 c.month ++ [45] ++ digitsPad 2 c.day ++ [84] ++
  digitsPad 2 c.hour ++ [58] ++ digitsPad 2 c.minute ++ [58] ++ digitsPad 2 c.second ++
  fracText prec nanos ++ [90]

/-- The bytes the formatter should write for `UNIX_EPOCH + secs s + nanos ns`. -/
def render (secs nanos prec : Nat) : List Nat := renderCivil (civilOfSecs secs) prec nanos

/-- Formatter contract model: `none` is the release's `Err(fmt::Error)`. -/
def formatModel (secs nanos prec : Nat) : Option (List Nat) :=
  if secs < FMT_LIMIT then some (render secs nanos prec) else none

/-- Relational form, independent of the executable `civilOfSecs`. -/
def RenderSpec (secs nanos prec : Nat) (out : List Nat) : Prop :=
  ∃ c, CivilOf secs c ∧ c.year ≤ 9999 ∧ out = renderCivil c prec nanos

theorem render_spec (secs nanos prec : Nat) (h : secs < FMT_LIMIT) :
    RenderSpec secs nanos prec (render secs nanos prec) := by sorry
theorem render_length (secs nanos prec : Nat) (hp : prec ≤ 4) :
    (render secs nanos prec).length =
      match prec with
      | 0 => if nanos = 0 then 20 else 30 | 1 => 20 | 2 => 24 | 3 => 27 | _ => 30 := by sorry

#guard render 0 0 0 == bs "1970-01-01T00:00:00Z"
#guard render 1518563312 0 0 == bs "2018-02-13T23:08:32Z"
#guard render 1325376000 0 0 == bs "2012-01-01T00:00:00Z"
#guard render 0 0 2 == bs "1970-01-01T00:00:00.000Z"
#guard render 1518563312 123000000 2 == bs "2018-02-13T23:08:32.123Z"
#guard render 1518563312 456123000 3 == bs "2018-02-13T23:08:32.456123Z"
#guard render 1518563312 789456123 4 == bs "2018-02-13T23:08:32.789456123Z"
#guard render 0 123000000 0 == bs "1970-01-01T00:00:00.123000000Z"
#guard render 1518563312 999999999 1 == bs "2018-02-13T23:08:32Z"
#guard render (FMT_LIMIT - 1) 0 0 == bs "9999-12-31T23:59:59Z"
#guard formatModel FMT_LIMIT 0 0 == none

/-! ## 3. RFC 3339 parsing (`parse_rfc3339`, `parse_rfc3339_weak`) -/

inductive TErr where
  | outOfRange
  | invalidDigit
  | invalidFormat
  deriving DecidableEq, Repr

def isDigitB (b : Nat) : Bool := 48 ≤ b && b ≤ 57

/-- Nanoseconds denoted by a fraction digit list (values 0–9): the first nine
digits, right-padded with zeros; later digits are truncated (`doc` "any
precision"; truncation rather than rounding is the `release` choice). -/
def nanosOfFrac (ds : List Nat) : Nat :=
  ((ds ++ List.replicate 9 0).take 9).foldl (fun acc d => acc * 10 + d) 0

/-- Duration since the epoch, as (seconds, nanoseconds), of a valid timestamp.
A leap second `:60` is mapped to `:59` (`release`, unit test `leap_second`). -/
def tsValue (y mo d h mi se : Nat) (ds : List Nat) : Nat × Nat :=
  (daysFromCivil y mo d * 86400 + h * 3600 + mi * 60 + min se 59, nanosOfFrac ds)

/-- Offsets that denote UTC (`doc` lists `Z` and `+00:00`; RFC 3339 §5.6 note
allows lower-case `z`; §4.3 `-00:00` is UTC with unknown local offset). -/
def utcOffsetsStrict : List (List Nat) := [bs "Z", bs "z", bs "+00:00", bs "-00:00"]
/-- The weak parser also accepts no offset at all (`doc` item 2). -/
def utcOffsetsWeak : List (List Nat) := [] :: utcOffsetsStrict

/-- Date/time separators: `T`, RFC lower-case `t`; weak also a space. -/
def sepsStrict : List Nat := [84, 116]
def sepsWeak : List Nat := [84, 116, 32]

/-- The text of a timestamp built from its fields: the RFC 3339 §5.6 grammar
restricted to 4-digit years and UTC. `frac = some ds` writes `.` and the digits. -/
def tsText (sep y mo d h mi se : Nat) (frac : Option (List Nat)) (off : List Nat) : List Nat :=
  digitsPad 4 y ++ [45] ++ digitsPad 2 mo ++ [45] ++ digitsPad 2 d ++ [sep] ++
  digitsPad 2 h ++ [58] ++ digitsPad 2 mi ++ [58] ++ digitsPad 2 se ++
  (match frac with | none => [] | some ds => 46 :: ds.map (· + 48)) ++ off

/-- Field ranges (`doc` RFC 3339 §5.6/§5.7, years 1970–9999, second 00–60). -/
def FieldsOK (y mo d h mi se : Nat) : Prop :=
  ValidDate y mo d ∧ y ≤ 9999 ∧ h ≤ 23 ∧ mi ≤ 59 ∧ se ≤ 60

instance (y mo d h mi se : Nat) : Decidable (FieldsOK y mo d h mi se) := by
  unfold FieldsOK; exact inferInstance

/-- A fraction, if present, has at least one digit (`time-secfrac = "." 1*DIGIT`). -/
def FracOK : Option (List Nat) → Prop
  | none => True
  | some ds => ds ≠ [] ∧ ∀ x ∈ ds, x < 10

/-- The documented accepted language of `parse_rfc3339` (`weak = false`) and
`parse_rfc3339_weak` (`weak = true`). -/
def TsWellFormed (weak : Bool) (s : List Nat) : Prop :=
  ∃ sep y mo d h mi se frac off,
    sep ∈ (if weak then sepsWeak else sepsStrict) ∧
    off ∈ (if weak then utcOffsetsWeak else utcOffsetsStrict) ∧
    FieldsOK y mo d h mi se ∧ FracOK frac ∧
    s = tsText sep y mo d h mi se frac off

/-- Value of a well-formed timestamp. -/
def TsDenotes (weak : Bool) (s : List Nat) (v : Nat × Nat) : Prop :=
  ∃ sep y mo d h mi se frac off,
    sep ∈ (if weak then sepsWeak else sepsStrict) ∧
    off ∈ (if weak then utcOffsetsWeak else utcOffsetsStrict) ∧
    FieldsOK y mo d h mi se ∧ FracOK frac ∧
    s = tsText sep y mo d h mi se frac off ∧ v = tsValue y mo d h mi se (frac.getD [])

/-! ### 3.1 Shared prefix (positions 0–18)

Error precedence is `release` (the documentation only names the three error
kinds): format/length checks, then any non-digit in a digit position gives
`InvalidDigit`, then any field out of range gives `OutOfRange`, then the
suffix from position 19. -/

def at_ (s : List Nat) (i : Nat) : Nat := s.getD i 0
def digitPositions : List Nat := [0, 1, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 18]
def num2 (s : List Nat) (i : Nat) : Nat := (at_ s i - 48) * 10 + (at_ s (i + 1) - 48)

/-- Prefix check; on success returns the (unvalidated-suffix) fields. -/
def tsPrefix (seps : List Nat) (s : List Nat) : Res TErr (Nat × Nat × Nat × Nat × Nat × Nat) :=
  if s.length < 19 then .err .invalidFormat
  else if at_ s 4 ≠ 45 ∨ at_ s 7 ≠ 45 ∨ at_ s 10 ∉ seps ∨ at_ s 13 ≠ 58 ∨ at_ s 16 ≠ 58 then
    .err .invalidFormat
  else if digitPositions.any (fun i => !isDigitB (at_ s i)) then .err .invalidDigit
  else
    let y := num2 s 0 * 100 + num2 s 2
    let mo := num2 s 5
    let d := num2 s 8
    let h := num2 s 11
    let mi := num2 s 14
    let se := num2 s 17
    if decide (FieldsOK y mo d h mi se) then .ok (y, mo, d, h, mi, se) else .err .outOfRange

/-! ### 3.2 Suffix: documented contract -/

/-- `doc` suffix from position 19: optional `.`+digits, then an accepted offset.
Errors where the release also rejects are `release` (non-digit inside the
fraction or a misplaced `Z`/`+`: `InvalidDigit`; otherwise `InvalidFormat`).
Inputs the release accepts but the documentation does not (empty fraction,
bytes after the offset, a non-UTC offset after a fraction) get `InvalidFormat`. -/
def suffixDoc (offs : List (List Nat)) (rest : List Nat) : Res TErr (List Nat) :=
  match rest with
  | 46 :: t =>
    let ds := t.takeWhile isDigitB
    let u := t.dropWhile isDigitB
    if ds ≠ [] ∧ u ∈ offs then .ok (ds.map (· - 48))
    else match u with
      | [] => .err .invalidFormat
      | 90 :: [] => .err .invalidFormat
      | 90 :: _ => .err .invalidDigit
      | 43 :: v => if v.length = 5 then .err .invalidFormat else .err .invalidDigit
      | _ => .err .invalidDigit
  | _ => if rest ∈ offs then .ok [] else .err .invalidFormat

/-- `doc`: `parse_rfc3339_weak` as (seconds, nanoseconds) since the epoch. -/
def parseWeakDoc (s : List Nat) : Res TErr (Nat × Nat) :=
  match tsPrefix sepsWeak s with
  | .err e => .err e
  | .ok (y, mo, d, h, mi, se) =>
    match suffixDoc utcOffsetsWeak (s.drop 19) with
    | .err e => .err e
    | .ok ds => .ok (tsValue y mo d h mi se ds)

/-- `doc`: `parse_rfc3339`. The leading checks are `release` precedence: a
string shorter than 20 bytes, a byte 10 that is not `T`/`t`, or an end that is
not an accepted offset is `InvalidFormat` before anything else. -/
def parseStrictDoc (s : List Nat) : Res TErr (Nat × Nat) :=
  if s.length < 20 ∨ at_ s 10 ∉ sepsStrict ∨
      ¬ (utcOffsetsStrict.any (fun o => o ≠ [] ∧ s.drop (s.length - o.length) = o)) then
    .err .invalidFormat
  else
    match tsPrefix sepsStrict s with
    | .err e => .err e
    | .ok (y, mo, d, h, mi, se) =>
      match suffixDoc utcOffsetsStrict (s.drop 19) with
      | .err e => .err e
      | .ok ds => .ok (tsValue y mo d h mi se ds)

theorem parseWeakDoc_ok_iff (s : List Nat) (v : Nat × Nat) :
    parseWeakDoc s = .ok v ↔ TsDenotes true s v := by sorry
theorem parseStrictDoc_ok_iff (s : List Nat) (v : Nat × Nat) :
    parseStrictDoc s = .ok v ↔ TsDenotes false s v := by sorry
theorem parseStrictDoc_ok_weak (s : List Nat) (v : Nat × Nat) :
    parseStrictDoc s = .ok v → parseWeakDoc s = .ok v := by sorry
/-- Round trip with the formatter: the documented reading of `render`. -/
theorem parse_render (secs nanos prec : Nat) (hs : secs < FMT_LIMIT) (hn : nanos < NS)
    (hp : prec ≤ 4) :
    parseStrictDoc (render secs nanos prec) =
      .ok (secs, match prec with
                 | 0 => nanos | 1 => 0 | 2 => nanos / 1000000 * 1000000
                 | 3 => nanos / 1000 * 1000 | _ => nanos) := by sorry
theorem parseWeakDoc_value_lt (s : List Nat) (a b : Nat) :
    parseWeakDoc s = .ok (a, b) → a < FMT_LIMIT ∧ b < NS := by sorry

/-! ### 3.3 Suffix: observed release behaviour (`observed`, not a contract)

The release scans from byte 20 after a `.`: a `Z` ends the scan if it is the
last byte, a `+` ends it if exactly five bytes follow (their content is not
checked), any other non-digit is `InvalidDigit`; an empty digit run is
accepted. Without a `.`, any input of length 20–25 whose byte 19 is `Z` is
accepted whatever follows. Lower-case `t`/`z` and `-00:00` are rejected. -/

def fracScanObs (len : Nat) : Nat → List Nat → Res TErr (List Nat)
  | _, [] => .ok []
  | i, b :: t =>
    if b = 90 then (if i = len - 1 then .ok [] else .err .invalidDigit)
    else if b = 43 then (if i + 6 = len then .ok [] else .err .invalidDigit)
    else if isDigitB b then
      match fracScanObs len (i + 1) t with
      | .ok ds => .ok ((b - 48) :: ds)
      | .err e => .err e
    else .err .invalidDigit

def suffixObs (s : List Nat) : Res TErr (List Nat) :=
  if s.length > 19 ∧ at_ s 19 = 46 then fracScanObs s.length 20 (s.drop 20)
  else if s.length = 19 then .ok []
  else if s.length ≤ 25 ∧ (at_ s 19 = 90 ∨ s.drop 19 = bs "+00:00") then .ok []
  else .err .invalidFormat

def parseWeakObs (s : List Nat) : Res TErr (Nat × Nat) :=
  match tsPrefix [84, 32] s with
  | .err e => .err e
  | .ok (y, mo, d, h, mi, se) =>
    match suffixObs s with
    | .err e => .err e
    | .ok ds => .ok (tsValue y mo d h mi se ds)

def parseStrictObs (s : List Nat) : Res TErr (Nat × Nat) :=
  if s.length < 20 ∨ at_ s 10 ≠ 84 ∨ (at_ s (s.length - 1) ≠ 90 ∧ s.drop (s.length - 6) ≠ bs "+00:00")
  then .err .invalidFormat
  else parseWeakObs s

/-- Every input the documented contract accepts with an upper-case `T`/` `
separator and a `Z`/`+00:00`/absent offset, the release also accepts with the
same value (completeness of the release on the canonical language). -/
theorem weak_doc_canonical_obs (sep y mo d h mi se : Nat) (frac : Option (List Nat))
    (off : List Nat) (hsep : sep ∈ [84, 32]) (hoff : off ∈ [[], bs "Z", bs "+00:00"])
    (hf : FieldsOK y mo d h mi se) (hfr : FracOK frac) :
    parseWeakObs (tsText sep y mo d h mi se frac off) = parseWeakDoc (tsText sep y mo d h mi se frac off) := by
  sorry
/-- Where both reject, they report the same error, unless byte 10 is the
lower-case `t` that only the documented contract admits. -/
theorem weak_err_agree (s : List Nat) (e e' : TErr) (ht : at_ s 10 ≠ 116) :
    parseWeakObs s = .err e → parseWeakDoc s = .err e' → e = e' := by sorry

-- Documented and native test vectors.
#guard parseStrictDoc (bs "1970-01-01T00:00:00Z") == .ok (0, 0)
#guard parseStrictDoc (bs "2018-02-13T23:08:32Z") == .ok (1518563312, 0)
#guard parseStrictDoc (bs "2012-01-01T00:00:00+00:00") == .ok (1325376000, 0)
#guard parseStrictDoc (bs "2016-12-31T23:59:60Z") == .ok (1483228799, 0)
#guard parseStrictDoc (bs "1970-01-01T00:00:00.123Z") == .ok (0, 123000000)
#guard parseStrictDoc (bs "9999-12-31T23:59:59Z") == .ok (253402300799, 0)
#guard parseStrictDoc (bs "1970-01-01T00:00:00.1234567891Z") == .ok (0, 123456789)
#guard parseStrictDoc (bs "1970-00-01T00:00:00Z") == .err .outOfRange
#guard parseStrictDoc (bs "1970-02-30T00:00:00Z") == .err .outOfRange
#guard parseStrictDoc (bs "2100-02-29T00:00:00Z") == .err .outOfRange
#guard parseStrictDoc (bs "1970-12-30T24:00:00Z") == .err .outOfRange
#guard parseStrictDoc (bs "1969-12-31T23:59:59Z") == .err .outOfRange
#guard parseStrictDoc (bs "1970-01-01 00:00:00") == .err .invalidFormat
#guard parseStrictDoc (bs "2012-01-01T00:00:00 +00:00") == .err .invalidFormat
#guard parseStrictDoc (bs "2012-01-01T00:00:00+00") == .err .invalidFormat
#guard parseWeakDoc (bs "1970-01-01 00:00:00") == .ok (0, 0)
#guard parseWeakDoc (bs "1970-01-01 00:00:00.000123") == .ok (0, 123000)
#guard parseWeakDoc (bs "1970-01-01T00:00:00.000123+00:00") == .ok (0, 123000)
#guard parseWeakDoc (bs "1970-01-01 00:00:00Z") == .ok (0, 0)
#guard parseWeakDoc (bs "1970-01-01T00:00:00.12a") == .err .invalidDigit
#guard parseWeakDoc (bs "1970-13-01T00:00:00Zjunkjunkjunk") == .err .outOfRange
-- `doc` (RFC 3339 §5.6 note, §4.3): accepted by the contract, rejected by the release.
#guard parseStrictDoc (bs "1970-01-01t00:00:00z") == .ok (0, 0)
#guard parseStrictObs (bs "1970-01-01t00:00:00z") == .err .invalidFormat
#guard parseStrictDoc (bs "1970-01-01T00:00:00-00:00") == .ok (0, 0)
#guard parseStrictObs (bs "1970-01-01T00:00:00-00:00") == .err .invalidFormat
-- `observed` deviations: accepted by the release, rejected by the contract.
#guard parseStrictObs (bs "1970-01-01T00:00:00ZZZZZ") == .ok (0, 0)
#guard parseStrictDoc (bs "1970-01-01T00:00:00ZZZZZ") == .err .invalidFormat
#guard parseWeakObs (bs "1970-01-01 00:00:00Zjunk") == .ok (0, 0)
#guard parseWeakDoc (bs "1970-01-01 00:00:00Zjunk") == .err .invalidFormat
#guard parseStrictObs (bs "1970-01-01T00:00:00.Z") == .ok (0, 0)
#guard parseStrictDoc (bs "1970-01-01T00:00:00.Z") == .err .invalidFormat
#guard parseStrictObs (bs "1970-01-01T00:00:00.1+0X00Z") == .ok (0, 100000000)
#guard parseStrictDoc (bs "1970-01-01T00:00:00.1+0X00Z") == .err .invalidFormat
#guard parseWeakObs (bs "1970-01-01 00:00:00.5+05:30") == .ok (0, 500000000)
#guard parseWeakDoc (bs "1970-01-01 00:00:00.5+05:30") == .err .invalidFormat
#guard parseWeakObs (bs "1970-01-01 00:00:00.") == .ok (0, 0)
-- agreement on release errors
#guard parseWeakObs (bs "1970-01-01T00:00:00.+0530") == .err .invalidDigit
#guard parseWeakDoc (bs "1970-01-01T00:00:00.+0530") == .err .invalidDigit
#guard parseWeakObs (bs "1970-01-01T00:00:00.5-05:30") == .err .invalidDigit
#guard parseWeakDoc (bs "1970-01-01T00:00:00.5-05:30") == .err .invalidDigit
#guard parseStrictObs (bs "1970-13-01T00:00:00Zjunkjunkjunk") == .err .invalidFormat
#guard parseStrictDoc (bs "1970-13-01T00:00:00Zjunkjunkjunk") == .err .invalidFormat

/-! ## 4. Duration parsing (`parse_duration`)

Grammar (`doc`): after optional whitespace, one or more spans, each an
integer, an optional `.` and fraction digits, optional whitespace, and a unit
word; spans are separated by optional whitespace (none needed after a unit,
as in `1.234s0.345ms`); trailing whitespace is allowed. The exact input `0`
is accepted as zero (`release`, test `allow_0_with_no_unit`). Whitespace is
Unicode `White_Space` (= `char::is_whitespace`); unit characters are ASCII
letters and U+00B5 MICRO SIGN. Input is valid UTF-8; offsets count bytes.

Value (`doc`): the exact rational sum of `number × unit` over all spans. A
result is an error `NumberOverflow` iff, scanning spans left to right, the
first problem met is: an integer literal above `u64::MAX` (`release`
precedence: detected while reading digits); a span whose value is not a whole
number of nanoseconds (`doc`: "values below 1ns are not supported"); a
sub-second span (`ns`, `us`, `ms`) whose integer part exceeds `u64::MAX`
nanoseconds (`doc`: "the maximum duration written with subseconds unit");
a running total above `Duration::MAX`.

Release deviations are switches of `Mode`; `docMode` has none and
`releaseMode` has all (see NOTES.md for one witness each). -/

def isWS (c : Nat) : Bool :=
  [0x09, 0x0A, 0x0B, 0x0C, 0x0D, 0x20, 0x85, 0xA0, 0x1680,
   0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007, 0x2008, 0x2009, 0x200A,
   0x2028, 0x2029, 0x202F, 0x205F, 0x3000].contains c
def isDigitC (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def isUnitC (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 0xB5

/-- UTF-8 decoding with byte offsets (Unicode Table 3-7, well-formed only). -/
def isCont (b : Nat) : Bool := 0x80 ≤ b && b ≤ 0xBF
def decodeAt : List Nat → Nat → Option (List (Nat × Nat))
  | [], _ => some []
  | b :: rest, o =>
    if b < 0x80 then (decodeAt rest (o + 1)).map ((b, o) :: ·)
    else if 0xC2 ≤ b ∧ b ≤ 0xDF then
      match rest with
      | c1 :: r => if isCont c1 then (decodeAt r (o + 2)).map (((b % 32) * 64 + c1 % 64, o) :: ·) else none
      | _ => none
    else if 0xE0 ≤ b ∧ b ≤ 0xEF then
      match rest with
      | c1 :: c2 :: r =>
        let lo := if b = 0xE0 then 0xA0 else 0x80
        let hi := if b = 0xED then 0x9F else 0xBF
        if lo ≤ c1 ∧ c1 ≤ hi ∧ isCont c2 then
          (decodeAt r (o + 3)).map (((b % 16) * 4096 + (c1 % 64) * 64 + c2 % 64, o) :: ·)
        else none
      | _ => none
    else if 0xF0 ≤ b ∧ b ≤ 0xF4 then
      match rest with
      | c1 :: c2 :: c3 :: r =>
        let lo := if b = 0xF0 then 0x90 else 0x80
        let hi := if b = 0xF4 then 0x8F else 0xBF
        if lo ≤ c1 ∧ c1 ≤ hi ∧ isCont c2 ∧ isCont c3 then
          (decodeAt r (o + 4)).map
            (((b % 8) * 262144 + (c1 % 64) * 4096 + (c2 % 64) * 64 + c3 % 64, o) :: ·)
        else none
      | _ => none
    else none

/-- The `&str` invariant of the release argument. -/
def ValidUtf8 (s : List Nat) : Prop := (decodeAt s 0).isSome

inductive DErr where
  | invalidCharacter (off : Nat)
  | numberExpected (off : Nat)
  | unknownUnit (start stop : Nat) (unit : List Nat) (value : Nat)
  | numberOverflow
  | empty
  deriving DecidableEq, Repr

inductive UnitK where
  | ns | us | ms | s | min | h | d | w | mo | y
  deriving DecidableEq, Repr

def scalars (str : String) : List Nat := str.toList.map Char.toNat

/-- Unit words (`doc` list plus the "few variations" of the error message:
`release` `Unit::from_str`). Matched on scalar values. -/
def unitTable : List (List Nat × UnitK) :=
  [ (scalars "nanos", .ns), (scalars "nsec", .ns), (scalars "ns", .ns),
    (scalars "usec", .us), (scalars "us", .us), ([0xB5, 115], .us),
    (scalars "millis", .ms), (scalars "msec", .ms), (scalars "ms", .ms),
    (scalars "seconds", .s), (scalars "second", .s), (scalars "secs", .s),
    (scalars "sec", .s), (scalars "s", .s),
    (scalars "minutes", .min), (scalars "minute", .min), (scalars "min", .min),
    (scalars "mins", .min), (scalars "m", .min),
    (scalars "hours", .h), (scalars "hour", .h), (scalars "hr", .h),
    (scalars "hrs", .h), (scalars "h", .h),
    (scalars "days", .d), (scalars "day", .d), (scalars "d", .d),
    (scalars "weeks", .w), (scalars "week", .w), (scalars "wk", .w),
    (scalars "wks", .w), (scalars "w", .w),
    (scalars "months", .mo), (scalars "month", .mo), (scalars "M", .mo),
    (scalars "years", .y), (scalars "year", .y), (scalars "yr", .y),
    (scalars "yrs", .y), (scalars "y", .y) ]

def lookupUnit (word : List Nat) : Option UnitK := (unitTable.find? (·.1 == word)).map (·.2)

/-- Unit length in nanoseconds (`doc`: month = 30.44 d = 2 630 016 s,
year = 365.25 d = 31 557 600 s). -/
def scaleNs : UnitK → Nat
  | .ns => 1 | .us => 1000 | .ms => 1000000 | .s => NS | .min => 60 * NS
  | .h => 3600 * NS | .d => 86400 * NS | .w => 604800 * NS
  | .mo => 2630016 * NS | .y => 31557600 * NS

def subSecond (u : UnitK) : Bool := scaleNs u < NS

/-- `Duration::MAX` in nanoseconds. -/
def DURMAX : Nat := U64MAX * NS + (NS - 1)

/-- Release deviations, each switchable. -/
structure Mode where
  /-- R1: whitespace inside a number (between digits, around/after `.`) is skipped. -/
  wsInNumber : Bool
  /-- R2: `NumberExpected` reports where the scan for a new span began. -/
  neAtScanStart : Bool
  /-- R3: a 20th fraction digit is `NumberOverflow` while scanning. -/
  fracDigitLimit : Bool
  /-- R4: any fraction on a nanosecond unit is `NumberOverflow`. -/
  nsFracOverflow : Bool
  /-- R5: fraction numerator × per-unit factor must fit `u64`. -/
  fracMulLimit : Bool
  /-- R6: fractions of h/d/w/M/y must be whole seconds. -/
  wholeSecFrac : Bool
  /-- R7: sub-second accumulator `nanos + n·scale` must fit `u64`. -/
  nanosAccLimit : Bool
  /-- R8: `Duration::new` panics when the total is exactly `2^64` s via a nanosecond carry. -/
  panicAtBoundary : Bool
  deriving DecidableEq, Repr

def docMode : Mode := ⟨false, false, false, false, false, false, false, false⟩
/-- `observed` release behaviour. -/
def releaseMode : Mode := ⟨true, true, true, true, true, true, true, true⟩

/-- One scanned span: integer literal, optional fraction digits, unit word
(scalars and its byte range). -/
structure Span where
  n : Nat
  frac : Option (List Nat)
  start : Nat
  stop : Nat
  word : List Nat
  deriving DecidableEq, Repr

abbrev Chars := List (Nat × Nat)

def offAt (len : Nat) : Chars → Nat
  | [] => len
  | (_, o) :: _ => o

def skipWs : Chars → Chars
  | [] => []
  | (c, o) :: r => if isWS c then skipWs r else (c, o) :: r

/-- Integer digits. `doc`: contiguous; R1: whitespace skipped. -/
def scanInt (m : Mode) (n : Nat) : Chars → Res DErr (Nat × Chars)
  | [] => .ok (n, [])
  | (c, o) :: r =>
    if isDigitC c then
      if n * 10 + (c - 48) > U64MAX then .err .numberOverflow
      else scanInt m (n * 10 + (c - 48)) r
    else if m.wsInNumber ∧ isWS c then scanInt m n r
    else .ok (n, (c, o) :: r)

/-- `doc` fraction after the `.` at `dot`: at least one digit, contiguous. -/
def scanFracDoc (m : Mode) (dot : Nat) (cs : Chars) : Res DErr (List Nat × Chars) :=
  let ds := cs.takeWhile (fun p => isDigitC p.1)
  if ds = [] then .err (.invalidCharacter dot)
  else if m.fracDigitLimit ∧ ds.length ≥ 20 then .err .numberOverflow
  else .ok (ds.map (·.1 - 48), cs.dropWhile (fun p => isDigitC p.1))

/-- `observed` fraction scan (R1): digits and whitespace are consumed and move
the error position `pos` to the next character; a unit character or the end
stops; any other character is `InvalidCharacter pos`; no digit at all is
`InvalidCharacter pos`. -/
def scanFracObs (m : Mode) (len : Nat) (pos : Nat) (acc : List Nat) : Chars → Res DErr (List Nat × Chars)
  | [] => if acc = [] then .err (.invalidCharacter pos) else .ok (acc.reverse, [])
  | (c, o) :: r =>
    if isDigitC c then
      if m.fracDigitLimit ∧ acc.length + 1 ≥ 20 then .err .numberOverflow
      else scanFracObs m len (offAt len r) ((c - 48) :: acc) r
    else if isWS c then scanFracObs m len (offAt len r) acc r
    else if isUnitC c then
      if acc = [] then .err (.invalidCharacter pos) else .ok (acc.reverse, (c, o) :: r)
    else .err (.invalidCharacter pos)

/-- Tokenizer: the spans read before the first scanning error, and that error
(if any). Scanning errors of span k+1 are reported only after span k is
evaluated, which the evaluator below respects. `fuel` bounds the span count. -/
def tokenize (m : Mode) (len : Nat) : Nat → Bool → Nat → Chars → List Span × Option DErr
  | 0, _, _, _ => ([], none)
  | fuel + 1, first, scanStart, cs =>
    match skipWs cs with
    | [] => ([], if first then some .empty else none)
    | (c, o) :: r =>
      if !isDigitC c then ([], some (.numberExpected (if m.neAtScanStart then scanStart else o)))
      else
        match scanInt m (c - 48) r with
        | .err e => ([], some e)
        | .ok (n, r1) =>
          let fr : Res DErr (Option (List Nat) × Chars) :=
            match r1 with
            | (46, dot) :: r2 =>
              if m.wsInNumber then
                match scanFracObs m len dot [] r2 with
                | .ok (ds, r3) => .ok (some ds, r3)
                | .err e => .err e
              else
                match scanFracDoc m dot r2 with
                | .ok (ds, r3) => .ok (some ds, r3)
                | .err e => .err e
            | _ => .ok (none, r1)
          match fr with
          | .err e => ([], some e)
          | .ok (frac, r3) =>
            match skipWs r3 with
            | [] => ([⟨n, frac, len, len, []⟩], none)
            | (c4, o4) :: r4 =>
              if isDigitC c4 then ([⟨n, frac, o4, o4, []⟩], none)   -- doc: "unit needed"
              else if !isUnitC c4 then ([], some (.invalidCharacter o4))
              else
                let word := ((c4, o4) :: r4).takeWhile (fun p => isUnitC p.1)
                let after := ((c4, o4) :: r4).dropWhile (fun p => isUnitC p.1)
                let sp (stop : Nat) : Span := ⟨n, frac, o4, stop, word.map (·.1)⟩
                match after with
                | [] => ([sp len], none)
                | (c5, o5) :: r5 =>
                  if isDigitC c5 then
                    let (sps, e) := tokenize m len fuel false o5 ((c5, o5) :: r5)
                    (sp o5 :: sps, e)
                  else if isWS c5 then
                    let (sps, e) := tokenize m len fuel false (offAt len r5) r5
                    (sp o5 :: sps, e)
                  else ([], some (.invalidCharacter o5))

/-- Add `secPart` seconds and `nsecPart` nanoseconds (the release split) to the
running total; `none` is a panic (R8 only). -/
def addPart (m : Mode) (acc secPart nsecPart : Nat) : Option (Res DErr Nat) :=
  let nsum := acc % NS + nsecPart
  if m.nanosAccLimit ∧ nsum > U64MAX then some (.err .numberOverflow)
  else
    let acc' := acc + secPart * NS + nsecPart
    if acc' ≤ DURMAX then some (.ok acc')
    else if m.panicAtBoundary ∧ nsum = NS ∧ acc' = (U64MAX + 1) * NS then none
    else some (.err .numberOverflow)

/-- Release multiplier for a fraction numerator (`release` `parse_unit`). -/
def fracFactor : UnitK → Nat
  | .ns => 1 | .us => 1000 | .ms => 1000000 | .s => NS | .min => 60 * NS
  | .h => 3600 | .d => 86400 | .w => 604800 | .mo => 2630016 | .y => 31557600

def wholeSecUnit (u : UnitK) : Bool := scaleNs u ≥ 3600 * NS

def evalSpan (m : Mode) (acc : Nat) (sp : Span) (bytes : List Nat) : Option (Res DErr Nat) :=
  match lookupUnit sp.word with
  | none => some (.err (.unknownUnit sp.start sp.stop ((bytes.drop sp.start).take (sp.stop - sp.start)) sp.n))
  | some u =>
    let vInt := sp.n * scaleNs u
    if subSecond u ∧ vInt > U64MAX then some (.err .numberOverflow)
    else
      match addPart m acc (if subSecond u then 0 else vInt / NS) (if subSecond u then vInt else 0) with
      | none => none
      | some (.err e) => some (.err e)
      | some (.ok acc1) =>
        match sp.frac with
        | none => some (.ok acc1)
        | some ds =>
          let k := ds.length
          let num := ds.foldl (fun a d => a * 10 + d) 0
          if m.nsFracOverflow ∧ u = .ns then some (.err .numberOverflow)
          else if m.fracMulLimit ∧ num * fracFactor u > U64MAX then some (.err .numberOverflow)
          else if m.wholeSecFrac ∧ wholeSecUnit u ∧ (num * (scaleNs u / NS)) % 10 ^ k ≠ 0 then
            some (.err .numberOverflow)
          else if (num * scaleNs u) % 10 ^ k ≠ 0 then some (.err .numberOverflow)
          else
            let v := num * scaleNs u / 10 ^ k
            if wholeSecUnit u then addPart m acc1 (v / NS) (v % NS) else addPart m acc1 0 v

def evalSpans (m : Mode) (bytes : List Nat) : Nat → List Span → Option (Res DErr Nat)
  | acc, [] => some (.ok acc)
  | acc, sp :: rest =>
    match evalSpan m acc sp bytes with
    | some (.ok acc') => evalSpans m bytes acc' rest
    | r => r

/-- The duration parser model, in total nanoseconds. `none`: panic (or invalid
UTF-8, which the contract excludes by premise). -/
def durationModel (m : Mode) (s : List Nat) : Option (Res DErr Nat) :=
  if s = [48] then some (.ok 0)
  else
    match decodeAt s 0 with
    | none => none
    | some cs =>
      let (spans, tail) := tokenize m s.length (cs.length + 1) true 0 cs
      match evalSpans m s 0 spans with
      | some (.ok v) => some (match tail with | none => .ok v | some e => .err e)
      | r => r

def durationDoc (s : List Nat) : Option (Res DErr Nat) := durationModel docMode s
/-- `observed`. -/
def durationObs (s : List Nat) : Option (Res DErr Nat) := durationModel releaseMode s
/-- `docMode` with only R2: the release's `NumberExpected` offset convention. -/
def docModeNE : Mode := { docMode with neAtScanStart := true }

/-- Whitespace directly after a number's digit or `.` that the release absorbs
into the number (R1): a digit or a `.` preceded by a digit (possibly across
whitespace), followed by whitespace, where the `.` itself or the next
non-whitespace character is a digit or `.`. Conservative (may flag inputs
on which both modes still agree). -/
def wsInNumberAt : List Nat → Bool
  | [] => false
  | c :: rest =>
    let next := rest.dropWhile isWS
    let here :=
      (isDigitC c || c == 46) && (match rest with | x :: _ => isWS x | [] => false) &&
      (c == 46 || (match next with | x :: _ => isDigitC x || x == 46 | [] => false))
    here || wsInNumberAt rest

/-- Drop `.` that cannot be part of a number (not preceded by a digit across whitespace). -/
def numberDots : Option Nat → List Nat → List Nat
  | _, [] => []
  | prev, c :: rest =>
    let c' := if c == 46 && !(match prev with | some p => isDigitC p | none => false) then 0 else c
    numberDots (if isWS c then prev else some c) rest |> (c' :: ·)

def wsInNumber (s : List Nat) : Bool :=
  match decodeAt s 0 with
  | some cs => wsInNumberAt (numberDots none (cs.map (·.1)))
  | none => false

def WsInNumber (s : List Nat) : Prop := wsInNumber s = true

/-- Spans whose evaluation avoids every release limit R3–R8 (sufficient premise). -/
def simpleSpan (sp : Span) : Bool :=
  match lookupUnit sp.word with
  | none => true
  | some u =>
    (match sp.frac with
     | none => true
     | some ds =>
       ds.length ≤ (if u = .min then 8 else 9) && u != .ns &&
       (!wholeSecUnit u || (ds.foldl (fun a d => a * 10 + d) 0 * (scaleNs u / NS)) % 10 ^ ds.length == 0)) &&
    (!subSecond u || sp.n * scaleNs u + (NS - 1) ≤ U64MAX)

def simpleSpans (s : List Nat) : Bool :=
  match decodeAt s 0 with
  | some cs => (tokenize docMode s.length (cs.length + 1) true 0 cs).1.all simpleSpan
  | none => false

def SimpleSpans (s : List Nat) : Prop := simpleSpans s = true

/-! ### 4.1 Model-level relations (proof obligations on the models) -/

/-- Soundness of release successes: every value the release returns is the
documented value. -/
theorem obs_ok_sound (s : List Nat) (v : Nat) (hu : ValidUtf8 s) (hw : ¬ WsInNumber s) :
    durationObs s = some (.ok v) → durationDoc s = some (.ok v) := by sorry
/-- Release errors other than `NumberOverflow` are the documented errors, with
the release `NumberExpected` offset convention. -/
theorem obs_err_sound (s : List Nat) (e : DErr) (hu : ValidUtf8 s) (hw : ¬ WsInNumber s) :
    durationObs s = some (.err e) → e ≠ .numberOverflow → durationModel docModeNE s = some (.err e) := by
  sorry
/-- The release panics only where the documented result is `NumberOverflow`. -/
theorem obs_panic_doc (s : List Nat) (hu : ValidUtf8 s) :
    durationObs s = none → durationDoc s = some (.err .numberOverflow) := by sorry
/-- Completeness of the release on simple inputs. -/
theorem obs_complete_simple (s : List Nat) (v : Nat) (hu : ValidUtf8 s) (hw : ¬ WsInNumber s)
    (hs : SimpleSpans s) : durationDoc s = some (.ok v) → durationObs s = some (.ok v) := by sorry
/-- The documented model never panics on valid UTF-8 and stays in range. -/
theorem doc_total (s : List Nat) (hu : ValidUtf8 s) :
    ∃ r, durationDoc s = some r ∧ ∀ v, r = .ok v → v ≤ DURMAX := by sorry
/-- The documented `NumberExpected` offset is that of a non-whitespace, non-digit character. -/
theorem ne_offset_doc (s : List Nat) (o : Nat) (hu : ValidUtf8 s) :
    durationDoc s = some (.err (.numberExpected o)) →
    ∃ c, (c, o) ∈ (decodeAt s 0).getD [] ∧ isWS c = false ∧ isDigitC c = false := by sorry

/-! ### 4.2 Test vectors (crate docs and unit tests; native release) -/

def dv (secs nanos : Nat) : Option (Res DErr Nat) := some (.ok (secs * NS + nanos))

#guard durationDoc (bs "2h 37min") == dv 9420 0
#guard durationDoc (bs "32ms") == dv 0 32000000
#guard durationDoc (bs "4.2s") == dv 4 200000000
#guard durationDoc (bs "12h 5min 2ns") == dv (12 * 3600 + 5 * 60) 2
#guard durationDoc (bs "15days 2min 2s") == dv (15 * 86400 + 122) 0
#guard durationDoc (bs "20 min 17 nsec ") == dv 1200 17
#guard durationDoc (bs "1.234s0.345ms0.678us0ns") == dv 1 234345678
#guard durationDoc (bs "1.234s 1.345ms 1.678us 1ns") == dv 1 235346679
#guard durationDoc (bs "1.123456789s") == dv 1 123456789
#guard durationDoc (bs "12M") == dv 31560192 0
#guard durationDoc (bs "17y") == dv 536479200 0
#guard durationDoc ([49, 54, 51, 0xC2, 0xB5, 115]) == dv 0 163000
#guard durationDoc (bs "2.5h") == dv 9000 0
#guard durationDoc (bs "0") == dv 0 0
#guard durationDoc (bs "0.000123456789s") == some (.err .numberOverflow)
#guard durationDoc (bs "17.5nsec") == some (.err .numberOverflow)
#guard durationDoc (bs "3.0001us") == some (.err .numberOverflow)
#guard durationDoc (bs "0.00000005d") == dv 0 4320000   -- doc: 4.32 ms; release overflows (R6)
#guard durationObs (bs "0.00000005d") == some (.err .numberOverflow)
#guard durationDoc (bs "100000000000000000000ns") == some (.err .numberOverflow)
#guard durationDoc (bs "100000000000000ms") == some (.err .numberOverflow)
#guard durationDoc (bs "10000000000000y") == some (.err .numberOverflow)
#guard durationDoc (bs "") == some (.err .empty)
#guard durationDoc (bs "   ") == some (.err .empty)
#guard durationDoc (bs "\r") == some (.err .empty)
#guard durationDoc ([0]) == some (.err (.numberExpected 0))
#guard durationDoc (bs "1~") == some (.err (.invalidCharacter 1))
#guard durationDoc ([49, 78, 0xC3, 0xA5]) == some (.err (.invalidCharacter 2))
#guard durationDoc (bs "123") == some (.err (.unknownUnit 3 3 [] 123))
#guard durationDoc (bs "10 months 1") == some (.err (.unknownUnit 11 11 [] 1))
#guard durationDoc (bs "10nights") == some (.err (.unknownUnit 2 8 (bs "nights") 10))
#guard durationDoc (bs "222nsec221nanosmsec7s5msec572s") ==
  some (.err (.unknownUnit 10 19 (bs "nanosmsec") 221))
#guard durationDoc (bs "1.s") == some (.err (.invalidCharacter 1))
#guard durationDoc (bs "1..s") == some (.err (.invalidCharacter 1))
#guard durationDoc (bs ".1s") == some (.err (.numberExpected 0))
#guard durationDoc (bs "1.5x") == some (.err (.unknownUnit 3 4 (bs "x") 1))
#guard durationDoc (bs "1h m") == some (.err (.numberExpected 3))
-- the release agrees on all of the above except where marked
#guard durationObs (bs "2h 37min") == dv 9420 0
#guard durationObs (bs "1.234s0.345ms0.678us0ns") == dv 1 234345678
#guard durationObs (bs "222nsec221nanosmsec7s5msec572s") ==
  some (.err (.unknownUnit 10 19 (bs "nanosmsec") 221))
#guard durationObs (bs "1Nå") == some (.err (.invalidCharacter 2))
-- `observed` deviations (one per switch; see NOTES.md)
#guard durationObs (bs "1 2s") == dv 12 0                                     -- R1
#guard durationDoc (bs "1 2s") == some (.err (.unknownUnit 2 2 [] 1))
#guard durationObs (bs "1. 5s") == dv 1 500000000                             -- R1
#guard durationDoc (bs "1. 5s") == some (.err (.invalidCharacter 1))
#guard durationObs (bs "1s  x") == some (.err (.numberExpected 3))            -- R2
#guard durationDoc (bs "1s  x") == some (.err (.numberExpected 4))
#guard durationObs (bs "  x") == some (.err (.numberExpected 0))
#guard durationDoc (bs "  x") == some (.err (.numberExpected 2))
#guard durationObs (bs "1.00000000000000000000s") == some (.err .numberOverflow)  -- R3
#guard durationDoc (bs "1.00000000000000000000s") == dv 1 0
#guard durationObs (bs "1.0000000000000000000s") == dv 1 0
#guard durationObs (bs "1.0ns") == some (.err .numberOverflow)                -- R4
#guard durationDoc (bs "1.0ns") == dv 0 1
#guard durationObs (bs "0.999999999min") == some (.err .numberOverflow)       -- R5
#guard durationDoc (bs "0.999999999min") == dv 59 999999940
#guard durationObs (bs "0.99999999min") == dv 59 999999400
#guard durationObs (bs "0.0001h") == some (.err .numberOverflow)              -- R6
#guard durationDoc (bs "0.0001h") == dv 0 360000000
#guard durationObs (bs "1ns 18446744073709551615ns") == some (.err .numberOverflow)  -- R7
#guard durationDoc (bs "1ns 18446744073709551615ns") == dv 18446744073 709551616
#guard durationObs (bs "18446744073709551615s 1000ms") == none                -- R8 panic
#guard durationDoc (bs "18446744073709551615s 1000ms") == some (.err .numberOverflow)
#guard durationObs (bs "18446744073709551615s 500ms 500ms") == none
#guard durationObs (bs "18446744073709551615s 999999999ns") == dv U64MAX 999999999
#guard durationObs (bs "584542046090years 7months 15days 17h 5m 3s 999ms 999us 999ns") ==
  some (.ok DURMAX)
#guard durationObs (bs "1 .5s") == dv 1 500000000
#guard durationObs (bs "1. s") == some (.err (.invalidCharacter 3))
#guard durationObs (bs "1.~s") == some (.err (.invalidCharacter 1))
#guard durationObs (bs " 0") == some (.err (.unknownUnit 2 2 [] 0))
#guard durationObs (bs "99999999999999999999~") == some (.err .numberOverflow)
-- predicates
#guard wsInNumber (bs "1 2s") && wsInNumber (bs "1. 5s") && wsInNumber (bs "1 .5s") &&
  !wsInNumber (bs "20 min 17 nsec ") && !wsInNumber (bs "1s. 5")
#guard simpleSpans (bs "1.5h 3.25s") && !simpleSpans (bs "1.0ns") && !simpleSpans (bs "0.0001h")

/-! ### 4.3 `format_duration` (excluded from the profile: `fmt::Formatter`)

Its documentation guarantees that `parse_duration` reads the output back to
the same value. Model of the text (`release` composition, `doc` guarantee). -/

def decimal (n : Nat) : List Nat := bs (toString n)

def fmtItem (name : List Nat) (plural : Bool) (v : Nat) : List (List Nat) :=
  if v = 0 then [] else [decimal v ++ name ++ (if plural ∧ v > 1 then [115] else [])]

/-- `mu`: the crate feature that writes `µs` instead of `us`. -/
def formatDurationModel (mu : Bool) (v : Nat) : List Nat :=
  if v = 0 then bs "0s"
  else
    let secs := v / NS
    let nanos := v % NS
    let ydays := secs % 31557600
    let mdays := ydays % 2630016
    let daySecs := mdays % 86400
    let items :=
      fmtItem (bs "year") true (secs / 31557600) ++ fmtItem (bs "month") true (ydays / 2630016) ++
      fmtItem (bs "day") true (mdays / 86400) ++ fmtItem (bs "h") false (daySecs / 3600) ++
      fmtItem (bs "m") false (daySecs % 3600 / 60) ++ fmtItem (bs "s") false (daySecs % 60) ++
      fmtItem (bs "ms") false (nanos / 1000000) ++
      fmtItem (if mu then [0xC2, 0xB5, 115] else bs "us") false (nanos / 1000 % 1000) ++
      fmtItem (bs "ns") false (nanos % 1000)
    match items with
    | [] => []
    | i :: is => is.foldl (fun acc x => acc ++ [32] ++ x) i

theorem format_duration_roundtrip (mu : Bool) (v : Nat) (hv : v ≤ DURMAX) :
    durationDoc (formatDurationModel mu v) = some (.ok v) ∧
    durationObs (formatDurationModel mu v) = some (.ok v) := by sorry

#guard formatDurationModel false (9420 * NS) == bs "2h 37m"
#guard formatDurationModel false 32000000 == bs "32ms"
#guard formatDurationModel false 123000 == bs "123us"
#guard formatDurationModel true 123000 == [49, 50, 51, 0xC2, 0xB5, 115]
#guard formatDurationModel false DURMAX ==
  bs "584542046090years 7months 15days 17h 5m 3s 999ms 999us 999ns"
#guard durationObs (formatDurationModel false DURMAX) == some (.ok DURMAX)
#guard durationDoc (formatDurationModel true (31557600 * NS + 1001)) == some (.ok (31557600 * NS + 1001))

/-! ## 5. Default-profile helpers -/

/-- `date::Error` as a tag; `eq` is structural equality, `clone` the identity. -/
example : (TErr.outOfRange == TErr.outOfRange) = true ∧ (TErr.outOfRange == TErr.invalidDigit) = false := by
  decide

end HumantimeSpec
