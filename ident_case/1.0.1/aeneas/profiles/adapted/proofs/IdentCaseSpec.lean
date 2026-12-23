/-
  IdentCaseSpec — independent specification model for `ident_case` 1.0.1.

  Written by the specification designer from the release source, its documentation and
  the serde `rename_all` intent, without reference to the adapted Rust source, the
  generated Lean, or any proof. Imports Lean core only.

  Observation model: a Rust `&str` is observed as its UTF-8 byte list (`List Nat`, each
  entry a byte value), and a returned `String` likewise. `Option.none` in an expected
  output means "the release panics on this input". See `../specification.md`.
-/

namespace IdentCaseSpec

/-! ## Rules -/

/-- Mirror of `ident_case::RenameRule`, constructor for constructor. -/
inductive Rule where
  | None
  | LowerCase
  | PascalCase
  | CamelCase
  | SnakeCase
  | ScreamingSnakeCase
  | KebabCase
  deriving DecidableEq, Repr, Inhabited

/-- All seven rules, in declaration order. -/
def allRules : List Rule :=
  [.None, .LowerCase, .PascalCase, .CamelCase, .SnakeCase, .ScreamingSnakeCase, .KebabCase]

/-! ## Byte vocabulary -/

/-- ASCII `_` (0x5F). -/
def underscore : Nat := 95

/-- ASCII `-` (0x2D). -/
def hyphen : Nat := 45

/-- Closed-interval byte test `lo ≤ b ≤ hi`. -/
def inRange (lo hi b : Nat) : Bool := decide (lo ≤ b) && decide (b ≤ hi)

/-- ASCII uppercase letter `A`..`Z` (`u8::is_ascii_uppercase`). -/
def isAsciiUpper (b : Nat) : Bool := inRange 65 90 b

/-- ASCII lowercase letter `a`..`z` (`u8::is_ascii_lowercase`). -/
def isAsciiLower (b : Nat) : Bool := inRange 97 122 b

/-- ASCII digit `0`..`9`. -/
def isAsciiDigit (b : Nat) : Bool := inRange 48 57 b

/-- ASCII letter or digit. -/
def isAsciiAlnum (b : Nat) : Bool := isAsciiUpper b || isAsciiLower b || isAsciiDigit b

/-- `u8::to_ascii_lowercase`: maps `A`..`Z` to `a`..`z`, every other byte unchanged.
On a UTF-8 string this equals `str::to_ascii_lowercase` and, applied to every byte of a
character, `char::to_ascii_lowercase` (non-ASCII bytes are ≥ 0x80 and unchanged). -/
def asciiLower (b : Nat) : Nat := if isAsciiUpper b then b + 32 else b

/-- `u8::to_ascii_uppercase`: maps `a`..`z` to `A`..`Z`, every other byte unchanged. -/
def asciiUpper (b : Nat) : Nat := if isAsciiLower b then b - 32 else b

/-- UTF-8 continuation byte `0x80..=0xBF` (`(b as i8) < -0x40`). -/
def isCont (b : Nat) : Bool := inRange 0x80 0xBF b

/-- `str::is_char_boundary(i)` on the byte list `s`: offset 0 is a boundary; an offset
inside the list is a boundary iff its byte is not a continuation byte; offset `len` is a
boundary; offsets beyond `len` are not. -/
def isCharBoundary (s : List Nat) (i : Nat) : Bool :=
  if i = 0 then true
  else match s[i]? with
    | some b => !isCont b
    | none => i == s.length

/-- Byte offset 1 is a character boundary of `s`. This is exactly the condition under
which the Rust range `s[..1]` (and then `s[1..]`) does not panic: it fails on the empty
string (1 > len) and whenever the first character is longer than one byte. -/
def charBoundary1 (s : List Nat) : Bool := isCharBoundary s 1

/-- Well-formed UTF-8 per RFC 3629 / Unicode Table 3-7 (the `&str` invariant): shortest
form only, no surrogates (ED A0..BF), nothing above U+10FFFF. -/
def utf8Valid : List Nat → Bool
  | [] => true
  | b :: rest =>
    if b < 0x80 then utf8Valid rest
    else match rest with
      | [] => false
      | c1 :: rest1 =>
        if inRange 0xC2 0xDF b then isCont c1 && utf8Valid rest1
        else match rest1 with
          | [] => false
          | c2 :: rest2 =>
            if b == 0xE0 then inRange 0xA0 0xBF c1 && isCont c2 && utf8Valid rest2
            else if inRange 0xE1 0xEC b || b == 0xEE || b == 0xEF then
              isCont c1 && isCont c2 && utf8Valid rest2
            else if b == 0xED then inRange 0x80 0x9F c1 && isCont c2 && utf8Valid rest2
            else match rest2 with
              | [] => false
              | c3 :: rest3 =>
                if b == 0xF0 then
                  inRange 0x90 0xBF c1 && isCont c2 && isCont c3 && utf8Valid rest3
                else if inRange 0xF1 0xF3 b then
                  isCont c1 && isCont c2 && isCont c3 && utf8Valid rest3
                else if b == 0xF4 then
                  inRange 0x80 0x8F c1 && isCont c2 && isCont c3 && utf8Valid rest3
                else false

/-- Every byte is ASCII. -/
def allAscii (s : List Nat) : Bool := s.all (· < 128)

/-- The UTF-8 bytes of a Lean string literal (used only for examples and names). -/
def bytesOf (str : String) : List Nat := str.toUTF8.toList.map (·.toNat)

/-- Replace every byte equal to `a` by `c`. On UTF-8 with ASCII `a`, `c` this equals
`str::replace(a as char, c as str)` (an ASCII byte never occurs inside a multi-byte
character). -/
def replaceByte (a c : Nat) (s : List Nat) : List Nat :=
  s.map fun b => if b == a then c else b

/-- ASCII-lowercase the first byte, keep the rest. -/
def lowerHead : List Nat → List Nat
  | [] => []
  | b :: t => asciiLower b :: t

/-- ASCII-uppercase the first byte, keep the rest. -/
def upperHead : List Nat → List Nat
  | [] => []
  | b :: t => asciiUpper b :: t

/-! ## Uppercase classifier abstraction

`U s i` stands for "the character starting at byte offset `i` of `s` has the Unicode
`Uppercase` property" (`char::is_uppercase`). The Unicode table is not modelled; every
contract quantifies over an arbitrary `U`. -/

/-- The ASCII classifier: the byte at offset `i` is `A`..`Z`. Agrees with
`char::is_uppercase` on every ASCII character; used for examples. -/
def asciiUpperAt (s : List Nat) (i : Nat) : Bool :=
  match s[i]? with
  | some b => isAsciiUpper b
  | none => false

/-- `U` agrees with `char::is_uppercase` on ASCII characters: at an offset holding an
ASCII byte, `U` answers "is `A`..`Z`". Nothing is required at non-ASCII offsets. -/
def AgreesWithAsciiOnAscii (U : List Nat → Nat → Bool) : Prop :=
  ∀ (s : List Nat) (i b : Nat), s[i]? = some b → b < 128 → U s i = isAsciiUpper b

/-! ## `apply_to_variant` -/

/-- A separator `_` is emitted before the byte `b` at offset `i` iff `i > 0`, `b` starts a
character (is not a continuation byte), and the classifier reports that character
uppercase. -/
def snakeSep (U : List Nat → Nat → Bool) (s : List Nat) (i b : Nat) : Bool :=
  decide (0 < i) && !isCont b && U s i

/-- Snake-case of a variant: every byte is ASCII-lowercased, and an underscore is inserted
before each non-initial character that `U` classifies as uppercase. Non-ASCII uppercase
characters get the separator but keep their case (`to_ascii_lowercase`). -/
def snakeBytes (U : List Nat → Nat → Bool) (s : List Nat) : List Nat :=
  s.zipIdx.flatMap fun (b, i) =>
    (if snakeSep U s i b then [underscore] else []) ++ [asciiLower b]

/-- Expected release result of `rule.apply_to_variant(s)`; `none` means the release
panics. Only `CamelCase` can panic, exactly when byte offset 1 is not a char boundary. -/
def variantSpec (U : List Nat → Nat → Bool) (r : Rule) (s : List Nat) : Option (List Nat) :=
  match r with
  | .None | .PascalCase => some s
  | .LowerCase => some (s.map asciiLower)
  | .CamelCase => if charBoundary1 s then some (lowerHead s) else none
  | .SnakeCase => some (snakeBytes U s)
  | .ScreamingSnakeCase => some ((snakeBytes U s).map asciiUpper)
  | .KebabCase => some (replaceByte underscore hyphen (snakeBytes U s))

/-- Intended (documentation-derived) total result of `apply_to_variant`: as
`variantSpec`, but `CamelCase` lowercases the first byte if any (an ASCII-only lowercase
of the first character; identity on a non-ASCII first character and on `""`). -/
def variantIntended (U : List Nat → Nat → Bool) (r : Rule) (s : List Nat) : List Nat :=
  match r with
  | .CamelCase => lowerHead s
  | r => (variantSpec U r s).getD []

/-- Exact panic condition of `apply_to_variant` (independent of the classifier). -/
def variantFails (r : Rule) (s : List Nat) : Bool :=
  r == .CamelCase && !charBoundary1 s

/-! ## `apply_to_field` -/

/-- Pascal-case of a field: split at every underscore into the maximal underscore-free
pieces (`List.splitOn` yields `k + 1` pieces for `k` underscores, empty pieces included),
ASCII-uppercase the first byte of each piece, and concatenate. Empty pieces (leading,
trailing or doubled underscores) contribute nothing. -/
def pascalField (s : List Nat) : List Nat :=
  (s.splitOn underscore).flatMap upperHead

/-- Expected release result of `rule.apply_to_field(s)`; `none` means the release panics.
Only `CamelCase` can panic, exactly when offset 1 of the pascal-cased field is not a
char boundary (the pascal form is empty, or starts with a multi-byte character). -/
def fieldSpec (r : Rule) (s : List Nat) : Option (List Nat) :=
  match r with
  | .None | .LowerCase | .SnakeCase => some s
  | .PascalCase => some (pascalField s)
  | .CamelCase =>
    let p := pascalField s
    if charBoundary1 p then some (lowerHead p) else none
  | .ScreamingSnakeCase => some (s.map asciiUpper)
  | .KebabCase => some (replaceByte underscore hyphen s)

/-- Intended total result of `apply_to_field`: `CamelCase` lowercases the first byte of
the pascal form if any. -/
def fieldIntended (r : Rule) (s : List Nat) : List Nat :=
  match r with
  | .CamelCase => lowerHead (pascalField s)
  | r => (fieldSpec r s).getD []

/-- Exact panic condition of `apply_to_field`. -/
def fieldFails (r : Rule) (s : List Nat) : Bool :=
  r == .CamelCase && !charBoundary1 (pascalField s)

/-! ## `FromStr`, `Default`, `PartialEq`, `Clone` -/

/-- The single accepted spelling of each rule; `None` has no spelling. -/
def ruleName : Rule → Option (List Nat)
  | .None => none
  | .LowerCase => some (bytesOf "lowercase")
  | .PascalCase => some (bytesOf "PascalCase")
  | .CamelCase => some (bytesOf "camelCase")
  | .SnakeCase => some (bytesOf "snake_case")
  | .ScreamingSnakeCase => some (bytesOf "SCREAMING_SNAKE_CASE")
  | .KebabCase => some (bytesOf "kebab-case")

/-- Expected result of `RenameRule::from_str(s)`: `some r` (`Ok(r)`) iff `s` is exactly
the spelling of `r` (byte equality, case-sensitive), otherwise `none` (`Err(())`). -/
def fromStrSpec (s : List Nat) : Option Rule :=
  allRules.find? fun r => ruleName r == some s

/-- Expected `RenameRule::default()`. -/
def defaultSpec : Rule := .None

/-- Expected derived `PartialEq::eq`: structural (constructor) equality. -/
def eqSpec (a b : Rule) : Bool := decide (a = b)

/-- Expected derived `Clone::clone`: the same value. -/
def cloneSpec (a : Rule) : Rule := a

/-! ## Secondary (optional) properties, stated over the model only -/

/-- Well-formed ASCII snake_case field: nonempty underscore-separated pieces (no leading,
trailing or doubled `_`), each starting with `a`..`z`, continuing with `a`..`z`/`0`..`9`. -/
def isSnakeIdent (s : List Nat) : Bool :=
  (s.splitOn underscore).all fun seg =>
    match seg with
    | [] => false
    | b :: t => isAsciiLower b && t.all fun c => isAsciiLower c || isAsciiDigit c

/-- Well-formed ASCII PascalCase variant: starts with `A`..`Z`, then ASCII letters/digits. -/
def isPascalIdent : List Nat → Bool
  | [] => false
  | b :: t => isAsciiUpper b && t.all isAsciiAlnum

/-- S1: `from_str` accepts exactly the six spellings. -/
def FromStrExact : Prop := ∀ s r, fromStrSpec s = some r ↔ ruleName r = some s

/-- S2: no string parses to `None` (so `from_str` never yields `default()`). -/
def FromStrNeverNone : Prop := ∀ s, fromStrSpec s ≠ some .None

/-- S3: snake insertion at most doubles the length (justifies the allocation premise). -/
def SnakeLengthBound : Prop := ∀ U s, (snakeBytes U s).length ≤ 2 * s.length

/-- S4: field pascal output contains no underscore, and kebab variant output none either. -/
def NoUnderscoreOutputs : Prop :=
  (∀ s, underscore ∉ pascalField s) ∧
  (∀ U s, underscore ∉ replaceByte underscore hyphen (snakeBytes U s))

/-- S5: round trip field → PascalCase → variant snake, for well-formed snake identifiers. -/
def SnakePascalRoundTrip : Prop :=
  ∀ U, AgreesWithAsciiOnAscii U → ∀ s, isSnakeIdent s = true →
    variantSpec U .SnakeCase (pascalField s) = some s

/-- S6: round trip variant → snake → field PascalCase, for well-formed Pascal identifiers. -/
def PascalSnakeRoundTrip : Prop :=
  ∀ U, AgreesWithAsciiOnAscii U → ∀ s, isPascalIdent s = true →
    pascalField (snakeBytes U s) = s

/-- S7: idempotence of the non-growing byte maps and of field pascal-casing (all inputs),
and of variant snake-casing on ASCII input with an ASCII-agreeing classifier. -/
def Idempotence : Prop :=
  (∀ s : List Nat, (s.map asciiLower).map asciiLower = s.map asciiLower) ∧
  (∀ s : List Nat, (s.map asciiUpper).map asciiUpper = s.map asciiUpper) ∧
  (∀ s, pascalField (pascalField s) = pascalField s) ∧
  (∀ U, AgreesWithAsciiOnAscii U → ∀ s, allAscii s = true →
    snakeBytes U (snakeBytes U s) = snakeBytes U s)

/-- S8: for all-ASCII input the variant result is classifier-independent among
ASCII-agreeing classifiers. -/
def AsciiClassifierIndependence : Prop :=
  ∀ U, AgreesWithAsciiOnAscii U → ∀ r s, allAscii s = true →
    variantSpec U r s = variantSpec asciiUpperAt r s

/-- S9: UTF-8 preservation of every non-panicking output (relevant to the `String`
boundary; the release builds `String`s, which must be valid UTF-8). -/
def Utf8Preserved : Prop :=
  (∀ U r s out, utf8Valid s = true → variantSpec U r s = some out → utf8Valid out = true) ∧
  (∀ r s out, utf8Valid s = true → fieldSpec r s = some out → utf8Valid out = true)

/-! ## Sanity checks (release unit tests, ASCII classifier) -/

/-- `rename_variants` rows: (original, lower, camel, snake, screaming, kebab). -/
def variantRows : List (String × String × String × String × String × String) :=
  [ ("Outcome", "outcome", "outcome", "outcome", "OUTCOME", "outcome"),
    ("VeryTasty", "verytasty", "veryTasty", "very_tasty", "VERY_TASTY", "very-tasty"),
    ("A", "a", "a", "a", "A", "a"),
    ("Z42", "z42", "z42", "z42", "Z42", "z42") ]

#guard variantRows.all fun (o, lo, ca, sn, sc, ke) =>
  let v := fun r => variantSpec asciiUpperAt r (bytesOf o)
  v .None == some (bytesOf o) && v .LowerCase == some (bytesOf lo) &&
  v .PascalCase == some (bytesOf o) && v .CamelCase == some (bytesOf ca) &&
  v .SnakeCase == some (bytesOf sn) && v .ScreamingSnakeCase == some (bytesOf sc) &&
  v .KebabCase == some (bytesOf ke)

/-- `rename_fields` rows: (original, pascal, camel, screaming, kebab). -/
def fieldRows : List (String × String × String × String × String) :=
  [ ("outcome", "Outcome", "outcome", "OUTCOME", "outcome"),
    ("very_tasty", "VeryTasty", "veryTasty", "VERY_TASTY", "very-tasty"),
    ("_leading_under", "LeadingUnder", "leadingUnder", "_LEADING_UNDER", "-leading-under"),
    ("double__under", "DoubleUnder", "doubleUnder", "DOUBLE__UNDER", "double--under"),
    ("a", "A", "a", "A", "a"),
    ("z42", "Z42", "z42", "Z42", "z42") ]

#guard fieldRows.all fun (o, pa, ca, sc, ke) =>
  let f := fun r => fieldSpec r (bytesOf o)
  f .None == some (bytesOf o) && f .PascalCase == some (bytesOf pa) &&
  f .CamelCase == some (bytesOf ca) && f .SnakeCase == some (bytesOf o) &&
  f .ScreamingSnakeCase == some (bytesOf sc) && f .KebabCase == some (bytesOf ke)

-- Crate-level doc examples.
#guard fieldSpec .CamelCase (bytesOf "hello_world") == some (bytesOf "helloWorld")
#guard variantSpec asciiUpperAt .SnakeCase (bytesOf "ILoveSerde") == some (bytesOf "i_love_serde")

-- Further behaviour worth pinning.
#guard variantSpec asciiUpperAt .SnakeCase (bytesOf "HTTPServer") ==
  some (bytesOf "h_t_t_p_server")
#guard variantSpec asciiUpperAt .KebabCase (bytesOf "Foo_Bar") == some (bytesOf "foo--bar")
#guard fieldSpec .LowerCase (bytesOf "Foo") == some (bytesOf "Foo")
#guard (bytesOf "_a__b_").splitOn underscore == [[], [97], [], [98], []]
-- A classifier that calls the character at offset 3 of "FooÉclair" uppercase:
-- the separator is inserted, the non-ASCII capital keeps its case.
#guard variantSpec (fun s i => asciiUpperAt s i || (i == 3 && s[i]? == some 0xC3))
  .SnakeCase (bytesOf "FooÉclair") == some (bytesOf "foo_Éclair")
-- The classifier is never consulted at offset 0 or at continuation bytes.
#guard variantSpec (fun _ _ => true) .SnakeCase (bytesOf "Aé") == some (bytesOf "a_é")

/-! ## Sanity checks: panic cases (`none`) and their exact conditions -/

-- apply_to_variant(CamelCase): empty string, and a multi-byte first character.
#guard variantSpec asciiUpperAt .CamelCase [] == none
#guard variantSpec asciiUpperAt .CamelCase (bytesOf "É") == none
#guard variantSpec asciiUpperAt .CamelCase (bytesOf "Éclair") == none
#guard variantSpec asciiUpperAt .CamelCase (bytesOf "aÉ") == some (bytesOf "aÉ")
#guard variantFails .CamelCase [] && variantFails .CamelCase (bytesOf "Éclair")
#guard allRules.all fun r => r == .CamelCase || !variantFails r []
-- apply_to_field(CamelCase): pascal form empty, or starting with a multi-byte character.
#guard fieldSpec .CamelCase [] == none
#guard fieldSpec .CamelCase (bytesOf "_") == none
#guard fieldSpec .CamelCase (bytesOf "__") == none
#guard fieldSpec .CamelCase (bytesOf "é") == none
#guard fieldSpec .CamelCase (bytesOf "_é") == none
#guard fieldSpec .CamelCase (bytesOf "a_é") == some (bytesOf "aé")
#guard fieldFails .CamelCase (bytesOf "__") && !fieldFails .PascalCase (bytesOf "__")
-- Intended totals agree with the release wherever the release succeeds.
#guard (variantRows.map (·.1)).all fun o =>
  allRules.all fun r => variantSpec asciiUpperAt r (bytesOf o) ==
    some (variantIntended asciiUpperAt r (bytesOf o))
#guard variantIntended asciiUpperAt .CamelCase [] == []
#guard fieldIntended .CamelCase (bytesOf "__") == []

/-! ## Sanity checks: `from_str`, UTF-8, secondary properties on samples -/

#guard allRules.all fun r =>
  match ruleName r with
  | some n => fromStrSpec n == some r
  | none => r == .None
#guard fromStrSpec (bytesOf "none") == none
#guard fromStrSpec (bytesOf "None") == none
#guard fromStrSpec (bytesOf "") == none
#guard fromStrSpec (bytesOf "UPPERCASE") == none
#guard fromStrSpec (bytesOf "SCREAMING-KEBAB-CASE") == none
#guard fromStrSpec (bytesOf "Lowercase") == none
#guard fromStrSpec (bytesOf "lowercase ") == none
#guard defaultSpec == .None && eqSpec .SnakeCase .SnakeCase && !eqSpec .None .LowerCase

#guard utf8Valid (bytesOf "FooÉclair😀") && utf8Valid []
#guard !utf8Valid [0x80] && !utf8Valid [0xC0, 0x80] && !utf8Valid [0xED, 0xA0, 0x80]
#guard !utf8Valid [0xF4, 0x90, 0x80, 0x80] && !utf8Valid [0xE2, 0x82]
-- Cross-check against Lean core's validator on samples.
#guard ([[0x41], [0xC3, 0xA9], [0xE0, 0x80, 0x80], [0xED, 0x9F, 0xBF], [0xF0, 0x9F, 0x98, 0x80],
    [0xF8], [0xC3], [0x61, 0xBF]] : List (List Nat)).all fun s =>
  utf8Valid s == ByteArray.validateUTF8 ⟨(s.map UInt8.ofNat).toArray⟩

#guard isSnakeIdent (bytesOf "very_tasty") && !isSnakeIdent (bytesOf "a_1") &&
  !isSnakeIdent (bytesOf "_a") && !isSnakeIdent (bytesOf "a__b")
#guard ["outcome", "very_tasty", "z42", "a_b_c"].all fun o =>
  variantSpec asciiUpperAt .SnakeCase (pascalField (bytesOf o)) == some (bytesOf o)
#guard ["Outcome", "VeryTasty", "A", "Z42", "ABC", "A1B"].all fun o =>
  pascalField (snakeBytes asciiUpperAt (bytesOf o)) == bytesOf o

end IdentCaseSpec
