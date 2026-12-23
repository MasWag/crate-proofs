/-!
# mime 0.3.18 — independent specification model (draft)

Written by the specification agent before any adapted source or proof existed.
It imports nothing. Bytes are natural numbers (intended range 0–255, no
definition relies on that bound) and strings are their UTF-8 byte lists.

Two parsers are defined:

* `specParse` — the **intended** contract: RFC 7231 §3.1.1.1 media-type syntax
  (with RFC 7230 §3.2.3 OWS and §3.2.6 token / quoted-string), plus one crate
  extension pinned by the release's own unit test
  (`test_mime_from_str_empty_parameter_list`): a trailing `OWS ";" OWS`.
  Errors use the release's `ParseError` variants; `SpecErr.unnamed` marks the
  end-of-input cases for which no release variant exists (any error admitted).
* `relParse` — the **behavioural** record: the release algorithm of
  `parse::parse`/`params_from_str` (`src/parse.rs:104–313`), transcribed from the source.
  It is what a positive proof of the unchanged algorithm establishes.

`relIterNext` transcribes `MimeIter::next`; `listItems` is the intended
RFC 7230 §7 list semantics. Observables (`MimeObs`, `NameObs`) only describe
what the public API returns.

Every `sorry` below is a **specification sanity obligation** (a property of the
model, stated so that a wrong model is detected). There are five:
`specParse_ok_iff`, `specParse_invalidToken`, `spec_rel_agree_on_common`,
`mimeCmp_trans_lt`, `relIterLoop_fuel`. None may be used, imported or left open
in the maintained proof tree. `mimeEq_*`, `mimeCmp_eq_iff` and `mimeCmp_swap`
are proved. All `example`s are closed test vectors, checked by `decide`.

Out-of-file evidence (spec agent, 2026-12-14, not a proof): `relParse` and
`iterAll relIterNext` agreed with the native release on every input of an
exhaustive enumeration (111,111 parse inputs over `a A / ; = " SP + \ HTAB` up to
5 symbols; 66,430 iterator inputs over `a / ; = " SP , é @` up to 5 symbols),
comparing type, subtype, suffix, essence, `as_ref`, parameter names/values and
the exact error. The same run found no counterexample to
`spec_rel_agree_on_common`, the parse round trip of both parsers, the fuel
bound, or `MimeIterSafetyContract` for `relIterNext`. See NOTES.md.
-/

set_option maxRecDepth 100000

namespace MimeSpecModel

/-- Outcome of a Rust operation returning `Result<α, ε>` (decidable equality,
unlike core `Except`). -/
inductive Res (ε α : Type) where
  | ok (value : α)
  | error (err : ε)
  deriving DecidableEq, Repr

/-! ## Bytes and strings -/

/-- UTF-8 encoding of one scalar value (used only to write test vectors). -/
def utf8 (c : Nat) : List Nat :=
  if c < 0x80 then [c]
  else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + (c / 64) % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + (c / 4096) % 64, 0x80 + (c / 64) % 64, 0x80 + c % 64]

def concatMapN (f : Nat → List Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x ++ concatMapN f xs

/-- The UTF-8 bytes of a Lean string literal. -/
def bs (s : String) : List Nat := concatMapN utf8 (s.toList.map Char.toNat)

def memN (b : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => decide (b = x) || memN b xs

/-- RFC 7230 §3.2.6 `tchar`. -/
def isTchar (b : Nat) : Bool :=
  decide (65 ≤ b ∧ b ≤ 90) || decide (97 ≤ b ∧ b ≤ 122) || decide (48 ≤ b ∧ b ≤ 57) ||
  memN b [33, 35, 36, 37, 38, 39, 42, 43, 45, 46, 94, 95, 96, 124, 126]

/-- Release `is_restricted_quoted_char` (source: `parse.rs:390`). -/
def isRestrictedQuoted (b : Nat) : Bool := decide (31 < b ∧ b ≠ 127)

/-- RFC 7230 §3.2.3 OWS byte: SP or HTAB. -/
def isOWS (b : Nat) : Bool := decide (b = 32 ∨ b = 9)

/-- RFC 7230 §3.2.6 `qdtext` (obs-text = %x80-FF). -/
def isQdtext (b : Nat) : Bool :=
  decide (b = 9 ∨ b = 32 ∨ b = 33 ∨ (35 ≤ b ∧ b ≤ 91) ∨ (93 ≤ b ∧ b ≤ 126) ∨ (128 ≤ b ∧ b ≤ 255))

/-- RFC 7230 §3.2.6: the byte after `\` in a `quoted-pair`. -/
def isQuotedPairChar (b : Nat) : Bool :=
  decide (b = 9 ∨ b = 32 ∨ (33 ≤ b ∧ b ≤ 126) ∨ (128 ≤ b ∧ b ≤ 255))

/-- ASCII lowercase of one byte (`u8::to_ascii_lowercase`); other bytes unchanged. -/
def lowerByte (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

def lower (l : List Nat) : List Nat := l.map lowerByte

/-- `str::eq_ignore_ascii_case`: equal length and bytewise equal after ASCII lowercase. -/
def eqIgnoreAsciiCase (a b : List Nat) : Bool := decide (lower a = lower b)

def CHARSET : List Nat := bs "charset"
def UTF8NAME : List Nat := bs "utf-8"

/-! ## Observables -/

/-- One parameter as `Params::next` yields it: the name (always an
insensitive `Name`), the value, and the value's `insensitive` flag. The flag is
private but observable through `Name == &str` and derived `Name` equality. -/
structure Param where
  name : List Nat
  value : List Nat
  valueInsensitive : Bool
  deriving DecidableEq, Repr

/-- Everything the public API can observe about a `Mime`. `type_`, `subtype`
and `suffix` are the sources of the returned `Name`s (all with
`insensitive = true`); `essence` is `essence_str()`; `source` is `as_ref()`
(and the `Display` text); `params` is the full `params()` sequence. -/
structure MimeObs where
  type_ : List Nat
  subtype : List Nat
  suffix : Option (List Nat)
  essence : List Nat
  source : List Nat
  params : List Param
  deriving DecidableEq, Repr

/-- Observable content of a `Name`: `as_str()` and the `insensitive` flag. -/
structure NameObs where
  source : List Nat
  insensitive : Bool
  deriving DecidableEq, Repr

/-- Release `parse::ParseError` (private, reachable only inside `FromStrError`). -/
inductive ParseErr where
  | missingSlash
  | missingEqual
  | missingQuote
  | invalidToken (pos : Nat) (byte : Nat)
  deriving DecidableEq, Repr

/-- Intended error: an exact release variant, or `unnamed` = rejected at end of
input where no release variant names the missing item; any `Err` is admitted. -/
inductive SpecErr where
  | exact (e : ParseErr)
  | unnamed
  deriving DecidableEq, Repr

def SpecErr.admits : SpecErr → ParseErr → Bool
  | .exact e, e' => decide (e = e')
  | .unnamed, _ => true

/-! ## Shared parse accumulator -/

/-- Scanner accumulator. `typ`, `sub`, `name` are stored lowercased; `out` is
the normalized copy of the consumed input (the future `as_ref`). -/
structure Acc where
  typ : List Nat := []
  sub : List Nat := []
  out : List Nat := []
  params : List Param := []
  name : List Nat := []
  value : List Nat := []
  deriving DecidableEq, Repr

def isCharset (n : List Nat) : Bool := decide (n = CHARSET)

def Acc.emit (a : Acc) (b : Nat) : Acc := { a with out := a.out ++ [b] }
def Acc.addTyp (a : Acc) (b : Nat) : Acc :=
  { a with typ := a.typ ++ [lowerByte b], out := a.out ++ [lowerByte b] }
def Acc.addSub (a : Acc) (b : Nat) : Acc :=
  { a with sub := a.sub ++ [lowerByte b], out := a.out ++ [lowerByte b] }
def Acc.addName (a : Acc) (b : Nat) : Acc :=
  { a with name := a.name ++ [lowerByte b], out := a.out ++ [lowerByte b] }
/-- A value byte: lowercased exactly when the (lowercased) name is `charset`
(RFC 2046 §4.1.2 / RFC 7231 §3.1.1.2: charset names are case-insensitive). -/
def Acc.addVal (a : Acc) (b : Nat) : Acc :=
  let c := if isCharset a.name then lowerByte b else b
  { a with value := a.value ++ [c], out := a.out ++ [c] }
def Acc.finish (a : Acc) : Acc :=
  { a with params := a.params ++ [⟨a.name, a.value, isCharset a.name⟩], name := [], value := [] }

/-- Index of the last `+` at index ≥ 1 of the subtype token. -/
def lastPlus : Nat → Option Nat → List Nat → Option Nat
  | _, acc, [] => acc
  | i, acc, b :: bs => lastPlus (i + 1) (if b = 43 ∧ 1 ≤ i then some i else acc) bs

/-- Subtype and suffix: the suffix follows the last `+` that is not the first
byte of the subtype (RFC 6838 §4.2.8, quoted in `parse.rs`). -/
def splitSuffix (sub : List Nat) : List Nat × Option (List Nat) :=
  match lastPlus 0 none sub with
  | none => (sub, none)
  | some k => (sub.take k, some (sub.drop (k + 1)))

/-- Observables of an accepted input. With no parameters, `as_ref` is the
essence (the release chops `"a/b; "` to `"a/b"`); otherwise it is the
normalized input including any trailing `;`/OWS. -/
def mkObs (typ sub out : List Nat) (ps : List Param) : MimeObs :=
  let ess := typ ++ [47] ++ sub
  { type_ := typ
    subtype := (splitSuffix sub).1
    suffix := (splitSuffix sub).2
    essence := ess
    source := match ps with | [] => ess | _ :: _ => out
    params := ps }

/-! ## Intended parser (RFC 7231 media-type + crate trailing-`;` extension) -/

/-- DFA states. `t0/t1` type, `s0/s1` subtype, `sw` OWS after subtype,
`p0` after `;` (OWS allowed), `n1` parameter name, `v0` after `=`,
`vt` token value, `vq` inside quotes, `vqe` after a backslash in quotes,
`vc` just after the closing quote, `vw` OWS after a value. -/
inductive St where
  | t0 | t1 | s0 | s1 | sw | p0 | n1 | v0 | vt | vq | vqe | vc | vw
  deriving DecidableEq, Repr

/-- One byte; `none` = the byte cannot extend a viable prefix. -/
def specStep : St → Acc → Nat → Option (St × Acc)
  | .t0, a, b => if isTchar b then some (.t1, a.addTyp b) else none
  | .t1, a, b =>
    if isTchar b then some (.t1, a.addTyp b) else if b = 47 then some (.s0, a.emit 47) else none
  | .s0, a, b => if isTchar b then some (.s1, a.addSub b) else none
  | .s1, a, b =>
    if isTchar b then some (.s1, a.addSub b)
    else if b = 59 then some (.p0, a.emit 59)
    else if isOWS b then some (.sw, a.emit b) else none
  | .sw, a, b =>
    if isOWS b then some (.sw, a.emit b) else if b = 59 then some (.p0, a.emit 59) else none
  | .p0, a, b =>
    if isOWS b then some (.p0, a.emit b) else if isTchar b then some (.n1, a.addName b) else none
  | .n1, a, b =>
    if isTchar b then some (.n1, a.addName b) else if b = 61 then some (.v0, a.emit 61) else none
  | .v0, a, b =>
    if isTchar b then some (.vt, a.addVal b) else if b = 34 then some (.vq, a.emit 34) else none
  | .vt, a, b =>
    if isTchar b then some (.vt, a.addVal b)
    else if b = 59 then some (.p0, a.finish.emit 59)
    else if isOWS b then some (.vw, a.finish.emit b) else none
  | .vq, a, b =>
    if b = 34 then some (.vc, a.finish.emit 34)
    else if b = 92 then some (.vqe, a.addVal 92)
    else if isQdtext b then some (.vq, a.addVal b) else none
  | .vqe, a, b => if isQuotedPairChar b then some (.vq, a.addVal b) else none
  | .vc, a, b =>
    if isOWS b then some (.vw, a.emit b) else if b = 59 then some (.p0, a.emit 59) else none
  | .vw, a, b =>
    if isOWS b then some (.vw, a.emit b) else if b = 59 then some (.p0, a.emit 59) else none

/-- End of input in each state. -/
def specEof : St → Acc → Res SpecErr MimeObs
  | .t0, _ => .error (.exact .missingSlash)
  | .t1, _ => .error (.exact .missingSlash)
  | .s0, _ => .error .unnamed            -- empty subtype
  | .s1, a => .ok (mkObs a.typ a.sub a.out a.params)
  | .sw, _ => .error .unnamed            -- trailing OWS without `;`
  | .p0, a => .ok (mkObs a.typ a.sub a.out a.params)   -- crate extension
  | .n1, _ => .error (.exact .missingEqual)
  | .v0, _ => .error .unnamed            -- empty value
  | .vt, a => let a := a.finish; .ok (mkObs a.typ a.sub a.out a.params)
  | .vq, _ => .error (.exact .missingQuote)
  | .vqe, _ => .error (.exact .missingQuote)
  | .vc, a => .ok (mkObs a.typ a.sub a.out a.params)
  | .vw, _ => .error .unnamed            -- trailing OWS without `;`

def specRun : St → Acc → Nat → List Nat → Res SpecErr MimeObs
  | st, a, _, [] => specEof st a
  | st, a, pos, b :: bs =>
    match specStep st a b with
    | none => .error (.exact (.invalidToken pos b))
    | some (st', a') => specRun st' a' (pos + 1) bs

/-- Intended outcome of `Mime::from_str` / `parse::parse` on every byte list.
`InvalidToken` is the first byte at which the consumed prefix stops being a
prefix of an accepted input; otherwise the end-of-input state decides. -/
def specParse (s : List Nat) : Res SpecErr MimeObs := specRun .t0 {} 0 s

def specParseOpt (s : List Nat) : Option MimeObs :=
  match specParse s with | .ok m => some m | .error _ => none

/-! ### Declarative grammar (for the acceptance sanity obligation) -/

def IsToken (l : List Nat) : Prop := l ≠ [] ∧ ∀ b ∈ l, isTchar b = true
def IsOWSs (l : List Nat) : Prop := ∀ b ∈ l, isOWS b = true

/-- `*( qdtext / quoted-pair )`. -/
inductive QContent : List Nat → Prop
  | nil : QContent []
  | qd (b : Nat) (rest : List Nat) : isQdtext b = true → QContent rest → QContent (b :: rest)
  | pair (b : Nat) (rest : List Nat) : isQuotedPairChar b = true → QContent rest →
      QContent (92 :: b :: rest)

def IsQuotedString (l : List Nat) : Prop := ∃ c, QContent c ∧ l = [34] ++ c ++ [34]

def IsParameter (l : List Nat) : Prop :=
  ∃ n v, IsToken n ∧ (IsToken v ∨ IsQuotedString v) ∧ l = n ++ [61] ++ v

/-- `*( OWS ";" OWS parameter ) [ OWS ";" OWS ]`. -/
inductive ParamTail : List Nat → Prop
  | nil : ParamTail []
  | trailing (w1 w2 : List Nat) : IsOWSs w1 → IsOWSs w2 → ParamTail (w1 ++ [59] ++ w2)
  | cons (w1 w2 p rest : List Nat) : IsOWSs w1 → IsOWSs w2 → IsParameter p → ParamTail rest →
      ParamTail (w1 ++ [59] ++ w2 ++ p ++ rest)

/-- The intended accepted language. -/
def InMediaType (s : List Nat) : Prop :=
  ∃ t st tail, IsToken t ∧ IsToken st ∧ ParamTail tail ∧ s = t ++ [47] ++ st ++ tail

/-- Sanity obligation: `specParse` accepts exactly the grammar. -/
theorem specParse_ok_iff (s : List Nat) :
    (∃ m, specParse s = .ok m) ↔ InMediaType s := by sorry

/-- Sanity obligation: an `InvalidToken` names the first non-viable byte. -/
theorem specParse_invalidToken (s : List Nat) (p b : Nat) :
    specParse s = .error (.exact (.invalidToken p b)) ↔
      (s.drop p).head? = some b ∧ (∃ t, InMediaType (s.take p ++ t)) ∧
      ¬ (∃ t, InMediaType (s.take (p + 1) ++ t)) := by sorry

/-! ## Behavioural record of the release parser (`parse.rs:104–313`) -/

/-- `ty` type loop, `sub` subtype loop, `pname` name loop (name empty ⇔
`i == start`), `val` unquoted value loop, `quo` quoted loop, `ws` the loop
after a closing quote. -/
inductive RSt where
  | ty | sub | pname | val | quo | ws
  deriving DecidableEq, Repr

def relStep : RSt → Acc → Nat → Option (RSt × Acc)
  | .ty, a, b =>
    if isTchar b then some (.ty, a.addTyp b)
    else if b = 47 ∧ a.typ ≠ [] then some (.sub, a.emit 47) else none
  | .sub, a, b =>
    -- `'+' if i > start` only records the plus; `+` is a tchar either way.
    if b = 59 ∧ a.sub ≠ [] then some (.pname, a.emit 59)
    else if isTchar b then some (.sub, a.addSub b) else none
  | .pname, a, b =>
    if b = 32 ∧ a.name = [] then some (.pname, a.emit 32)
    else if isTchar b then some (.pname, a.addName b)
    else if b = 61 ∧ a.name ≠ [] then some (.val, a.emit 61) else none
  | .val, a, b =>
    if b = 34 ∧ a.value = [] then some (.quo, a.emit 34)
    else if isTchar b then some (.val, a.addVal b)
    else if b = 59 ∧ a.value ≠ [] then some (.pname, a.finish.emit 59) else none
  | .quo, a, b =>
    if b = 34 ∧ a.value ≠ [] then some (.ws, a.finish.emit 34)
    else if isRestrictedQuoted b then some (.quo, a.addVal b) else none
  | .ws, a, b =>
    if b = 59 then some (.pname, a.emit 59) else if b = 32 then some (.ws, a.emit 32) else none

def relEof : RSt → Acc → Res ParseErr MimeObs
  | .ty, _ => .error .missingSlash
  | .sub, a => .ok (mkObs a.typ a.sub a.out [])
  | .pname, a => if a.name = [] then .ok (mkObs a.typ a.sub a.out a.params) else .error .missingEqual
  | .val, a => let a := a.finish; .ok (mkObs a.typ a.sub a.out a.params)
  | .quo, _ => .error .missingQuote
  | .ws, a => .ok (mkObs a.typ a.sub a.out a.params)

def relRun : RSt → Acc → Nat → List Nat → Res ParseErr MimeObs
  | st, a, _, [] => relEof st a
  | st, a, pos, b :: bs =>
    match relStep st a b with
    | none => .error (.invalidToken pos b)
    | some (st', a') => relRun st' a' (pos + 1) bs

/-- Release outcome. The `"*/*"` fast path returns the `STAR_STAR` constant,
whose observables equal this general path (checked below). -/
def relParse (s : List Nat) : Res ParseErr MimeObs := relRun .ty {} 0 s

def relParseOpt (s : List Nat) : Option MimeObs :=
  match relParse s with | .ok m => some m | .error _ => none

/-- Sanity conjecture: whenever both parsers accept, the observables agree, so
every intended/behavioural difference is an acceptance or error difference. -/
theorem spec_rel_agree_on_common (s : List Nat) (m m' : MimeObs) :
    specParse s = .ok m → relParse s = .ok m' → m = m' := by sorry

/-! ## Contracts for parsing (stated on the post-`Result.ok` projection) -/

/-- Intended contract for an implementation `parse` (projected to observables). -/
def ParseIntendedContract (parse : List Nat → Res ParseErr MimeObs) : Prop :=
  ∀ s, match specParse s, parse s with
    | .ok m, .ok m' => m' = m
    | .error e, .error e' => e.admits e' = true
    | _, _ => False

/-- Behavioural contract (release algorithm). -/
def ParseBehaviouralContract (parse : List Nat → Res ParseErr MimeObs) : Prop :=
  ∀ s, parse s = relParse s

/-- Round trip: `as_ref` of an accepted value parses back to the same observables. -/
def ParseRoundTripContract (parse : List Nat → Res ParseErr MimeObs) : Prop :=
  ∀ s m, parse s = .ok m → parse m.source = .ok m

/-! ## Accessors -/

def typeName (m : MimeObs) : NameObs := ⟨m.type_, true⟩
def subtypeName (m : MimeObs) : NameObs := ⟨m.subtype, true⟩
def suffixName (m : MimeObs) : Option NameObs := m.suffix.map (fun s => ⟨s, true⟩)
def paramNames (p : Param) : NameObs × NameObs := (⟨p.name, true⟩, ⟨p.value, p.valueInsensitive⟩)

/-- Representation-to-observable map used by the release accessors
(`type_`, `subtype`, `suffix`, `essence_str` at `lib.rs:138–228`, `as_ref` at `lib.rs:344`) for
a value whose parameter source is `None` or the compact `Utf8` form. Used only
for constants; not a public contract. -/
def fieldObs (s : List Nat) (slash : Nat) (plus semi : Option Nat) : MimeObs :=
  let endE := semi.getD s.length
  let endS := plus.getD endE
  { type_ := s.take slash
    subtype := (s.take endS).drop (slash + 1)
    suffix := plus.map (fun i => (s.take endE).drop (i + 1))
    essence := s.take endE
    source := s
    params := match semi with
      | none => []
      | some _ => [⟨CHARSET, UTF8NAME, true⟩] }

/-! ## Equality and order -/

/-- `Mime == Mime` (crate behaviour, pinned by `tests/regressions.rs`): equal
essence and equal ordered parameter sequences. Quoting is invisible; order and
duplicates matter. -/
def mimeEq (a b : MimeObs) : Bool := decide (a.essence = b.essence ∧ a.params = b.params)

def cmpNat (a b : Nat) : Ordering := if a < b then .lt else if a = b then .eq else .gt

/-- Rust `str`/`[u8]` order: lexicographic on bytes. -/
def lexCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => match cmpNat a b with
    | .eq => lexCmp as bs
    | o => o

def cmpBool (a b : Bool) : Ordering :=
  match a, b with
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq

def thenCmp (o k : Ordering) : Ordering := match o with | .eq => k | o => o

/-- Derived `Ord for Name`: `source`, then `insensitive`. -/
def nameCmp (a b : NameObs) : Ordering :=
  thenCmp (lexCmp a.source b.source) (cmpBool a.insensitive b.insensitive)

def paramCmp (p q : Param) : Ordering :=
  thenCmp (nameCmp (paramNames p).1 (paramNames q).1) (nameCmp (paramNames p).2 (paramNames q).2)

def listCmp {α : Type} (c : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => thenCmp (c a b) (listCmp c as bs)

/-- `Ord for Mime`: essence bytes, then the parameter sequence. -/
def mimeCmp (a b : MimeObs) : Ordering :=
  thenCmp (lexCmp a.essence b.essence) (listCmp paramCmp a.params b.params)

/-- Intended `Mime == &str` / `&str == Mime`: parse, then compare. -/
def mimeEqStrIntended (parse : List Nat → Option MimeObs) (m : MimeObs) (s : List Nat) : Bool :=
  match parse s with
  | some m' => mimeEq m m'
  | none => false

/-- Release `mime_eq_str` (`lib.rs:265`): byte-equal source; else, without
parameters, ASCII-case-insensitive equality of the source; else parse. -/
def relMimeEqStr (m : MimeObs) (s : List Nat) : Bool :=
  if m.source = s then true
  else match m.params with
    | [] => eqIgnoreAsciiCase m.source s
    | _ :: _ => mimeEqStrIntended relParseOpt m s

/-- `Name == &str` and `&str == Name` (`lib.rs:367`). -/
def nameEqStr (n : NameObs) (s : List Nat) : Bool :=
  if n.insensitive then eqIgnoreAsciiCase n.source s else decide (n.source = s)

/-- Derived `Name == Name`: structural. -/
def nameEq (a b : NameObs) : Bool := decide (a = b)

/-- Contracts over abstract implementations, on reachable values (results of a
successful parse, constants, and their clones), projected to observables. -/
def MimeEqContract (eq : MimeObs → MimeObs → Bool) : Prop := ∀ a b, eq a b = mimeEq a b
def MimeCmpContract (cmp : MimeObs → MimeObs → Ordering) : Prop := ∀ a b, cmp a b = mimeCmp a b
def MimeEqStrIntendedContract (parse : List Nat → Option MimeObs)
    (eqStr : MimeObs → List Nat → Bool) : Prop := ∀ m s, eqStr m s = mimeEqStrIntended parse m s
def MimeEqStrBehaviouralContract (eqStr : MimeObs → List Nat → Bool) : Prop :=
  ∀ m s, eqStr m s = relMimeEqStr m s

theorem mimeEq_refl (a : MimeObs) : mimeEq a a = true := by simp [mimeEq]
theorem mimeEq_symm (a b : MimeObs) : mimeEq a b = mimeEq b a := by
  simp only [mimeEq]; congr 1; apply propext; constructor <;> (intro h; exact ⟨h.1.symm, h.2.symm⟩)
theorem mimeEq_trans (a b c : MimeObs) :
    mimeEq a b = true → mimeEq b c = true → mimeEq a c = true := by
  simp only [mimeEq, decide_eq_true_eq]; intro h1 h2; exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! Sanity: `cmp` is consistent with `==` and antisymmetric (proved below);
transitivity remains a sanity obligation. -/
theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat; split <;> (try split) <;> simp_all <;> omega

theorem thenCmp_eq_iff (o k : Ordering) : thenCmp o k = .eq ↔ o = .eq ∧ k = .eq := by
  cases o <;> simp [thenCmp]

theorem lexCmp_eq_iff (a b : List Nat) : lexCmp a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [lexCmp]
  | cons x xs ih =>
    cases b with
    | nil => simp [lexCmp]
    | cons y ys =>
      simp only [lexCmp]
      have h := cmpNat_eq_iff x y
      cases hc : cmpNat x y <;> simp_all

theorem cmpBool_eq_iff (a b : Bool) : cmpBool a b = .eq ↔ a = b := by
  cases a <;> cases b <;> simp [cmpBool]

theorem nameCmp_eq_iff (a b : NameObs) : nameCmp a b = .eq ↔ a = b := by
  cases a; cases b; simp [nameCmp, thenCmp_eq_iff, lexCmp_eq_iff, cmpBool_eq_iff]

theorem paramCmp_eq_iff (p q : Param) : paramCmp p q = .eq ↔ p = q := by
  cases p; cases q; simp [paramCmp, paramNames, thenCmp_eq_iff, nameCmp_eq_iff]

theorem listCmp_eq_iff {α : Type} (c : α → α → Ordering) (hc : ∀ x y, c x y = .eq ↔ x = y)
    (a b : List α) : listCmp c a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [listCmp]
  | cons x xs ih => cases b with
    | nil => simp [listCmp]
    | cons y ys => simp [listCmp, thenCmp_eq_iff, hc, ih]

theorem mimeCmp_eq_iff (a b : MimeObs) : mimeCmp a b = .eq ↔ mimeEq a b = true := by
  simp [mimeCmp, mimeEq, thenCmp_eq_iff, lexCmp_eq_iff, listCmp_eq_iff _ paramCmp_eq_iff]

theorem cmpNat_swap (a b : Nat) : cmpNat b a = (cmpNat a b).swap := by
  unfold cmpNat
  rcases Nat.lt_trichotomy a b with h | h | h
  · have h1 : ¬ b < a := by omega
    have h2 : b ≠ a := by omega
    simp [h, h1, h2, Ordering.swap]
  · subst h; simp [Ordering.swap]
  · have h1 : ¬ a < b := by omega
    have h2 : a ≠ b := by omega
    simp [h, h1, h2, Ordering.swap]
theorem thenCmp_swap (o k : Ordering) : (thenCmp o k).swap = thenCmp o.swap k.swap := by
  cases o <;> rfl
theorem lexCmp_swap (a b : List Nat) : lexCmp b a = (lexCmp a b).swap := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b with
    | nil => rfl
    | cons y ys =>
      simp only [lexCmp]; rw [cmpNat_swap x y]
      cases hc : cmpNat x y <;> simp [Ordering.swap, ih]
theorem cmpBool_swap (a b : Bool) : cmpBool b a = (cmpBool a b).swap := by
  cases a <;> cases b <;> rfl
theorem nameCmp_swap (a b : NameObs) : nameCmp b a = (nameCmp a b).swap := by
  simp [nameCmp, thenCmp_swap, lexCmp_swap a.source, cmpBool_swap a.insensitive]
theorem paramCmp_swap (p q : Param) : paramCmp q p = (paramCmp p q).swap := by
  simp [paramCmp, thenCmp_swap, nameCmp_swap (paramNames p).1, nameCmp_swap (paramNames p).2]
theorem listCmp_swap {α : Type} (c : α → α → Ordering) (hc : ∀ x y, c y x = (c x y).swap)
    (a b : List α) : listCmp c b a = (listCmp c a b).swap := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih => cases b with
    | nil => rfl
    | cons y ys => simp [listCmp, thenCmp_swap, hc x y, ih]
theorem mimeCmp_swap (a b : MimeObs) : mimeCmp b a = (mimeCmp a b).swap := by
  simp [mimeCmp, thenCmp_swap, lexCmp_swap a.essence, listCmp_swap _ paramCmp_swap a.params]

/-- Sanity obligation: transitivity of `mimeCmp`. -/
theorem mimeCmp_trans_lt (a b c : MimeObs) :
    mimeCmp a b = .lt → mimeCmp b c = .lt → mimeCmp a c = .lt := by sorry

/-! ## Parameters and `get_param` -/

/-- `Params::next` on the remaining sequence. -/
def paramsNext : List Param → Option (NameObs × NameObs) × List Param
  | [] => (none, [])
  | p :: ps => (some (paramNames p), ps)

/-- `Params::size_hint`: exact. -/
def paramsSizeHint (rest : List Param) : Nat × Option Nat := (rest.length, some rest.length)

/-- `get_param::<&str>`: first parameter whose name equals `s` ignoring ASCII case. -/
def getParamStr (m : MimeObs) (s : List Nat) : Option NameObs :=
  (m.params.find? (fun p => nameEqStr ⟨p.name, true⟩ s)).map (fun p => (paramNames p).2)

/-- `get_param::<Name>`: first parameter whose name `Name` equals `n` structurally. -/
def getParamName (m : MimeObs) (n : NameObs) : Option NameObs :=
  (m.params.find? (fun p => nameEq n ⟨p.name, true⟩)).map (fun p => (paramNames p).2)

/-! ## `MimeIter` -/

def isCont (b : Nat) : Bool := decide (128 ≤ b ∧ b < 192)

/-- Strict UTF-8 scanner: `k` continuation bytes are still expected and the
next one must lie in `[lo, hi]` (RFC 3629 §4; no overlongs, surrogates or
values above U+10FFFF). -/
def utf8Go : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, [] => true
  | _ + 1, _, _, [] => false
  | 0, _, _, b :: rest =>
    if b < 0x80 then utf8Go 0 0 0 rest
    else if 0xC2 ≤ b ∧ b ≤ 0xDF then utf8Go 1 0x80 0xBF rest
    else if b = 0xE0 then utf8Go 2 0xA0 0xBF rest
    else if 0xE1 ≤ b ∧ b ≤ 0xEC then utf8Go 2 0x80 0xBF rest
    else if b = 0xED then utf8Go 2 0x80 0x9F rest
    else if 0xEE ≤ b ∧ b ≤ 0xEF then utf8Go 2 0x80 0xBF rest
    else if b = 0xF0 then utf8Go 3 0x90 0xBF rest
    else if 0xF1 ≤ b ∧ b ≤ 0xF3 then utf8Go 3 0x80 0xBF rest
    else if b = 0xF4 then utf8Go 3 0x80 0x8F rest
    else false
  | k + 1, lo, hi, b :: rest => decide (lo ≤ b ∧ b ≤ hi) && utf8Go k 0x80 0xBF rest

/-- Strict UTF-8 validity (Rust `str` invariant). -/
def validUtf8 (l : List Nat) : Bool := utf8Go 0 0 0 l

def nth (l : List Nat) (i : Nat) : Nat := (l.drop i).headD 0

/-- `str::is_char_boundary`. -/
def charBoundary (src : List Nat) (pos : Nat) : Bool :=
  decide (pos ≤ src.length) && (decide (pos = src.length) || !isCont (nth src pos))

/-- `char::len_utf8` of the character starting with lead byte `b`. -/
def utf8Width (b : Nat) : Nat := if b < 0x80 then 1 else if b < 0xE0 then 2 else if b < 0xF0 then 3 else 4

abbrev Item := Res (List Nat) MimeObs

/-- Release `MimeIter::next` loop (`parse.rs:56–101`); `fuel` bounds the
`continue` loop, which strictly increases `pos`. -/
def relIterLoop : Nat → List Nat → Nat → Option Item × Nat
  | 0, _, pos => (none, pos)
  | fuel + 1, src, pos =>
    if src.length ≤ pos then (none, pos)
    else match relParse (src.drop pos) with
      | .ok m => (some (.ok m), src.length)
      | .error (.invalidToken p _) =>
        let inv := pos + p
        let nxt := inv + utf8Width (nth src inv)
        if p = 0 then relIterLoop fuel src nxt
        else
          let slice := (src.drop pos).take p
          match relParse slice with
          | .ok m => (some (.ok m), nxt)
          | .error _ => (some (.error slice), inv)
      | .error _ => (none, src.length)

def relIterNext (src : List Nat) (pos : Nat) : Option Item × Nat :=
  relIterLoop (src.length + 1) src pos

/-- Sanity obligation: the fuel never runs out. -/
theorem relIterLoop_fuel (src : List Nat) (pos f : Nat) :
    src.length + 1 ≤ f → relIterLoop f src pos = relIterNext src pos := by sorry

/-- All items from `MimeIter::new(src)` until the first `None`. -/
def iterAllFuel (next : List Nat → Nat → Option Item × Nat) :
    Nat → List Nat → Nat → List Item
  | 0, _, _ => []
  | f + 1, src, pos =>
    match next src pos with
    | (none, _) => []
    | (some x, pos') => x :: iterAllFuel next f src pos'

def iterAll (next : List Nat → Nat → Option Item × Nat) (src : List Nat) : List Item :=
  iterAllFuel next (src.length + 1) src 0

/-- Split at commas outside quoted strings (a `\` inside quotes escapes the next byte). -/
def splitList : Bool → Bool → List Nat → List Nat → List (List Nat)
  | _, _, cur, [] => [cur]
  | q, esc, cur, b :: bs =>
    if q then
      if esc then splitList true false (cur ++ [b]) bs
      else if b = 92 then splitList true true (cur ++ [b]) bs
      else if b = 34 then splitList false false (cur ++ [b]) bs
      else splitList true false (cur ++ [b]) bs
    else if b = 44 then cur :: splitList false false [] bs
    else if b = 34 then splitList true false (cur ++ [b]) bs
    else splitList false false (cur ++ [b]) bs

def trimOWS (l : List Nat) : List Nat :=
  ((l.dropWhile isOWS).reverse.dropWhile isOWS).reverse

/-- RFC 7230 §7 `#media-type` elements: empty elements are ignored. -/
def listElements (src : List Nat) : List (List Nat) :=
  ((splitList false false [] src).map trimOWS).filter (fun e => !e.isEmpty)

/-- Intended item sequence: one item per element, `Ok` of its parse or `Err`
of the element text. -/
def listItems (parse : List Nat → Option MimeObs) (src : List Nat) : List Item :=
  (listElements src).map fun e => match parse e with
    | some m => .ok m
    | none => .error e

/-- Required for every profile: no panic is part of total success; the cursor
stays on a boundary; `Some` strictly advances; `None` parks at the end. -/
def MimeIterSafetyContract (next : List Nat → Nat → Option Item × Nat) : Prop :=
  ∀ src pos, validUtf8 src = true → charBoundary src pos = true →
    charBoundary src (next src pos).2 = true ∧
    (match (next src pos).1 with
     | some _ => pos < (next src pos).2
     | none => (next src pos).2 = src.length ∨ (src.length ≤ pos ∧ (next src pos).2 = pos))

def MimeIterBehaviouralContract (next : List Nat → Nat → Option Item × Nat) : Prop :=
  ∀ src pos, validUtf8 src = true → charBoundary src pos = true → next src pos = relIterNext src pos

def MimeIterIntendedContract (parse : List Nat → Option MimeObs)
    (next : List Nat → Nat → Option Item × Nat) : Prop :=
  ∀ src, validUtf8 src = true → iterAll next src = listItems parse src

/-! ## Constants -/

structure MimeConst where
  ident : String
  doc : String
  slash : Nat
  plus : Option Nat
  semi : Option Nat

/-- The 32 `Mime` constants of `mimes!` (`lib.rs:656–694`). The hidden
deprecated `TEXT_JAVSCRIPT` is defined as `TEXT_JAVASCRIPT`. -/
def mimeConsts : List MimeConst := [
  ⟨"STAR_STAR", "*/*", 1, none, none⟩,
  ⟨"TEXT_STAR", "text/*", 4, none, none⟩,
  ⟨"TEXT_PLAIN", "text/plain", 4, none, none⟩,
  ⟨"TEXT_PLAIN_UTF_8", "text/plain; charset=utf-8", 4, none, some 10⟩,
  ⟨"TEXT_HTML", "text/html", 4, none, none⟩,
  ⟨"TEXT_HTML_UTF_8", "text/html; charset=utf-8", 4, none, some 9⟩,
  ⟨"TEXT_CSS", "text/css", 4, none, none⟩,
  ⟨"TEXT_CSS_UTF_8", "text/css; charset=utf-8", 4, none, some 8⟩,
  ⟨"TEXT_JAVASCRIPT", "text/javascript", 4, none, none⟩,
  ⟨"TEXT_XML", "text/xml", 4, none, none⟩,
  ⟨"TEXT_EVENT_STREAM", "text/event-stream", 4, none, none⟩,
  ⟨"TEXT_CSV", "text/csv", 4, none, none⟩,
  ⟨"TEXT_CSV_UTF_8", "text/csv; charset=utf-8", 4, none, some 8⟩,
  ⟨"TEXT_TAB_SEPARATED_VALUES", "text/tab-separated-values", 4, none, none⟩,
  ⟨"TEXT_TAB_SEPARATED_VALUES_UTF_8", "text/tab-separated-values; charset=utf-8", 4, none, some 25⟩,
  ⟨"TEXT_VCARD", "text/vcard", 4, none, none⟩,
  ⟨"IMAGE_STAR", "image/*", 5, none, none⟩,
  ⟨"IMAGE_JPEG", "image/jpeg", 5, none, none⟩,
  ⟨"IMAGE_GIF", "image/gif", 5, none, none⟩,
  ⟨"IMAGE_PNG", "image/png", 5, none, none⟩,
  ⟨"IMAGE_BMP", "image/bmp", 5, none, none⟩,
  ⟨"IMAGE_SVG", "image/svg+xml", 5, some 9, none⟩,
  ⟨"FONT_WOFF", "font/woff", 4, none, none⟩,
  ⟨"FONT_WOFF2", "font/woff2", 4, none, none⟩,
  ⟨"APPLICATION_JSON", "application/json", 11, none, none⟩,
  ⟨"APPLICATION_JAVASCRIPT", "application/javascript", 11, none, none⟩,
  ⟨"APPLICATION_JAVASCRIPT_UTF_8", "application/javascript; charset=utf-8", 11, none, some 22⟩,
  ⟨"APPLICATION_WWW_FORM_URLENCODED", "application/x-www-form-urlencoded", 11, none, none⟩,
  ⟨"APPLICATION_OCTET_STREAM", "application/octet-stream", 11, none, none⟩,
  ⟨"APPLICATION_MSGPACK", "application/msgpack", 11, none, none⟩,
  ⟨"APPLICATION_PDF", "application/pdf", 11, none, none⟩,
  ⟨"MULTIPART_FORM_DATA", "multipart/form-data", 9, none, none⟩
]

/-- The 38 `Name` constants of `names!` (`lib.rs:508–562`); each is
`Name { source: <string>, insensitive: true }`. -/
def nameConsts : List (String × String) := [
  ("STAR", "*"), ("TEXT", "text"), ("IMAGE", "image"), ("AUDIO", "audio"), ("VIDEO", "video"),
  ("APPLICATION", "application"), ("MULTIPART", "multipart"), ("MESSAGE", "message"),
  ("MODEL", "model"), ("FONT", "font"), ("PLAIN", "plain"), ("HTML", "html"), ("XML", "xml"),
  ("JAVASCRIPT", "javascript"), ("CSS", "css"), ("CSV", "csv"), ("EVENT_STREAM", "event-stream"),
  ("VCARD", "vcard"), ("JSON", "json"), ("WWW_FORM_URLENCODED", "x-www-form-urlencoded"),
  ("MSGPACK", "msgpack"), ("OCTET_STREAM", "octet-stream"), ("PDF", "pdf"), ("WOFF", "woff"),
  ("WOFF2", "woff2"), ("FORM_DATA", "form-data"), ("BMP", "bmp"), ("GIF", "gif"),
  ("JPEG", "jpeg"), ("PNG", "png"), ("SVG", "svg"), ("BASIC", "basic"), ("MPEG", "mpeg"),
  ("MP4", "mp4"), ("OGG", "ogg"), ("CHARSET", "charset"), ("BOUNDARY", "boundary"),
  ("UTF_8", "utf-8")
]

def nameConstObs (c : String × String) : NameObs := ⟨bs c.2, true⟩

/-- Contract for constant `c`: its observables are those of parsing its
documented string, and `as_ref` returns exactly that string. -/
def MimeConstContract (obsOf : MimeConst → MimeObs) : Prop :=
  ∀ c ∈ mimeConsts, specParse (bs c.doc) = .ok (obsOf c) ∧ (obsOf c).source = bs c.doc

/-! ## Closed test vectors -/

-- tchar has 77 members, all ASCII.
example : ((List.range 256).filter isTchar).length = 77 := by decide
example : ((List.range 256).filter isRestrictedQuoted).length = 223 := by decide

-- Constants: field-derived observables equal both parsers' observables, and
-- `as_ref` is the documented string.
example : mimeConsts.all (fun c =>
    decide (specParse (bs c.doc) = .ok (fieldObs (bs c.doc) c.slash c.plus c.semi))) = true := by
  decide
example : mimeConsts.all (fun c =>
    decide (relParse (bs c.doc) = .ok (fieldObs (bs c.doc) c.slash c.plus c.semi))) = true := by
  decide
example : mimeConsts.length = 32 ∧ nameConsts.length = 38 := by decide
-- Name constants are lowercase tokens (so derived `==` agrees with ignore-case on them).
example : nameConsts.all (fun c => decide (lower (bs c.2) = bs c.2) && (bs c.2).all isTchar) = true := by
  decide
/-- Pairwise check that no two entries are `mimeEq`. -/
def pairwiseNotEq : List MimeObs → Bool
  | [] => true
  | m :: ms => ms.all (fun m' => !mimeEq m m') && pairwiseNotEq ms

-- Distinct constants are pairwise unequal under `mimeEq` (so the release's
-- atom comparison between two constants agrees with `mimeEq`).
set_option maxHeartbeats 4000000 in
example : pairwiseNotEq (mimeConsts.map (fun c => fieldObs (bs c.doc) c.slash c.plus c.semi)) = true := by
  decide

-- Parse: agreement cases.
example : relParse [] = .error .missingSlash ∧ specParse [] = .error (.exact .missingSlash) := by decide
example : relParse (bs "/") = .error (.invalidToken 0 47) ∧
    specParse (bs "/") = .error (.exact (.invalidToken 0 47)) := by decide
example : relParse (bs "text/;") = .error (.invalidToken 5 59) ∧
    specParse (bs "text/;") = .error (.exact (.invalidToken 5 59)) := by decide
example : relParse (bs "a/b;p") = .error .missingEqual ∧
    specParse (bs "a/b;p") = .error (.exact .missingEqual) := by decide
example : relParse (bs "a/b;p=\"x") = .error .missingQuote ∧
    specParse (bs "a/b;p=\"x") = .error (.exact .missingQuote) := by decide
example : relParse (bs "a/b;p=;q=x") = .error (.invalidToken 6 59) ∧
    specParse (bs "a/b;p=;q=x") = .error (.exact (.invalidToken 6 59)) := by decide
example : relParse (bs "a/b; ;p=x") = .error (.invalidToken 5 59) ∧
    specParse (bs "a/b; ;p=x") = .error (.exact (.invalidToken 5 59)) := by decide
example : relParse (bs "a/b; p = x") = .error (.invalidToken 6 32) ∧
    specParse (bs "a/b; p = x") = .error (.exact (.invalidToken 6 32)) := by decide
example : relParse (bs "é/b") = .error (.invalidToken 0 195) := by decide

example : relParse (bs "TEXT/PLAIN; CHARSET=UTF-8; FOO=BAR") = .ok
    { type_ := bs "text", subtype := bs "plain", suffix := none, essence := bs "text/plain",
      source := bs "text/plain; charset=utf-8; foo=BAR",
      params := [⟨bs "charset", bs "utf-8", true⟩, ⟨bs "foo", bs "BAR", false⟩] } := by decide
example : specParse (bs "TEXT/PLAIN; CHARSET=UTF-8; FOO=BAR") =
    .ok ((relParseOpt (bs "TEXT/PLAIN; CHARSET=UTF-8; FOO=BAR")).getD (mkObs [] [] [] [])) := by decide
example : relParse (bs "A/B+XML") = .ok
    { type_ := bs "a", subtype := bs "b", suffix := some (bs "xml"), essence := bs "a/b+xml",
      source := bs "a/b+xml", params := [] } := by decide
example : (relParseOpt (bs "a/+xml")).map (fun m => (m.subtype, m.suffix)) = some (bs "+xml", none) := by
  decide
example : (relParseOpt (bs "a/b+c+d")).map (fun m => (m.subtype, m.suffix)) = some (bs "b+c", some (bs "d")) := by
  decide
example : (relParseOpt (bs "a/b+")).map (fun m => m.suffix) = some (some []) := by decide
example : (relParseOpt (bs "a/b; ")).map (fun m => (m.source, m.params)) = some (bs "a/b", []) ∧
    (specParseOpt (bs "a/b; ")).map (fun m => (m.source, m.params)) = some (bs "a/b", []) := by decide
example : (relParseOpt (bs "a/b;p=x; ")).map (fun m => m.source) = some (bs "a/b;p=x; ") := by decide
example : relParseOpt (bs "a/b; charset=\"UTF-8\"; q=1") = specParseOpt (bs "a/b; charset=\"UTF-8\"; q=1") ∧
    (relParseOpt (bs "a/b; charset=\"UTF-8\"; q=1")).map (fun m => (m.source, m.params)) =
      some (bs "a/b; charset=\"utf-8\"; q=1", [⟨bs "charset", bs "utf-8", true⟩, ⟨bs "q", bs "1", false⟩]) := by
  decide
example : (relParseOpt (bs "a/b;p=\"é\"")).map (fun m => m.params) = some [⟨bs "p", [195, 169], false⟩] := by
  decide

-- Parse: intended vs release differences (candidate findings, see NOTES.md).
example : (relParseOpt (bs "text/")).map (fun m => m.subtype) = some [] ∧
    specParse (bs "text/") = .error .unnamed := by decide                                   -- F1
example : (relParseOpt (bs "a/b;p=")).map (fun m => m.params) = some [⟨bs "p", [], false⟩] ∧
    specParse (bs "a/b;p=") = .error .unnamed := by decide                                  -- F2
example : relParse (bs "a/b;p=\"\"") = .error .missingQuote ∧
    (specParseOpt (bs "a/b;p=\"\"")).map (fun m => m.params) = some [⟨bs "p", [], false⟩] := by decide  -- F3
example : (relParseOpt (bs "a/b;p=\"\"\"")).map (fun m => m.params) = some [⟨bs "p", [34], false⟩] ∧
    specParse (bs "a/b;p=\"\"\"") = .error (.exact (.invalidToken 8 34)) := by decide        -- F3
example : relParse (bs "a/b ;p=x") = .error (.invalidToken 3 32) ∧
    (specParseOpt (bs "a/b ;p=x")).map (fun m => m.params) = some [⟨bs "p", bs "x", false⟩] := by decide  -- F4
example : relParse (bs "a/b;p=x ;q=y") = .error (.invalidToken 7 32) ∧
    (specParseOpt (bs "a/b;p=x ;q=y")).isSome = true := by decide                           -- F4
example : relParseOpt (bs "a/b;p=\"x\" ;q=y") = specParseOpt (bs "a/b;p=\"x\" ;q=y") ∧
    (relParseOpt (bs "a/b;p=\"x\" ;q=y")).isSome = true := by decide                         -- F4 (contrast)
example : relParse (bs "a/b;\tp=x") = .error (.invalidToken 4 9) ∧
    (specParseOpt (bs "a/b;\tp=x")).isSome = true := by decide                              -- F5
example : relParse (bs "a/b;p=\"a\tb\"") = .error (.invalidToken 8 9) ∧
    (specParseOpt (bs "a/b;p=\"a\tb\"")).isSome = true := by decide                         -- F6
example : relParse (bs "a/b;p=\"a\\\"b\"") = .error (.invalidToken 10 98) ∧
    (specParseOpt (bs "a/b;p=\"a\\\"b\"")).map (fun m => m.params) =
      some [⟨bs "p", bs "a\\\"b", false⟩] := by decide                                       -- F7
example : (relParseOpt (bs "a/b;p=\"x\" ")).isSome = true ∧
    specParse (bs "a/b;p=\"x\" ") = .error .unnamed := by decide                            -- F11
-- Both reject, the intended error is `unnamed`, so the release error is admitted.
example : (specParse (bs "a/b;p=x ") = .error .unnamed) ∧
    relParse (bs "a/b;p=x ") = .error (.invalidToken 7 32) := by decide

-- Equality with strings.
def textPlain : MimeObs := fieldObs (bs "text/plain") 4 none none
def textPlainUtf8 : MimeObs := fieldObs (bs "text/plain; charset=utf-8") 4 none (some 10)
example : relMimeEqStr textPlain (bs "TEXT/PLAIN") = true := by decide
example : relMimeEqStr textPlain (bs "text/plain;") = false ∧
    mimeEqStrIntended relParseOpt textPlain (bs "text/plain;") = true := by decide           -- F8
example : (relParseOpt (bs "text/plain;")).map (fun m => relMimeEqStr m (bs "text/plain;")) = some false := by
  decide                                                                                     -- F8
example : relMimeEqStr textPlainUtf8 (bs "text/plain; charset=utf-8; ") = true ∧
    relMimeEqStr textPlainUtf8 (bs "text/plain;charset=\"UTF-8\"") = true := by decide
example : (relParseOpt (bs "a/b;p=x;q=y")).map (fun m => relMimeEqStr m (bs "a/b;q=y;p=x")) = some false := by
  decide

-- Name equality, flags and get_param.
example : nameEq ⟨bs "utf-8", false⟩ ⟨bs "utf-8", true⟩ = false ∧
    nameEqStr ⟨bs "utf-8", false⟩ (bs "UTF-8") = false ∧
    nameEqStr ⟨bs "utf-8", true⟩ (bs "UTF-8") = true ∧
    nameCmp ⟨bs "utf-8", false⟩ ⟨bs "utf-8", true⟩ = .lt := by decide
example : (relParseOpt (bs "a/b; p=1; P=2")).map (fun m => getParamStr m (bs "p")) =
    some (some ⟨bs "1", false⟩) := by decide
example : (relParseOpt (bs "a/b; CHARSET=UTF-8")).map (fun m => getParamName m ⟨CHARSET, true⟩) =
    some (some ⟨bs "utf-8", true⟩) := by decide
example : getParamStr textPlainUtf8 (bs "boundary") = none := by decide
example : paramsSizeHint textPlainUtf8.params = (1, some 1) := by decide

-- Order.
example : (do let a ← relParseOpt (bs "a/b"); let b ← relParseOpt (bs "a/b;p=x"); pure (mimeCmp a b)) =
    some .lt := by decide
example : (do let a ← relParseOpt (bs "a/b+c"); let b ← relParseOpt (bs "a/b;p=x"); pure (mimeCmp a b)) =
    some .gt := by decide
example : (do let a ← relParseOpt (bs "a/b;p=x"); let b ← relParseOpt (bs "A/B; P=\"x\""); pure (mimeCmp a b, mimeEq a b)) =
    some (.eq, true) := by decide

-- MimeIter (items projected to `as_ref` / error text).
def itemSrc : Item → Res (List Nat) (List Nat)
  | .ok m => .ok m.source
  | .error e => .error e

example : (iterAll relIterNext (bs "application/json, invalid, application/json")).map itemSrc =
    [.ok (bs "application/json"), .error (bs "invalid"), .ok (bs "application/json")] := by decide
example : (iterAll relIterNext (bs "é😀text/plain😀application/json")).map itemSrc =
    [.ok (bs "text/plain"), .ok (bs "application/json")] := by decide
example : (iterAll relIterNext (bs "a/b;p=\"x, y\", c/d")).map itemSrc =
    [.ok (bs "a/b;p=\"x, y\""), .ok (bs "c/d")] ∧
    (listItems specParseOpt (bs "a/b;p=\"x, y\", c/d")).map itemSrc =
    [.ok (bs "a/b;p=\"x, y\""), .ok (bs "c/d")] := by decide
example : (iterAll relIterNext (bs "text/pl@in, text/html")).map itemSrc =
    [.ok (bs "text/pl"), .error (bs "in"), .ok (bs "text/html")] ∧
    (listItems relParseOpt (bs "text/pl@in, text/html")).map itemSrc =
    [.error (bs "text/pl@in"), .ok (bs "text/html")] := by decide                           -- F9
example : (iterAll relIterNext (bs "text/html ;level=1, a/b")).map itemSrc =
    [.ok (bs "text/html"), .error (bs "level"), .error (bs "1"), .ok (bs "a/b")] := by decide  -- F9
example : (iterAll relIterNext (bs "text/html, invalid")).map itemSrc = [.ok (bs "text/html")] ∧
    (iterAll relIterNext (bs "invalid, text/html")).map itemSrc =
      [.error (bs "invalid"), .ok (bs "text/html")] ∧
    (listItems relParseOpt (bs "text/html, invalid")).map itemSrc =
      [.ok (bs "text/html"), .error (bs "invalid")] := by decide                             -- F10
example : (iterAll relIterNext (bs "a/b, c/d;p")).map itemSrc = [.ok (bs "a/b")] := by decide  -- F10
example : iterAll relIterNext (bs ",,") = [] ∧ iterAll relIterNext [] = [] ∧
    listItems specParseOpt (bs " , ,") = [] := by decide
example : relIterNext (bs "a/b, c/d") 0 = (some (.ok (fieldObs (bs "a/b") 1 none none)), 4) := by decide
example : validUtf8 (bs "é😀text") = true ∧ validUtf8 [0xC0, 0x80] = false ∧
    validUtf8 [0xED, 0xA0, 0x80] = false := by decide

end MimeSpecModel
