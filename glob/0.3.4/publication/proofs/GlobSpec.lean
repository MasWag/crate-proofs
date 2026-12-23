/-
  GlobSpec — independent specification of the pure API of `glob` 0.3.4.

  Written by the specification agent from the public documentation of
  `src/lib.rs` (rustdoc), README, the crate's own tests and POSIX fnmatch
  conventions. It does not import or mirror any generated Lean model.
  See `../specification.md` for the prose contracts and `NOTES.md` for the
  undocumented choices and candidate findings.

  Lean core only (no Mathlib, no Aeneas). Checked with Lean v4.35.0.

  Conventions
  * A Rust `&str`/`String` is modelled as its list of Unicode scalar values
    (`s.chars()`), a `List Char`. Positions are character indices (`Nat`).
  * Target is Unix (aarch64-apple-darwin): the only path separator is `'/'`.
  * Contracts are stated as `Prop`-valued postconditions over an abstract view
    of the outputs; the prover's theorems have the total-success shape
    `∀ x, premise x → ∃ out, f x = ok out ∧ Post x (abs out)`.
-/

namespace GlobSpec

/-! ## Representation bounds -/

/-- `isize::MAX` on a 64-bit target. -/
def isizeMax : Nat := 2 ^ 63 - 1

/-- UTF-8 byte length of a character list. -/
def utf8Len (s : List Char) : Nat := (s.map Char.utf8Size).foldr (· + ·) 0

/-- Invariant of every Rust `&str`: its byte length is at most `isize::MAX`.
    This is not an extra premise; every `&str` argument satisfies it. -/
def ValidStr (s : List Char) : Prop := utf8Len s ≤ isizeMax

/-! ## `MatchOptions` -/

/-- `MatchOptions` (all three public fields, in declaration order). -/
structure Options where
  caseSensitive : Bool
  requireLiteralSeparator : Bool
  requireLiteralLeadingDot : Bool
deriving DecidableEq, Repr

/-- `MatchOptions::new()` — documented value. -/
def Options.new : Options :=
  { caseSensitive := true, requireLiteralSeparator := false, requireLiteralLeadingDot := false }

/-- `MatchOptions::default()` — documented in the note of `MatchOptions::new`
    (`case_sensitive` is `false`) and by `#[derive(Default)]` (all `false`). -/
def Options.default : Options :=
  { caseSensitive := false, requireLiteralSeparator := false, requireLiteralLeadingDot := false }

/-- `bool` ordering: `false < true`. -/
def boolCmp : Bool → Bool → Ordering
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq

/-- Derived `Ord` on `MatchOptions`: lexicographic in field declaration order. -/
def Options.cmp (a b : Options) : Ordering :=
  match boolCmp a.caseSensitive b.caseSensitive with
  | .eq =>
    match boolCmp a.requireLiteralSeparator b.requireLiteralSeparator with
    | .eq => boolCmp a.requireLiteralLeadingDot b.requireLiteralLeadingDot
    | r => r
  | r => r

/-! ## Pattern syntax (parsed form) -/

/-- One member of a bracket expression: a single character or a range `lo-hi`. -/
inductive SetItem where
  | single (c : Char)
  | range (lo hi : Char)
deriving DecidableEq, Repr

/-- Spec tokens of a parsed pattern.
    * `lit c`   — an ordinary character (matched literally).
    * `any`     — `?`.
    * `star`    — `*`.
    * `within`  — `[...]`.
    * `except`  — `[!...]`.
    * `recDir`  — the component `**` followed by a literal `/` in the pattern
                  (the `/` belongs to this token).
    * `recAll`  — the component `**` at the end of the pattern. -/
inductive Tok where
  | lit (c : Char)
  | any
  | star
  | within (items : List SetItem)
  | except (items : List SetItem)
  | recDir
  | recAll
deriving DecidableEq, Repr

/-- The three `PatternError` kinds; `msg` is the exact `&'static str`. -/
inductive ErrKind where
  | wildcards
  | recursiveWildcards
  | invalidRange
deriving DecidableEq, Repr

def ErrKind.msg : ErrKind → String
  | .wildcards => "wildcards are either regular `*` or recursive `**`"
  | .recursiveWildcards => "recursive wildcards must form a single path component"
  | .invalidRange => "invalid range pattern"

/-- Body of a bracket expression up to (excluding) the first `]`, and the
    input after that `]`. `none` if there is no `]`. -/
def splitClose : List Char → Option (List Char × List Char)
  | [] => none
  | ']' :: r => some ([], r)
  | c :: r => (splitClose r).map fun p => (c :: p.1, p.2)

/-- Input after an opening `[`. Returns (negated?, member characters, rest).
    The first character after `[` or `[!` is always a member (so `]` there is
    literal); the set ends at the next `]`. -/
def bracket : List Char → Option (Bool × List Char × List Char)
  | '!' :: c :: r => (splitClose r).map fun p => (true, c :: p.1, p.2)
  | c :: r =>
    if c = '!' then none
    else (splitClose r).map fun p => (false, c :: p.1, p.2)
  | [] => none

/-- Members of a bracket body, read left to right; `x-y` forms a range
    whenever a character is followed by `-` and another character
    (undocumented choice U3 for bodies such as `a-b-c`). -/
def setItems : List Char → List SetItem
  | a :: '-' :: b :: r => .range a b :: setItems r
  | a :: r => .single a :: setItems r
  | [] => []

theorem splitClose_length :
    ∀ {l b rest : List Char}, splitClose l = some (b, rest) → rest.length < l.length := by
  intro l
  induction l with
  | nil => intro b rest h; simp [splitClose] at h
  | cons c r ih =>
    intro b rest h
    by_cases hc : c = ']'
    · subst hc; simp [splitClose] at h; obtain ⟨_, rfl⟩ := h; simp
    · have h' : (splitClose r).map (fun p => (c :: p.1, p.2)) = some (b, rest) := by
        simpa [splitClose, hc] using h
      cases hr : splitClose r with
      | none => simp [hr] at h'
      | some p =>
        simp [hr] at h'
        obtain ⟨_, rfl⟩ := h'
        have := ih (b := p.1) (rest := p.2) (by simp [hr])
        simp; omega

theorem bracket_length :
    ∀ {l : List Char} {n : Bool} {b rest : List Char},
      bracket l = some (n, b, rest) → rest.length < l.length := by
  intro l n b rest h
  match l, h with
  | '!' :: c :: r, h =>
    cases hr : splitClose r with
    | none => simp [bracket, hr] at h
    | some p =>
      simp [bracket, hr] at h
      obtain ⟨_, _, rfl⟩ := h
      have := splitClose_length (l := r) (b := p.1) (rest := p.2) (by simp [hr])
      simp; omega
  | c :: r, h =>
    by_cases hc : c = '!'
    · subst hc
      cases r with
      | nil => simp [bracket] at h
      | cons d r' =>
        cases hr : splitClose r' with
        | none => simp [bracket, hr] at h
        | some p =>
          simp [bracket, hr] at h
          obtain ⟨_, _, rfl⟩ := h
          have := splitClose_length (l := r') (b := p.1) (rest := p.2) (by simp [hr])
          simp; omega
    · cases hr : splitClose r with
      | none => simp [bracket, hc, hr] at h
      | some p =>
        simp [bracket, hc, hr] at h
        obtain ⟨_, _, rfl⟩ := h
        have := splitClose_length (l := r) (b := p.1) (rest := p.2) (by simp [hr])
        simp; omega

/-- Spec parser. `pos` is the character index of the head of the input,
    `compStart` says whether the head starts a path component (start of the
    pattern, or the previous pattern character is `/`). The first offending
    construct from the left determines the error.

    Error positions (documented only as "approximate"; the instances in the
    release tests are pinned, the general rule is choice U1):
    * a run of three or more `*` starting at `k`      → `k + 2`, `wildcards`;
    * `**` at `k` not at a component start           → `k - 1`, `recursiveWildcards`;
    * `**` at `k` at a component start, followed by
      a character other than `/`                      → `k + 2`, `recursiveWildcards`;
    * `[` at `k` with no valid closing `]`            → `k`,     `invalidRange`. -/
def parseFrom (pos : Nat) (compStart : Bool) :
    List Char → Except (Nat × ErrKind) (List Tok)
  | [] => .ok []
  | '?' :: r => (Tok.any :: ·) <$> parseFrom (pos + 1) false r
  | '*' :: '*' :: '*' :: _ => .error (pos + 2, .wildcards)
  | '*' :: '*' :: [] =>
    if compStart then .ok [Tok.recAll] else .error (pos - 1, .recursiveWildcards)
  | '*' :: '*' :: '/' :: r =>
    if compStart then (Tok.recDir :: ·) <$> parseFrom (pos + 3) true r
    else .error (pos - 1, .recursiveWildcards)
  | '*' :: '*' :: _ :: _ =>
    if compStart then .error (pos + 2, .recursiveWildcards)
    else .error (pos - 1, .recursiveWildcards)
  | '*' :: r => (Tok.star :: ·) <$> parseFrom (pos + 1) false r
  | '[' :: r =>
    match h : bracket r with
    | none => .error (pos, .invalidRange)
    | some (neg, body, rest) =>
      have : rest.length < r.length := bracket_length h
      let tok := if neg then Tok.except (setItems body) else Tok.within (setItems body)
      (tok :: ·) <$> parseFrom (pos + 1 + (r.length - rest.length)) false rest
  | c :: r => (Tok.lit c :: ·) <$> parseFrom (pos + 1) (c == '/') r
termination_by l => l.length

/-- `Pattern::new` as a spec function on the character list. -/
def parse (p : List Char) : Except (Nat × ErrKind) (List Tok) := parseFrom 0 true p

/-! ## Matching semantics -/

def asciiLower (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def asciiUpper (c : Char) : Char :=
  if 'a' ≤ c ∧ c ≤ 'z' then Char.ofNat (c.toNat - 32) else c

/-- Characters equivalent to `d` under the options: `d` itself, plus its
    ASCII case variants when `case_sensitive` is false (field doc: only
    ASCII upper/lower case relationships are considered). -/
def caseVariants (o : Options) (d : Char) : List Char :=
  if o.caseSensitive then [d] else [d, asciiLower d, asciiUpper d]

/-- Literal pattern character `c` matches input character `d`. -/
def charEq (o : Options) (c d : Char) : Bool := (caseVariants o d).contains c

def SetItem.has : SetItem → Char → Bool
  | .single c, d => c == d
  | .range lo hi, d => decide (lo ≤ d) && decide (d ≤ hi)

/-- `d` is denoted by the bracket body: some case variant of `d` is a member
    (choice U2: under case-insensitivity the denoted set is closed under ASCII
    case equivalence; a reversed range is empty). -/
def inSet (o : Options) (items : List SetItem) (d : Char) : Bool :=
  items.any fun it => (caseVariants o d).any it.has

/-- `require_literal_leading_dot`: a `.` that starts the string or follows a
    `/` (`ps` = "previous character is a separator, or none") must be matched
    by a literal `.`. -/
def leadingDot (o : Options) (ps : Bool) (d : Char) : Bool :=
  o.requireLiteralLeadingDot && ps && d == '.'

/-- Input character `d` at a position with separator-context `ps` may be
    matched by a wildcard (`?`, `*`, `[...]`, `[!...]`): it is not a separator
    under `require_literal_separator`, and not a leading dot under
    `require_literal_leading_dot`. -/
def wildOk (o : Options) (ps : Bool) (d : Char) : Bool :=
  !(o.requireLiteralSeparator && d == '/') && !leadingDot o ps d

/-- `*` matches `w`: every character of `w` could be matched by a wildcard
    at its position. -/
def wildRun (o : Options) : Bool → List Char → Bool
  | _, [] => true
  | ps, d :: w => wildOk o ps d && wildRun o (d == '/') w

/-- No path component begun inside `w` starts with `.` (only under
    `require_literal_leading_dot`). Separators are allowed: `**` is not
    restricted by `require_literal_separator`. -/
def dotFree (o : Options) : Bool → List Char → Bool
  | _, [] => true
  | ps, d :: w => !leadingDot o ps d && dotFree o (d == '/') w

/-- `**/` matches `w`: a run of zero or more complete path components each
    followed by `/`, i.e. `w` is empty or ends with `/`. -/
def recDirOk (o : Options) (ps : Bool) (w : List Char) : Bool :=
  (w.isEmpty || w.getLast? == some '/') && dotFree o ps w

/-- Trailing `**` matches `w`: any remainder (the current directory and any
    subdirectories), subject to the leading-dot rule. -/
def recAllOk (o : Options) (ps : Bool) (w : List Char) : Bool := dotFree o ps w

/-- Separator context after consuming `w` in context `ps`. -/
def lastSep (ps : Bool) (w : List Char) : Bool :=
  match w.getLast? with
  | none => ps
  | some c => c == '/'

/-- Declarative matching relation. `Matches o ps toks s`: the token list
    denotes the string `s` when the character before `s` is a separator or
    absent iff `ps`. Top level: `Matches o true toks s`. -/
inductive Matches (o : Options) : Bool → List Tok → List Char → Prop where
  | nil (ps : Bool) : Matches o ps [] []
  | lit {ps : Bool} {c d : Char} {r : List Tok} {t : List Char} :
      charEq o c d = true → Matches o (d == '/') r t →
      Matches o ps (.lit c :: r) (d :: t)
  | any {ps : Bool} {d : Char} {r : List Tok} {t : List Char} :
      wildOk o ps d = true → Matches o (d == '/') r t →
      Matches o ps (.any :: r) (d :: t)
  | within {ps : Bool} {items : List SetItem} {d : Char} {r : List Tok} {t : List Char} :
      wildOk o ps d = true → inSet o items d = true → Matches o (d == '/') r t →
      Matches o ps (.within items :: r) (d :: t)
  | except {ps : Bool} {items : List SetItem} {d : Char} {r : List Tok} {t : List Char} :
      wildOk o ps d = true → inSet o items d = false → Matches o (d == '/') r t →
      Matches o ps (.except items :: r) (d :: t)
  | star {ps : Bool} {r : List Tok} {s w t : List Char} :
      s = w ++ t → wildRun o ps w = true → Matches o (lastSep ps w) r t →
      Matches o ps (.star :: r) s
  | recDir {ps : Bool} {r : List Tok} {s w t : List Char} :
      s = w ++ t → recDirOk o ps w = true → Matches o (lastSep ps w) r t →
      Matches o ps (.recDir :: r) s
  | recAll {ps : Bool} {r : List Tok} {s w t : List Char} :
      s = w ++ t → recAllOk o ps w = true → Matches o (lastSep ps w) r t →
      Matches o ps (.recAll :: r) s

/-- The language of an accepted pattern string under options `o`. -/
def PatMatches (o : Options) (p s : List Char) : Prop :=
  ∃ toks, parse p = .ok toks ∧ Matches o true toks s

/-! ### Exhaustive (non-pruning) decision procedure, for sanity checks only -/

def splits : List Char → List (List Char × List Char)
  | [] => [([], [])]
  | c :: s => ([], c :: s) :: (splits s).map fun p => (c :: p.1, p.2)

def matchesB (o : Options) : Bool → List Tok → List Char → Bool
  | _, [], s => s.isEmpty
  | _, .lit c :: r, s =>
    match s with
    | [] => false
    | d :: t => charEq o c d && matchesB o (d == '/') r t
  | ps, .any :: r, s =>
    match s with
    | [] => false
    | d :: t => wildOk o ps d && matchesB o (d == '/') r t
  | ps, .within items :: r, s =>
    match s with
    | [] => false
    | d :: t => wildOk o ps d && inSet o items d && matchesB o (d == '/') r t
  | ps, .except items :: r, s =>
    match s with
    | [] => false
    | d :: t => wildOk o ps d && !inSet o items d && matchesB o (d == '/') r t
  | ps, .star :: r, s =>
    (splits s).any fun p => wildRun o ps p.1 && matchesB o (lastSep ps p.1) r p.2
  | ps, .recDir :: r, s =>
    (splits s).any fun p => recDirOk o ps p.1 && matchesB o (lastSep ps p.1) r p.2
  | ps, .recAll :: r, s =>
    (splits s).any fun p => recAllOk o ps p.1 && matchesB o (lastSep ps p.1) r p.2

theorem mem_splits : ∀ {s w t : List Char}, (w, t) ∈ splits s ↔ s = w ++ t := by
  intro s
  induction s with
  | nil => intro w t; cases w <;> simp [splits]
  | cons c s ih =>
    intro w t
    cases w with
    | nil => simp [splits, eq_comm]
    | cons d w =>
      simp only [splits, List.mem_cons, List.mem_map, List.cons_append, List.cons.injEq]
      constructor
      · rintro (h | ⟨⟨w', t'⟩, hm, h⟩)
        · simp at h
        · simp only [Prod.mk.injEq, List.cons.injEq] at h
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨rfl, ih.mp hm⟩
      · rintro ⟨rfl, rfl⟩
        exact Or.inr ⟨(w, t), ih.mpr rfl, rfl⟩

theorem any_splits {s : List Char} {f : List Char × List Char → Bool} :
    (splits s).any f = true ↔ ∃ w t, s = w ++ t ∧ f (w, t) = true := by
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨⟨w, t⟩, hm, hf⟩; exact ⟨w, t, mem_splits.mp hm, hf⟩
  · rintro ⟨w, t, he, hf⟩; exact ⟨(w, t), mem_splits.mpr he, hf⟩

/-- The decision procedure is adequate for the declarative relation. -/
theorem matchesB_iff (o : Options) :
    ∀ (toks : List Tok) (ps : Bool) (s : List Char),
      matchesB o ps toks s = true ↔ Matches o ps toks s := by
  intro toks
  induction toks with
  | nil =>
    intro ps s
    constructor
    · intro h; cases s with
      | nil => exact .nil ps
      | cons _ _ => simp [matchesB] at h
    · intro h; cases h; simp [matchesB]
  | cons tok r ih =>
    intro ps s
    cases tok with
    | lit c =>
      cases s with
      | nil => simp [matchesB]; intro h; cases h
      | cons d t =>
        simp only [matchesB, Bool.and_eq_true]
        constructor
        · rintro ⟨h1, h2⟩; exact .lit h1 ((ih _ _).mp h2)
        · intro h; cases h with
          | lit h1 h2 => exact ⟨h1, (ih _ _).mpr h2⟩
    | any =>
      cases s with
      | nil => simp [matchesB]; intro h; cases h
      | cons d t =>
        simp only [matchesB, Bool.and_eq_true]
        constructor
        · rintro ⟨h1, h2⟩; exact .any h1 ((ih _ _).mp h2)
        · intro h; cases h with
          | any h1 h2 => exact ⟨h1, (ih _ _).mpr h2⟩
    | within items =>
      cases s with
      | nil => simp [matchesB]; intro h; cases h
      | cons d t =>
        simp only [matchesB, Bool.and_eq_true]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact .within h1 h2 ((ih _ _).mp h3)
        · intro h; cases h with
          | within h1 h2 h3 => exact ⟨⟨h1, h2⟩, (ih _ _).mpr h3⟩
    | except items =>
      cases s with
      | nil => simp [matchesB]; intro h; cases h
      | cons d t =>
        simp only [matchesB, Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩; exact .except h1 h2 ((ih _ _).mp h3)
        · intro h; cases h with
          | except h1 h2 h3 => exact ⟨⟨h1, h2⟩, (ih _ _).mpr h3⟩
    | star =>
      simp only [matchesB, any_splits, Bool.and_eq_true]
      constructor
      · rintro ⟨w, t, he, h1, h2⟩; exact .star he h1 ((ih _ _).mp h2)
      · intro h; cases h with
        | star he h1 h2 => exact ⟨_, _, he, h1, (ih _ _).mpr h2⟩
    | recDir =>
      simp only [matchesB, any_splits, Bool.and_eq_true]
      constructor
      · rintro ⟨w, t, he, h1, h2⟩; exact .recDir he h1 ((ih _ _).mp h2)
      · intro h; cases h with
        | recDir he h1 h2 => exact ⟨_, _, he, h1, (ih _ _).mpr h2⟩
    | recAll =>
      simp only [matchesB, any_splits, Bool.and_eq_true]
      constructor
      · rintro ⟨w, t, he, h1, h2⟩; exact .recAll he h1 ((ih _ _).mp h2)
      · intro h; cases h with
        | recAll he h1 h2 => exact ⟨_, _, he, h1, (ih _ _).mpr h2⟩

instance (o : Options) (ps : Bool) (toks : List Tok) (s : List Char) :
    Decidable (Matches o ps toks s) :=
  decidable_of_iff _ (matchesB_iff o toks ps s)

/-- Executable form of `PatMatches` (false on rejected patterns). -/
def patMatchesB (o : Options) (p s : String) : Bool :=
  match parse p.toList with
  | .ok toks => matchesB o true toks s.toList
  | .error _ => false

/-! ## `Pattern::escape` -/

/-- `Pattern::escape`: each of `? * [ ]` becomes `[c]`; everything else is copied. -/
def escape : List Char → List Char
  | [] => []
  | c :: s =>
    if c = '?' ∨ c = '*' ∨ c = '[' ∨ c = ']' then '[' :: c :: ']' :: escape s
    else c :: escape s

/-! ## Contracts (postconditions the prover must establish)

`PatternView` is the observable view of a Rust `Pattern` value: its
`as_str()` and its `matches_with` / `matches` functions. The abstraction of a
Rust `Pattern` `pat` is
`⟨as_str pat, fun s o => matches_with pat s o, fun s => matches pat s⟩`,
each of which must itself be total (specification.md §Totality). -/

structure PatternView where
  asStr : List Char
  matchesWith : List Char → Options → Bool
  matchesDefault : List Char → Bool

/-- The view denotes the token list under every option value, and `matches`
    is `matches_with` at `MatchOptions::new()`. -/
def Denotes (toks : List Tok) (v : PatternView) : Prop :=
  (∀ s o, v.matchesWith s o = true ↔ Matches o true toks s) ∧
  (∀ s, v.matchesDefault s = v.matchesWith s Options.new)

/-- C1. `Pattern::new(p)` (and `FromStr::from_str`). A Rust
    `Err(PatternError { pos, msg })` is abstracted as `.error (pos, msg)`. -/
def NewPost (p : List Char) : Except (Nat × String) PatternView → Prop
  | .error (pos, msg) => ∃ k, parse p = .error (pos, k) ∧ msg = k.msg
  | .ok v => v.asStr = p ∧ ∃ toks, parse p = .ok toks ∧ Denotes toks v

/-- C2. `Pattern::escape(s)` returns exactly `escape s`. -/
def EscapePost (s out : List Char) : Prop := out = escape s

/-- C3 (documented guarantee, pure spec obligation): the escaped string
    compiles and, under `MatchOptions::new()` (i.e. `Pattern::matches`),
    matches the input string and nothing else. -/
def EscapeGuaranteeDoc : Prop :=
  ∀ s : List Char, ∃ toks, parse (escape s) = .ok toks ∧
    ∀ t, Matches Options.new true toks t ↔ t = s

/-- C3' (stronger, derived): the same for every option value with
    `case_sensitive = true`. Not documented; see specification.md. -/
def EscapeGuaranteeCaseSensitive : Prop :=
  ∀ (o : Options), o.caseSensitive = true → ∀ s : List Char,
    ∃ toks, parse (escape s) = .ok toks ∧ ∀ t, Matches o true toks t ↔ t = s

/-- C3 lifted to the implementation: `Pattern::new(&Pattern::escape(s))` is
    `Ok(pat)` and `pat.matches(t)` iff `t = s`. Follows from C1–C3. -/
def EscapeGuaranteeImpl (newV : List Char → Except (Nat × String) PatternView)
    (esc : List Char → List Char) : Prop :=
  ∀ s, ∃ v, newV (esc s) = .ok v ∧ ∀ t, v.matchesDefault t = true ↔ t = s

/-- C4. `MatchOptions::new()` / `MatchOptions::default()`. -/
def OptionsNewPost (out : Options) : Prop := out = Options.new
def OptionsDefaultPost (out : Options) : Prop := out = Options.default

/-- C5. Derived `PartialEq`/`Ord`/`Clone`/`Copy` on `MatchOptions`. -/
def OptionsEqPost (a b : Options) (r : Bool) : Prop := r = decide (a = b)
def OptionsCmpPost (a b : Options) (r : Ordering) : Prop := r = Options.cmp a b
def OptionsClonePost (a out : Options) : Prop := out = a

/-- Lexicographic order on scalar-value lists. For valid UTF-8 this equals the
    byte-lexicographic order of `str`/`String` (property of UTF-8). -/
def lexCmp : List Char → List Char → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a.val b.val with
    | .eq => lexCmp as bs
    | r => r

/-- C6. Derived `PartialEq`/`Ord` on `Pattern` (choice U6): for patterns
    obtained from `new`/`from_str`/`default`/`clone`, equality and order are
    those of `as_str()`. -/
def PatternEqPost (v w : PatternView) (r : Bool) : Prop := r = decide (v.asStr = w.asStr)
def PatternCmpPost (v w : PatternView) (r : Ordering) : Prop := r = lexCmp v.asStr w.asStr

/-- C7. `Pattern::default()`: as `Pattern::new("")` — `as_str() == ""` and it
    matches exactly the empty string. -/
def PatternDefaultPost (v : PatternView) : Prop := v.asStr = [] ∧ Denotes [] v

/-- C8. `Clone for Pattern`: same view. -/
def PatternClonePost (v out : PatternView) : Prop :=
  out.asStr = v.asStr ∧ ∀ toks, Denotes toks v → Denotes toks out

/-- C9. `<PatternError as Error>::description` returns `msg`; public fields
    `pos`, `msg` are read as is. -/
def DescriptionPost (_pos : Nat) (msg out : String) : Prop := out = msg

/-- C10. `Pattern::escape` premise: the output fits in a `String`. -/
def EscapePremise (s : List Char) : Prop := utf8Len (escape s) ≤ isizeMax

/-! ## Sanity checks against the documentation and release tests -/

-- Documented examples (`Pattern::matches` rustdoc).
#guard patMatchesB .new "c?t" "cat"
#guard patMatchesB .new "k[!e]tteh" "kitteh"
#guard patMatchesB .new "d*g" "doog"
example : PatMatches .new "c?t".toList "cat".toList :=
  ⟨[.lit 'c', .any, .lit 't'], by simp [parse, parseFrom]; rfl, by decide⟩

-- MatchOptions values.
#guard Options.new != Options.default
#guard Options.cmp Options.default Options.new == .lt
#guard Options.cmp ⟨false, true, false⟩ ⟨true, false, false⟩ == .lt
#guard Options.cmp ⟨true, false, true⟩ ⟨true, true, false⟩ == .lt

-- Error positions pinned by release tests (`test_wildcard_errors`,
-- `test_unclosed_bracket_errors`, `test_pattern_from_str`).
def errOf (p : String) : Option (Nat × ErrKind) :=
  match parse p.toList with
  | .error e => some e
  | .ok _ => none

#guard errOf "a/**b" == some (4, .recursiveWildcards)
#guard errOf "a/bc**" == some (3, .recursiveWildcards)
#guard errOf "a/*****" == some (4, .wildcards)
#guard errOf "a/b**c**d" == some (2, .recursiveWildcards)
#guard errOf "a**b" == some (0, .recursiveWildcards)
#guard errOf "abc[def" == some (3, .invalidRange)
#guard errOf "abc[!def" == some (3, .invalidRange)
#guard errOf "abc[" == some (3, .invalidRange)
#guard errOf "abc[!" == some (3, .invalidRange)
#guard errOf "abc[d" == some (3, .invalidRange)
#guard errOf "abc[!d" == some (3, .invalidRange)
#guard errOf "abc[]" == some (3, .invalidRange)
#guard errOf "abc[!]" == some (3, .invalidRange)
-- Accepted forms.
#guard errOf "" == none
#guard errOf "**" == none
#guard errOf "**/test" == none
#guard errOf "/**/test" == none
#guard errOf "some/**/**/needle.txt" == none
#guard errOf "[]]" == none
#guard errOf "[!]]" == none
#guard errOf "a]b" == none
#guard errOf "[*]" == none
def toksOf (p : String) : Option (List Tok) :=
  match parse p.toList with
  | .ok t => some t
  | .error _ => none

#guard toksOf "[a-c-]" == some [.within [.range 'a' 'c', .single '-']]
#guard toksOf "[!-abc]" == some [.except [.single '-', .single 'a', .single 'b', .single 'c']]
#guard toksOf "[]-a]" == some [.within [.range ']' 'a']]
#guard toksOf "[a-]]" == some [.within [.single 'a', .single '-'], .lit ']']
#guard toksOf "a/**" == some [.lit 'a', .lit '/', .recAll]
#guard toksOf "**/x" == some [.recDir, .lit 'x']

-- `test_wildcards`.
#guard patMatchesB .new "a*b" "a_b"
#guard patMatchesB .new "a*b*c" "abc"
#guard !patMatchesB .new "a*b*c" "abcd"
#guard patMatchesB .new "a*b*c" "a___b___c"
#guard patMatchesB .new "abc*abc*abc" "abcabcabcabcabcabcabc"
#guard !patMatchesB .new "abc*abc*abc" "abcabcabcabcabcabcabca"
#guard patMatchesB .new "a*b[xyz]c*d" "abxcdbxcddd"

-- `test_recursive_wildcards`.
#guard patMatchesB .new "some/**/needle.txt" "some/needle.txt"
#guard patMatchesB .new "some/**/needle.txt" "some/one/two/needle.txt"
#guard !patMatchesB .new "some/**/needle.txt" "some/other/notthis.txt"
#guard patMatchesB .new "**" "abcde"
#guard patMatchesB .new "**" ""
#guard patMatchesB .new "**" ".asdf"
#guard patMatchesB .new "**" "/x/.asdf"
#guard patMatchesB .new "some/**/**/needle.txt" "some/needle.txt"
#guard patMatchesB .new "some/**/**/needle.txt" "some/one/needle.txt"
#guard !patMatchesB .new "some/**/**/needle.txt" "some/other/notthis.txt"
#guard patMatchesB .new "**/test" "one/two/test"
#guard patMatchesB .new "**/test" "test"
#guard patMatchesB .new "/**/test" "/one/two/test"
#guard patMatchesB .new "/**/test" "/test"
#guard !patMatchesB .new "/**/test" "/one/notthis"
#guard !patMatchesB .new "/**/test" "/notthis"
#guard patMatchesB .new "**/.*" ".abc"
#guard patMatchesB .new "**/.*" "abc/.abc"
#guard !patMatchesB .new "**/.*" "ab.c"
#guard !patMatchesB .new "**/.*" "abc/ab.c"

-- `test_range_pattern`.
#guard patMatchesB .new "a[0-9]b" "a5b"
#guard !patMatchesB .new "a[0-9]b" "a_b"
#guard !patMatchesB .new "a[!0-9]b" "a5b"
#guard patMatchesB .new "a[!0-9]b" "a_b"
#guard patMatchesB .new "[1a-z23]" "q"
#guard patMatchesB ⟨false, false, false⟩ "[123a-z]" "Q"
#guard patMatchesB .new "[a-c-]" "-"
#guard !patMatchesB .new "[a-c-]" "d"
#guard patMatchesB .new "[-abc]" "-"
#guard !patMatchesB .new "[2-1]" "1"
#guard !patMatchesB .new "[2-1]" "2"
#guard patMatchesB .new "[-]" "-"
#guard !patMatchesB .new "[!-]" "-"

-- `test_pattern_matches`.
#guard patMatchesB .new "*hello.txt" "some/path/to/hello.txt"
#guard patMatchesB .new "*hello.txt" "some\\path\\to\\hello.txt"
#guard !patMatchesB .new "*hello.txt" "hello.txt-and-then-some"
#guard patMatchesB .new "*some/path/to/hello.txt" "a/bigger/some/path/to/hello.txt"
#guard !patMatchesB .new "*some/path/to/hello.txt" "some/other/path/to/hello.txt"

-- `test_pattern_escape`.
#guard String.ofList (escape "_[_]_?_*_!_".toList) == "_[[]_[]]_[?]_[*]_!_"
#guard patMatchesB .new (String.ofList (escape "_[_]_?_*_!_".toList)) "_[_]_?_*_!_"

-- Case-insensitivity tests.
#guard patMatchesB ⟨false, false, false⟩ "aBcDeFg" "AbCdEfG"
#guard patMatchesB ⟨false, false, false⟩ "[a]" "A"
#guard !patMatchesB .new "[a]" "A"
#guard !patMatchesB ⟨false, false, false⟩ "[!a]" "A"
#guard patMatchesB .new "[!a]" "A"

-- `test_pattern_matches_require_literal_separator`.
#guard patMatchesB ⟨true, true, false⟩ "abc/def" "abc/def"
#guard !patMatchesB ⟨true, true, false⟩ "abc?def" "abc/def"
#guard !patMatchesB ⟨true, true, false⟩ "abc*def" "abc/def"
#guard !patMatchesB ⟨true, true, false⟩ "abc[/]def" "abc/def"
#guard patMatchesB .new "abc?def" "abc/def"
#guard patMatchesB .new "abc*def" "abc/def"
#guard patMatchesB .new "abc[/]def" "abc/def"

-- `test_pattern_matches_require_literal_leading_dot`.
#guard patMatchesB .new "*.txt" ".hello.txt"
#guard !patMatchesB ⟨true, false, true⟩ "*.txt" ".hello.txt"
#guard patMatchesB ⟨true, false, true⟩ ".*.*" ".hello.txt"
#guard !patMatchesB ⟨true, false, true⟩ "aaa/bbb/*" "aaa/bbb/.ccc"
#guard patMatchesB ⟨true, false, true⟩ "aaa/bbb/*" "aaa/bbb/c.c.c."
#guard patMatchesB ⟨true, false, true⟩ "aaa/bbb/.*" "aaa/bbb/.ccc"
#guard !patMatchesB ⟨true, false, true⟩ "aaa/?bbb" "aaa/.bbb"
#guard !patMatchesB ⟨true, false, true⟩ "aaa/[.]bbb" "aaa/.bbb"
#guard patMatchesB .new "**/*" ".bbb"
#guard !patMatchesB ⟨true, false, true⟩ "**/*" ".bbb"

-- Undocumented choices (see NOTES.md).
#guard !patMatchesB .new "a/**/" "a/b"            -- U4: the `/` after `**` is literal
#guard patMatchesB .new "a/**/" "a/b/"
#guard patMatchesB ⟨false, false, false⟩ "[0-Z]" "a"   -- U2: closure under case
#guard !patMatchesB ⟨false, false, false⟩ "[a-C]" "b"  -- U2: reversed range is empty
#guard patMatchesB ⟨true, true, false⟩ "**" "a/b"       -- U5: `**` ignores rls

end GlobSpec
