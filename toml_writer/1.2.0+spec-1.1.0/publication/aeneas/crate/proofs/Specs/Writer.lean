/-! Observations on formatting choices. Independent of the extracted representation. -/
namespace WriterSpec

inductive Base where
  | decimal | hexUpper | hexLower | octal | binary
  deriving DecidableEq, Repr

/-- The ordering observation is needed only for nondecimal formats. -/
def chooseInteger {α : Type} (base : Base) (value : α) (negative : Bool) : Option (α × Base) :=
  if base = .decimal ∨ negative = false then some (value, base) else none

inductive Style where
  | bare | basic | literal | mlBasic | mlLiteral
  deriving DecidableEq, Repr

def bare (b : Nat) : Bool :=
  decide (65 ≤ b ∧ b ≤ 90 ∨ 97 ≤ b ∧ b ≤ 122 ∨ 48 ≤ b ∧ b ≤ 57 ∨ b = 45 ∨ b = 95)

def bareKey (bs : List Nat) : Bool := !bs.isEmpty && bs.all bare

def subsetByte (b : Nat) : Bool :=
  bare b || b == 46 || b == 47 || b == 32 || b == 58

def keyControl (b : Nat) : Bool := decide ((b ≤ 31 ∨ b = 127) ∧ b ≠ 9)

def valueControl (b : Nat) : Bool := keyControl b && b != 10

def keyDefault (unquoted single double codes escape : Bool) : Style :=
  if unquoted then .bare
  else if !(codes || escape || double) then .basic
  else if !(codes || single) then .literal
  else .basic

def valueDefault (single double : Nat) (codes escape newline : Bool) : Style :=
  if !(codes || escape || decide (0 < double) || newline) then .basic
  else if !(codes || decide (0 < single) || newline) then .literal
  else if !(codes || escape || decide (2 < double)) then .mlBasic
  else if !(codes || decide (2 < single)) then .mlLiteral
  else if newline then .mlBasic else .basic

structure KeyInfo where
  unquoted : Bool
  single : Bool
  double : Bool
  codes : Bool
  escape : Bool
  deriving Repr

structure ValueInfo where
  subset : Bool
  single : Nat
  double : Nat
  codes : Bool
  escape : Bool
  newline : Bool
  deriving Repr

structure ValueScan where
  info : ValueInfo
  prevSingle : Nat
  prevDouble : Nat
  deriving Repr

def keyInit (bs : List Nat) : KeyInfo := ⟨!bs.isEmpty, false, false, false, false⟩

def keyStep (k : KeyInfo) (b : Nat) : KeyInfo :=
  ⟨k.unquoted && bare b, k.single || b == 39, k.double || b == 34,
   k.codes || keyControl b, k.escape || b == 92⟩

def valueInit : ValueScan := ⟨⟨true, 0, 0, false, false, false⟩, 0, 0⟩

def nextRun (prev : Nat) (same : Bool) : Nat := if same then min 255 (prev + 1) else 0

def valueStep (v : ValueScan) (b : Nat) : ValueScan :=
  let s := nextRun v.prevSingle (b == 39)
  let d := nextRun v.prevDouble (b == 34)
  ⟨⟨v.info.subset && subsetByte b, max v.info.single s, max v.info.double d,
    v.info.codes || valueControl b, v.info.escape || b == 92, v.info.newline || b == 10⟩, s, d⟩

def keyInfo (bs : List Nat) : KeyInfo :=
  ⟨bareKey bs, bs.any (· == 39), bs.any (· == 34), bs.any keyControl, bs.any (· == 92)⟩

/-- Length of the final run, independent of machine counter width. -/
def trailing (q : Nat) (bs : List Nat) : Nat :=
  (bs.reverse.takeWhile (· == q)).length

/-- Every run ends at the end of a prefix. -/
def longest (q : Nat) (bs : List Nat) : Nat :=
  (List.range (bs.length + 1)).foldl (fun m i => max m (trailing q (bs.take i))) 0

def valueInfo (bs : List Nat) : ValueInfo :=
  ⟨bs.all subsetByte, min 255 (longest 39 bs), min 255 (longest 34 bs),
   bs.any valueControl, bs.any (· == 92), bs.any (· == 10)⟩

inductive Escape where
  | plain | unicode | quote | backspace | tab | newline | formFeed | carriageReturn | backslash
  deriving DecidableEq, Repr

def shortEscapeBytes : Escape → Option (List Nat)
  | .quote => some [92, 34]
  | .backspace => some [92, 98]
  | .tab => some [92, 116]
  | .newline => some [92, 110]
  | .formFeed => some [92, 102]
  | .carriageReturn => some [92, 114]
  | .backslash => some [92, 92]
  | .plain | .unicode => none

/-- For basic strings, run includes the current quote since the last break or escape. -/
def escapeByte (b run : Nat) (ml : Bool) : Escape :=
  if b = 34 ∧ (ml = false ∨ 2 < run) then .quote
  else if b = 8 then .backspace
  else if b = 9 then .tab
  else if b = 10 then (if ml then .plain else .newline)
  else if b = 12 then .formFeed
  else if b = 13 then .carriageReturn
  else if b = 92 then .backslash
  else if b ≤ 31 ∨ b = 127 then .unicode else .plain

/-- Length of the plain prefix and first required escape, or plain at end. -/
def scanChunk (bs : List Nat) (ml : Bool) (prev : Nat) : Nat × Escape :=
  match bs with
  | [] => (0, .plain)
  | b :: rest =>
    let run := nextRun prev (b == 34)
    let e := escapeByte b run ml
    if e = .plain then
      let r := scanChunk rest ml run
      (r.1 + 1, r.2)
    else (0, e)

private theorem foldSnoc {α : Type} (step : α → Nat → α) (f : List Nat → α)
    (h : ∀ xs b, f (xs ++ [b]) = step (f xs) b) (bs xs : List Nat) :
    bs.foldl step (f xs) = f (xs ++ bs) := by
  induction bs generalizing xs with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, ← h, ih]
    simp

theorem keyFold (bs : List Nat) : bs.foldl keyStep (keyInit bs) = keyInfo bs := by
  let f := fun xs : List Nat =>
    { keyInfo xs with unquoted := !bs.isEmpty && xs.all bare }
  have h : ∀ xs b, f (xs ++ [b]) = keyStep (f xs) b := by
    intro xs b
    simp [f, keyInfo, keyStep, Bool.and_assoc]
  simpa [f, keyInfo, keyInit, bareKey] using foldSnoc keyStep f h bs []

private theorem longestSnoc (q b : Nat) (bs : List Nat) :
    longest q (bs ++ [b]) = max (longest q bs) (trailing q (bs ++ [b])) := by
  have hm : ((List.range (bs.length + 1)).map fun i => trailing q ((bs ++ [b]).take i)) =
      ((List.range (bs.length + 1)).map fun i => trailing q (bs.take i)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.take_append_of_le_length (Nat.le_of_lt_succ (List.mem_range.mp hi))]
  unfold longest
  rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append,
    List.foldl_cons, List.foldl_nil, ← List.foldl_map (g := max) (f := fun i => trailing q ((bs ++ [b]).take i)), hm,
    List.foldl_map, List.take_of_length_le (by simp)]

private theorem trailingSnoc (q b : Nat) (bs : List Nat) :
    min 255 (trailing q (bs ++ [b])) = nextRun (min 255 (trailing q bs)) (b == q) := by
  by_cases h : b = q
  · simp [trailing, nextRun, h]
    omega
  · simp [trailing, nextRun, h]

theorem valueFold (bs : List Nat) : (bs.foldl valueStep valueInit).info = valueInfo bs := by
  let f := fun xs : List Nat =>
    ValueScan.mk (valueInfo xs) (min 255 (trailing 39 xs)) (min 255 (trailing 34 xs))
  have h : ∀ xs b, f (xs ++ [b]) = valueStep (f xs) b := by
    intro xs b
    have hd : ∀ n m : Nat, min 255 (max n m) = max (min 255 n) (min 255 m) := by
      intros
      omega
    simp [f, valueInfo, valueStep, longestSnoc, hd, trailingSnoc]
  have init : valueInit = f [] := by rfl
  rw [init, foldSnoc valueStep f h, List.nil_append]

/-- Classify the byte at index i by looking back at the input prefix. -/
def escapeAt (pre bs : List Nat) (ml : Bool) (i : Nat) : Escape :=
  match bs[i]? with
  | none => .plain
  | some b => escapeByte b (trailing 34 (pre ++ bs.take (i + 1))) ml

def maximalFrom (pre bs : List Nat) (ml : Bool) (r : Nat × Escape) : Prop :=
  r.1 ≤ bs.length ∧ (∀ i < r.1, escapeAt pre bs ml i = .plain) ∧
  r.2 = escapeAt pre bs ml r.1 ∧ (r.2 = .plain ↔ r.1 = bs.length)

def maximalChunk (bs : List Nat) (ml : Bool) (r : Nat × Escape) : Prop :=
  maximalFrom [] bs ml r

private theorem escapeAt_succ (pre bs : List Nat) (ml : Bool) (i b : Nat) :
    escapeAt pre (b :: bs) ml (i + 1) = escapeAt (pre ++ [b]) bs ml i := by
  simp [escapeAt]

private theorem escapeAt_zero (pre bs : List Nat) (ml : Bool) (b : Nat) :
    escapeAt pre (b :: bs) ml 0 =
      escapeByte b (nextRun (min 255 (trailing 34 pre)) (b == 34)) ml := by
  simp only [escapeAt, List.getElem?_cons_zero, List.take_succ_cons, List.take_zero]
  have ht := trailingSnoc 34 b pre
  rw [← ht]
  simp only [escapeByte, show 2 < min 255 (trailing 34 (pre ++ [b])) ↔
    2 < trailing 34 (pre ++ [b]) by omega]

private theorem scanChunk_from (pre bs : List Nat) (ml : Bool) :
    maximalFrom pre bs ml (scanChunk bs ml (min 255 (trailing 34 pre))) := by
  induction bs generalizing pre with
  | nil => simp [maximalFrom, scanChunk, escapeAt]
  | cons b bs ih =>
    have ht := trailingSnoc 34 b pre
    specialize ih (pre ++ [b])
    rw [ht] at ih
    rw [scanChunk]
    dsimp only
    split
    · rename_i h
      obtain ⟨hlen, hpre, he, hend⟩ := ih
      refine ⟨Nat.succ_le_succ hlen, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => rw [escapeAt_zero, h]
        | succ i => rw [escapeAt_succ, hpre i (Nat.lt_of_succ_lt_succ hi)]
      · exact he.trans (escapeAt_succ _ _ _ _ _).symm
      · simpa only [List.length_cons, Nat.succ.injEq] using hend
    · rename_i h
      simp [maximalFrom, escapeAt_zero, h]

theorem scanChunk_maximal (bs : List Nat) (ml : Bool) :
    maximalChunk bs ml (scanChunk bs ml 0) :=
  scanChunk_from [] bs ml

private theorem subset_safe (b : Nat) (h : subsetByte b = true) :
    (b == 39) = false ∧ (b == 34) = false ∧ keyControl b = false ∧
    (b == 92) = false ∧ (b == 10) = false := by
  simp [subsetByte, bare, keyControl] at *
  omega

/-- The release can skip its second key scan on nonempty bare keys. -/
theorem bareFastPath (bs : List Nat) (h : bareKey bs = true) :
    keyInfo bs = ⟨true, false, false, false, false⟩ := by
  have hb : bs.all bare = true := (Bool.and_eq_true_iff.mp h).2
  have hi : keyInit bs = ⟨true, false, false, false, false⟩ := by
    simp [keyInit, (Bool.and_eq_true_iff.mp h).1]
  rw [← keyFold, hi]
  clear h hi
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp hb
    obtain ⟨h1, h2, h3, h4, _⟩ := subset_safe b (by simp [subsetByte, hh])
    simpa [keyStep, hh, h1, h2, h3, h4] using ih ht

/-- All other metrics are neutral when every byte lies in the release subset. -/
theorem subsetFastPath (bs : List Nat) (h : bs.all subsetByte = true) :
    valueInfo bs = ⟨true, 0, 0, false, false, false⟩ := by
  rw [← valueFold]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h2, h3, h4, h5⟩ := subset_safe b hh
    simpa [valueInit, valueStep, nextRun, valueControl, hh, h1, h2, h3, h4, h5] using ih ht

end WriterSpec
