import Std

namespace OidSpec

/-- Minimal positive number of base-128 digits, including one digit for zero. -/
def Width (arc width : Nat) : Prop :=
  0 < width ∧ arc < 128 ^ width ∧ (width = 1 ∨ 128 ^ (width - 1) ≤ arc)

/-- Big-endian digit with its continuation bit, for a position below width. -/
def octet (arc pos width : Nat) : Nat :=
  (arc / 128 ^ (width - 1 - pos)) % 128 + (if pos + 1 = width then 0 else 128)

def packRoot (first second : Nat) : Nat := 40 * first + second

def foldDigit (acc byte : Nat) : Nat := 128 * acc + byte % 128

/-- One canonical ASN.1 subidentifier, including its final octet. -/
def Subidentifier (value : Nat) (bytes : List Nat) : Prop :=
  Width value bytes.length ∧ bytes = (List.range bytes.length).map
    (fun pos => octet value pos bytes.length)

/-- Mathematical grammar of absolute object identifiers. -/
def ValidArcs : List Nat → Prop
  | first :: second :: _ => first ≤ 2 ∧ (first = 2 ∨ second < 40)
  | _ => False

/-- const-oid's single-octet root and u32 tail. -/
def CrateArcs : List Nat → Prop
  | first :: second :: tail => first ≤ 2 ∧ second < 40 ∧ ∀ n ∈ tail, n < 2 ^ 32
  | _ => False

/-- Both lists have the same length and their corresponding entries satisfy the relation. -/
def Related (r : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => r x y ∧ Related r xs ys
  | _, _ => False

/-- DER value octets, excluding the tag and length. -/
def DER (arcs bytes : List Nat) : Prop :=
  match arcs with
  | first :: second :: tail =>
    ValidArcs arcs ∧ ∃ pieces : List (List Nat),
      Related Subidentifier (packRoot first second :: tail) pieces ∧
      bytes = pieces.flatten
  | _ => False

/-- The decimal syntax used by the release accepts leading zeros. -/
def DecimalArc (digits : List Nat) (arc : Nat) : Prop :=
  digits ≠ [] ∧ (∀ b ∈ digits, 48 ≤ b ∧ b ≤ 57) ∧
    digits.foldl (fun n b => 10 * n + (b - 48)) 0 = arc

def Dotted (arcs text : List Nat) : Prop :=
  ∃ fields : List (List Nat), Related DecimalArc fields arcs ∧
    text = (fields.intersperse [46]).flatten

/-- Exact storage, including the release's one-byte owned length field. -/
def FitsOwned (capacity : Nat) (bytes : List Nat) : Prop :=
  bytes.length ≤ capacity ∧ bytes.length < 256

/-- Release iterator semantics allow leading zero groups in a tail arc. -/
def AcceptedTail (value : Nat) (bytes : List Nat) : Prop :=
  ∃ leading last, bytes = leading ++ [last] ∧
    (∀ b ∈ leading, 128 ≤ b ∧ b < 256) ∧ last < 128 ∧
    bytes.foldl foldDigit 0 = value ∧ value < 2 ^ 32

/-- Byte strings admitted by the release iterator, observed through decoded arcs. -/
def AcceptedBytes (arcs bytes : List Nat) : Prop :=
  match arcs, bytes with
  | first :: second :: tail, root :: body =>
    first ≤ 2 ∧ second < 40 ∧ root = packRoot first second ∧
      ∃ pieces : List (List Nat), Related AcceptedTail tail pieces ∧ body = pieces.flatten
  | _, _ => False

/-- Successful default-capacity dotted construction, at the specification level. -/
def DottedResult (text bytes : List Nat) : Prop :=
  ∃ arcs, Dotted arcs text ∧ CrateArcs arcs ∧ DER arcs bytes ∧ FitsOwned 39 bytes

private theorem foldPrefix (arc width count : Nat) (fits : arc < 128 ^ width)
    (within : count ≤ width) :
    ((List.range count).map (fun pos => octet arc pos width)).foldl foldDigit 0 =
      arc / 128 ^ (width - count) := by
  induction count with
  | zero => simp [Nat.div_eq_of_lt fits]
  | succ k ih =>
    have hk : k ≤ width := by omega
    have hdiff : width - k = (width - (k + 1)) + 1 := by omega
    have hexp : width - 1 - k = width - (k + 1) := by omega
    rw [List.range_succ, List.map_append, List.foldl_append, ih hk]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    unfold foldDigit octet
    rw [hdiff, Nat.pow_succ, ← Nat.div_div_eq_div_mul, hexp]
    split <;> simp [Nat.div_add_mod]

/-- Decoding all base-128 digits of the mathematical encoding recovers its arc. -/
theorem subidentifier_fold {arc : Nat} {bytes : List Nat}
    (h : Subidentifier arc bytes) : bytes.foldl foldDigit 0 = arc := by
  obtain ⟨hw, hbytes⟩ := h
  have hp := foldPrefix arc bytes.length bytes.length hw.2.1 (Nat.le_refl _)
  rw [← hbytes] at hp
  simpa using hp

/-- All canonical encodings of representable tail arcs meet the release iterator grammar. -/
theorem subidentifier_accepted {arc : Nat} {bytes : List Nat}
    (h : Subidentifier arc bytes) (bound : arc < 2 ^ 32) : AcceptedTail arc bytes := by
  obtain ⟨hw, heq⟩ := h
  cases hn : bytes.length with
  | zero => have := hw.1; omega
  | succ k =>
    rw [hn, List.range_succ, List.map_append] at heq
    refine ⟨_, _, heq, ?_, ?_, subidentifier_fold ⟨hw, by simpa [hn, List.range_succ] using heq⟩, bound⟩
    · intro b hb
      obtain ⟨pos, hp, rfl⟩ := List.mem_map.mp hb
      have := List.mem_range.mp hp
      simp only [octet, ite_eq_right (show pos + 1 ≠ k + 1 by omega)]
      omega
    · simp [octet]
      omega

/-- The minimal positive width is unique even when the value is zero. -/
theorem width_unique {arc m n : Nat} (hm : Width arc m) (hn : Width arc n) : m = n := by
  have leWidth : ∀ {i j}, Width arc i → Width arc j → i ≤ j := by
    intro i j hi hj
    by_cases hle : i ≤ j
    · exact hle
    have hlt : j < i := by omega
    have hmin := hi.1
    rcases hi.2.2 with hone | hlow
    · have := hj.1; omega
    · have := Nat.pow_le_pow_right (n := 128) (by decide) (show j ≤ i - 1 by omega)
      have := hj.2.1; omega
  exact Nat.le_antisymm (leWidth hm hn) (leWidth hn hm)

private theorem related_snoc {r : α → β → Prop} {xs : List α} {ys : List β}
    (h : Related r xs ys) {x y} (hxy : r x y) :
    Related r (xs ++ [x]) (ys ++ [y]) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [Related]
  | cons a as ih =>
    cases ys with
    | nil => cases h
    | cons b bs => exact ⟨h.1, ih h.2⟩

/-- Appending a canonical subidentifier appends exactly one arc to the DER value. -/
theorem der_append {arcs bytes suffix : List Nat} {arc : Nat}
    (h : DER arcs bytes) (hs : Subidentifier arc suffix) :
    DER (arcs ++ [arc]) (bytes ++ suffix) := by
  cases arcs with
  | nil => cases h
  | cons first rest =>
    cases rest with
    | nil => cases h
    | cons second tail =>
      obtain ⟨hroot, pieces, hpieces, rfl⟩ := h
      exact ⟨hroot, pieces ++ [suffix], related_snoc hpieces hs, by simp⟩

end OidSpec
