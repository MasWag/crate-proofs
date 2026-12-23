import Std

/-! Byte-level specification independent of Rust types and Aeneas. -/
namespace Codec

def safe (b : Nat) : Bool :=
  decide ((48 ≤ b ∧ b ≤ 57) ∨ (65 ≤ b ∧ b ≤ 90) ∨ (97 ≤ b ∧ b ≤ 122) ∨
          b = 45 ∨ b = 46 ∨ b = 95 ∨ b = 126)

def hex (d : Nat) : Nat := if d ≤ 9 then 48 + d else 55 + d

def encodeByte (b : Nat) : List Nat :=
  if safe b then [b] else [37, hex (b / 16), hex (b % 16)]

def encode (xs : List Nat) := xs.flatMap encodeByte

def encodeBorrow (xs : List Nat) := xs.all safe

def unhex (b : Nat) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48)
  else if 65 ≤ b ∧ b ≤ 70 then some (b - 55)
  else if 97 ≤ b ∧ b ≤ 102 then some (b - 87)
  else none

/-- Consume only a well-formed escape as a group. Otherwise copy one byte. -/
def decode : List Nat → List Nat
  | [] => []
  | [b] => [b]
  | [a, b] => [a, b]
  | c :: a :: b :: xs =>
    if c = 37 then
      match unhex a, unhex b with
      | some x, some y => (16 * x + y) :: decode xs
      | _, _ => 37 :: decode (a :: b :: xs)
    else c :: decode (a :: b :: xs)

def decodeBorrow (xs : List Nat) := !(xs.contains 37)

theorem decode_cons (b : Nat) (xs : List Nat) (h : b ≠ 37) :
    decode (b :: xs) = b :: decode xs := by
  match xs with
  | [] | [_] => rfl
  | _ :: _ :: _ => rw [decode, ite_eq_right h]

theorem decode_pct (a b : Nat) (xs : List Nat) :
    decode (37 :: a :: b :: xs) =
      match unhex a, unhex b with
      | some x, some y => (16 * x + y) :: decode xs
      | _, _ => 37 :: decode (a :: b :: xs) := by
  rw [decode, ite_eq_left rfl]

theorem decode_length (xs : List Nat) : (decode xs).length ≤ xs.length := by
  match xs with
  | [] | [_] | [_, _] => exact Nat.le_refl _
  | c :: a :: b :: ys =>
    have h := decode_length (a :: b :: ys)
    have k := decode_length ys
    rw [decode]
    split
    · split <;> simp only [List.length_cons] at * <;> omega
    · exact Nat.succ_le_succ h

theorem encode_length (xs : List Nat) : (encode xs).length ≤ 3 * xs.length := by
  induction xs with
  | nil => simp [encode]
  | cons b xs ih =>
    change (encodeByte b ++ encode xs).length ≤ 3 * (b :: xs).length
    unfold encodeByte
    split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

theorem unhex_hex (d : Nat) (h : d < 16) : unhex (hex d) = some d := by
  unfold hex unhex
  repeat' split
  all_goals first | omega | congr 1 <;> omega

theorem encode_ascii (xs : List Nat) (h : ∀ b ∈ xs, b < 256) :
    ∀ b ∈ encode xs, b < 128 := by
  intro c hc
  obtain ⟨b, hb, hc⟩ := List.mem_flatMap.mp hc
  specialize h b hb
  simp only [encodeByte, safe, decide_eq_true_eq] at hc
  split at hc
  · simp at hc
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, hex] at hc
    split at hc <;> split at hc <;> omega

theorem decode_encode (xs : List Nat) (h : ∀ b ∈ xs, b < 256) :
    decode (encode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    have hb := h b (by simp)
    specialize ih (fun c hc => h c (by simp [hc]))
    change decode (encodeByte b ++ encode xs) = b :: xs
    unfold encodeByte
    split
    · rename_i hs
      have hn : b ≠ 37 := by intro e; subst b; contradiction
      simp only [List.cons_append, List.nil_append, decode_cons b _ hn, ih]
    · simp only [List.cons_append, List.nil_append]
      rw [decode_pct, unhex_hex _ (by omega), unhex_hex _ (by omega), ih]
      simp [Nat.div_add_mod]

theorem encode_of_borrow (xs : List Nat) (h : encodeBorrow xs = true) :
    encode xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp only [encodeBorrow, List.all_cons, Bool.and_eq_true] at h
    change encodeByte b ++ encode xs = b :: xs
    rw [ih h.2]
    simp [encodeByte, h.1]

theorem decode_of_borrow (xs : List Nat) (h : decodeBorrow xs = true) :
    decode xs = xs := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    simp [decodeBorrow] at h
    rw [decode_cons b xs (Ne.symm h.1), ih (by simpa [decodeBorrow] using h.2)]

/-- If the second digit is invalid the first is necessarily literal on retry.
This also justifies the release decoder's two-byte recovery rule. -/
theorem decode_bad_second (a b x : Nat) (xs : List Nat)
    (ha : unhex a = some x) (hb : unhex b = none) :
    decode (37 :: a :: b :: xs) = 37 :: a :: decode (b :: xs) := by
  have hn : a ≠ 37 := by intro e; subst a; contradiction
  rw [decode_pct, ha, hb, decode_cons a _ hn]

end Codec
