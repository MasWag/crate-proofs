/-
  Pure arithmetic characterisation of the specification's block encoder.

  `encodeBlock_arith` rewrites `DataEncodingSpec.encodeBlock` (defined on bit lists in
  SpecModel.lean) as base-2^b digits of the block value that the Rust loop accumulates
  (`accVal`). This file depends only on SpecModel.lean and Lean core.
-/
import SpecModel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

namespace DataEncodingProofs
open DataEncodingSpec

/-! ## Bits -/

theorem bitAt_eq_testBit (x i : Nat) : bitAt x i = x.testBit i := by
  unfold bitAt
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ i % 2 = 1 <;> simp [h]

theorem bitsOf_length (msb : Bool) (w x : Nat) : (bitsOf msb w x).length = w := by
  unfold bitsOf; cases msb <;> simp

theorem bitsOf_true_def (w x : Nat) :
    bitsOf true w x = ((List.range w).map (bitAt x)).reverse := by simp [bitsOf]

theorem bitsOf_false_def (w x : Nat) :
    bitsOf false w x = (List.range w).map (bitAt x) := by simp [bitsOf]

theorem map_bitAt_shift (x m n : Nat) :
    (List.range n).map (fun i => bitAt x (m + i)) = (List.range n).map (bitAt (x / 2 ^ m)) := by
  apply List.map_congr_left; intro i _
  simp [bitAt_eq_testBit, Nat.testBit_div_two_pow, Nat.add_comm]

/-- MSB stream order: high part first. -/
theorem bitsOf_true_add (n m x : Nat) :
    bitsOf true (m + n) x = bitsOf true n (x / 2 ^ m) ++ bitsOf true m x := by
  simp only [bitsOf_true_def, List.range_add, List.map_append, List.map_map, List.reverse_append]
  congr 1
  rw [← map_bitAt_shift]; rfl

/-- LSB stream order: low part first. -/
theorem bitsOf_false_add (n m x : Nat) :
    bitsOf false (m + n) x = bitsOf false m x ++ bitsOf false n (x / 2 ^ m) := by
  simp only [bitsOf_false_def, List.range_add, List.map_append, List.map_map]
  congr 1
  rw [← map_bitAt_shift]; rfl

theorem bitsOf_mod (msb : Bool) (w x : Nat) : bitsOf msb w (x % 2 ^ w) = bitsOf msb w x := by
  have : (List.range w).map (bitAt (x % 2 ^ w)) = (List.range w).map (bitAt x) := by
    apply List.map_congr_left; intro i hi
    simp only [List.mem_range] at hi
    simp [bitAt_eq_testBit, Nat.testBit_mod_two_pow, hi]
  cases msb <;> simp [bitsOf, this]

theorem bitsOf_zero_val (msb : Bool) (w : Nat) : bitsOf msb w 0 = List.replicate w false := by
  have : bitAt 0 = fun _ => false := by funext i; simp [bitAt]
  have hm : List.map (fun _ => false) (List.range w) = List.replicate w false := by
    rw [List.eq_replicate_iff]; simp
  cases msb <;> simp [bitsOf, this, hm]

theorem bitsOf_mul_two_pow_low (msb : Bool) (z v : Nat) :
    bitsOf msb z (v * 2 ^ z) = List.replicate z false := by
  rw [← bitsOf_mod, Nat.mul_mod_left, bitsOf_zero_val]

/-! ## Group values -/

theorem foldl_bits_acc (l : List Bool) (a : Nat) :
    l.foldl (fun acc x => 2 * acc + (if x then 1 else 0)) a =
      a * 2 ^ l.length + l.foldl (fun acc x => 2 * acc + (if x then 1 else 0)) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (2 * 0 + _)]
    simp only [Nat.pow_succ]; ring

theorem foldr_bits_val (l : List Bool) :
    l.foldr (fun x acc => 2 * acc + (if x then 1 else 0)) 0 = l.foldr (fun x acc => 2 * acc + (if x then 1 else 0)) 0 := rfl

theorem groupValue_true_bitsOf (w x : Nat) : groupValue true (bitsOf true w x) = x % 2 ^ w := by
  induction w generalizing x with
  | zero => simp [groupValue, bitsOf, Nat.mod_one]
  | succ w ih =>
    have h := bitsOf_true_add 1 w x
    rw [h]
    unfold groupValue at ih ⊢
    simp only [if_true, List.foldl_append] at ih ⊢
    rw [foldl_bits_acc, ih, bitsOf_length]
    have h1 : List.foldl (fun acc x => 2 * acc + if x = true then 1 else 0) 0 (bitsOf true 1 (x / 2 ^ w))
        = x / 2 ^ w % 2 := by
      simp [bitsOf, bitAt]; split <;> omega
    rw [h1, Nat.pow_succ, Nat.mod_mul]
    ring

theorem groupValue_false_bitsOf (w x : Nat) : groupValue false (bitsOf false w x) = x % 2 ^ w := by
  induction w generalizing x with
  | zero => simp [groupValue, bitsOf, Nat.mod_one]
  | succ w ih =>
    have h := bitsOf_false_add w 1 x
    rw [Nat.add_comm] at h
    rw [h]
    unfold groupValue at ih ⊢
    simp only [Bool.false_eq_true, if_false, List.foldr_append] at ih ⊢
    rw [ih]
    simp [bitsOf, bitAt]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.mod_mul]
    split <;> omega

/-! ## Chunks -/

theorem chunksFuel_congr {α : Type} (n : Nat) (hn : 1 ≤ n) :
    ∀ (f g : Nat) (l : List α), l.length ≤ f → l.length ≤ g → chunksFuel n f l = chunksFuel n g l := by
  intro f
  induction f with
  | zero =>
    intro g l hf _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases g <;> rfl
  | succ f ih =>
    intro g l hf hg
    cases l with
    | nil => cases g <;> rfl
    | cons x xs =>
      cases g with
      | zero => simp at hg
      | succ g =>
        simp only [chunksFuel]
        congr 1
        apply ih <;> simp at hf hg ⊢ <;> omega

theorem chunks_append {α : Type} (n : Nat) (hn : 1 ≤ n) (A B : List α) (hA : A.length = n) :
    chunks n (A ++ B) = A :: chunks n B := by
  obtain ⟨a, A', rfl⟩ : ∃ a A', A = a :: A' := by
    cases A with
    | nil => simp at hA; omega
    | cons a A' => exact ⟨a, A', rfl⟩
  unfold chunks
  simp only [List.cons_append, List.length_cons]
  rw [chunksFuel]
  have h1 : (a :: (A' ++ B)).take n = a :: A' := by
    rw [← List.cons_append, ← hA]; simp
  have h2 : (a :: (A' ++ B)).drop n = B := by
    rw [← List.cons_append, ← hA]; simp
  rw [h1, h2]
  · congr 1
    apply chunksFuel_congr n hn <;> simp
  · simp

theorem chunks_nil {α : Type} (n : Nat) : chunks n ([] : List α) = [] := rfl

/-! ## Byte streams -/

def beVal (l : List Nat) : Nat := l.foldl (fun a x => 256 * a + x) 0
def leVal (l : List Nat) : Nat := l.foldr (fun x a => x + 256 * a) 0

theorem beVal_append (l : List Nat) (x : Nat) : beVal (l ++ [x]) = 256 * beVal l + x := by
  simp [beVal, List.foldl_append]

theorem foldl_be_acc (l : List Nat) (a : Nat) :
    l.foldl (fun a x => 256 * a + x) a = a * 2 ^ (8 * l.length) + beVal l := by
  induction l generalizing a with
  | nil => simp [beVal]
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, beVal]
    rw [ih, ih (256 * 0 + x)]
    simp only [beVal, Nat.mul_add, Nat.pow_add]
    ring

theorem beVal_cons (x : Nat) (l : List Nat) : beVal (x :: l) = x * 2 ^ (8 * l.length) + beVal l := by
  have := foldl_be_acc l x
  simp only [beVal, List.foldl_cons] at this ⊢
  simpa using this

theorem beVal_lt (l : List Nat) (h : ∀ x ∈ l, x < 256) : beVal l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [beVal]
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rw [beVal_cons]
    simp only [List.length_cons, Nat.mul_add, Nat.pow_add]
    have h8 : (2 : Nat) ^ (8 * 1) = 256 := by decide
    rw [h8]
    have h2 : x * 2 ^ (8 * l.length) + beVal l < (x + 1) * 2 ^ (8 * l.length) := by
      rw [Nat.add_mul]; omega
    have h3 : (x + 1) * 2 ^ (8 * l.length) ≤ 256 * 2 ^ (8 * l.length) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm (2 ^ (8 * l.length))]; omega

theorem leVal_lt (l : List Nat) (h : ∀ x ∈ l, x < 256) : leVal l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leVal]
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    simp only [leVal, List.foldr_cons] at this ⊢
    simp only [List.length_cons, Nat.mul_add, Nat.pow_add]
    have : (2 : Nat) ^ (8 * 1) = 256 := by decide
    rw [this]
    have h2 : 256 * (List.foldr (fun x a => x + 256 * a) 0 l + 1) ≤ 256 * 2 ^ (8 * l.length) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm (2 ^ (8 * l.length))]; omega

theorem byteStream_true (l : List Nat) (h : ∀ x ∈ l, x < 256) :
    byteStream true l = bitsOf true (8 * l.length) (beVal l) := by
  induction l with
  | nil => simp [byteStream, bitsOf]
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := beVal_lt l (fun y hy => h y (by simp [hy]))
    rw [show byteStream true (x :: l) = bitsOf true 8 x ++ byteStream true l by
      simp [byteStream]]
    rw [ih (fun y hy => h y (by simp [hy])), beVal_cons]
    have hlen : 8 * (x :: l).length = 8 * l.length + 8 := by simp; omega
    rw [hlen, bitsOf_true_add]
    congr 1
    · congr 1
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl]; simp
    · rw [← bitsOf_mod true (8 * l.length) (x * 2 ^ (8 * l.length) + beVal l),
        Nat.add_comm (x * 2 ^ (8 * l.length)), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

theorem byteStream_false (l : List Nat) (h : ∀ x ∈ l, x < 256) :
    byteStream false l = bitsOf false (8 * l.length) (leVal l) := by
  induction l with
  | nil => simp [byteStream, bitsOf]
  | cons x l ih =>
    have hx := h x (by simp)
    rw [show byteStream false (x :: l) = bitsOf false 8 x ++ byteStream false l by
      simp [byteStream]]
    rw [ih (fun y hy => h y (by simp [hy]))]
    have hlen : 8 * (x :: l).length = 8 + 8 * l.length := by simp; omega
    rw [hlen, bitsOf_false_add]
    simp only [leVal, List.foldr_cons]
    congr 1
    · rw [← bitsOf_mod false 8 (x + 256 * _), ← bitsOf_mod false 8 x]
      congr 1; rw [show (2:Nat) ^ 8 = 256 by decide]; omega
    · congr 1; rw [show (2:Nat) ^ 8 = 256 by decide]; omega

/-! ## Chunks of bit strings -/

theorem chunks_bitsOf_true (b : Nat) (hb : 1 ≤ b) (m v : Nat) :
    chunks b (bitsOf true (b * m) v) =
      (List.range m).map (fun j => bitsOf true b (v / 2 ^ (b * (m - 1 - j)))) := by
  induction m with
  | zero => simp [bitsOf, chunks_nil]
  | succ m ih =>
    rw [show b * (m + 1) = b * m + b by ring, bitsOf_true_add,
      chunks_append b hb _ _ (bitsOf_length _ _ _), ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [show m + 1 - 1 - (j + 1) = m - 1 - j by omega]

theorem chunks_bitsOf_false (b : Nat) (hb : 1 ≤ b) (m : Nat) : ∀ v : Nat,
    chunks b (bitsOf false (b * m) v) =
      (List.range m).map (fun j => bitsOf false b (v / 2 ^ (b * j))) := by
  induction m with
  | zero => intro v; simp [bitsOf, chunks_nil]
  | succ m ih =>
    intro v
    rw [show b * (m + 1) = b + b * m by ring, bitsOf_false_add,
      chunks_append b hb _ _ (bitsOf_length _ _ _), ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    congr 1
    apply List.map_congr_left; intro j _
    simp only [Function.comp, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    congr 3; simp only [Nat.succ_eq_add_one]; ring

/-! ## Block encoder, arithmetic form -/

theorem encLen_1 : encLen 1 = 1 := by decide
theorem decLen_1 : decLen 1 = 8 := by decide
theorem encLen_2 : encLen 2 = 1 := by decide
theorem decLen_2 : decLen 2 = 4 := by decide
theorem encLen_3 : encLen 3 = 3 := by decide
theorem decLen_3 : decLen 3 = 8 := by decide
theorem encLen_4 : encLen 4 = 1 := by decide
theorem decLen_4 : decLen 4 = 2 := by decide
theorem encLen_5 : encLen 5 = 5 := by decide
theorem decLen_5 : decLen 5 = 8 := by decide
theorem encLen_6 : encLen 6 = 3 := by decide
theorem decLen_6 : decLen 6 = 4 := by decide


/-- `order` of the release: position of item `i` among `n`, reversed for MSB-first. -/
def ordN (msb : Bool) (n i : Nat) : Nat := if msb then n - 1 - i else i

/-- Value accumulated by the Rust block loop for a block of at most `enc` bytes. -/
def accVal (msb : Bool) (enc : Nat) (blk : List Nat) : Nat :=
  if msb then beVal blk * 2 ^ (8 * (enc - blk.length)) else leVal blk

theorem block_sizes (b : Nat) (h1 : 1 ≤ b) (h2 : b ≤ 6) :
    8 * encLen b = b * decLen b ∧ 1 ≤ encLen b ∧ encLen b ≤ 5 := by
  interval_cases b <;> decide

theorem nsym_facts (b k : Nat) (h1 : 1 ≤ b) (h2 : b ≤ 6) (hk : k ≤ encLen b) :
    8 * k ≤ ceilDiv (8 * k) b * b ∧ ceilDiv (8 * k) b ≤ decLen b ∧
      ceilDiv (8 * k) b * b < 8 * k + b := by
  have := (block_sizes b h1 h2).2.2
  interval_cases b <;> (simp only [encLen_1, encLen_2, encLen_3, encLen_4, encLen_5, encLen_6] at hk; interval_cases k) <;> decide

theorem encodeBlock_arith (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha blk : List Nat)
    (hx : ∀ x ∈ blk, x < 256) (hk : blk.length ≤ encLen b) :
    encodeBlock b msb alpha blk =
      (List.range (ceilDiv (8 * blk.length) b)).map (fun j =>
        alpha.getD ((accVal msb (encLen b) blk / 2 ^ (b * ordN msb (decLen b) j)) % 2 ^ b) 0) := by
  obtain ⟨hs, _, _⟩ := block_sizes b hb1 hb2
  obtain ⟨hn1, hn2, _⟩ := nsym_facts b blk.length hb1 hb2 hk
  set k := blk.length with hkdef
  set nsym := ceilDiv (8 * k) b with hnsym
  unfold encodeBlock
  simp only
  rw [← hkdef, ← hnsym]
  cases msb with
  | true =>
    rw [byteStream_true blk hx, bitsOf_length, ← hkdef]
    set z := nsym * b - 8 * k with hz
    have hfill : bitsOf true (8 * k) (beVal blk) ++ List.replicate z false =
        bitsOf true (b * nsym) (beVal blk * 2 ^ z) := by
      rw [show b * nsym = z + 8 * k by rw [Nat.mul_comm]; omega, bitsOf_true_add,
        Nat.mul_div_cancel _ (Nat.two_pow_pos _), bitsOf_mul_two_pow_low]
    rw [hfill, chunks_bitsOf_true b hb1, List.map_map]
    apply List.map_congr_left; intro j hj
    simp only [List.mem_range] at hj
    simp only [Function.comp, groupValue_true_bitsOf, accVal, ordN, ite_true]
    congr 2
    -- beVal * 2^(8(enc-k)) = (beVal * 2^z) * 2^(b(dec - nsym))
    have he : 8 * (encLen b - k) = z + b * (decLen b - nsym) := by
      have e1 : b * nsym = z + 8 * k := by rw [Nat.mul_comm]; omega
      have e3 : b * (decLen b - nsym) = b * decLen b - b * nsym := Nat.mul_sub b _ _
      have e4 : b * nsym ≤ b * decLen b := Nat.mul_le_mul_left _ hn2
      omega
    have hd : b * (decLen b - 1 - j) = b * (decLen b - nsym) + b * (nsym - 1 - j) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [he, hd, Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (b * (decLen b - nsym))),
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
  | false =>
    rw [byteStream_false blk hx, bitsOf_length, ← hkdef]
    set z := nsym * b - 8 * k with hz
    have hlt := leVal_lt blk hx
    rw [← hkdef] at hlt
    have hfill : bitsOf false (8 * k) (leVal blk) ++ List.replicate z false =
        bitsOf false (b * nsym) (leVal blk) := by
      rw [show b * nsym = 8 * k + z by rw [Nat.mul_comm]; omega, bitsOf_false_add,
        Nat.div_eq_of_lt hlt, bitsOf_zero_val]
    rw [hfill, chunks_bitsOf_false b hb1, List.map_map]
    apply List.map_congr_left; intro j _
    simp [Function.comp, groupValue_false_bitsOf, accVal, ordN]

/-! ## Accumulation steps of the block loop -/

theorem leVal_append_single (A : List Nat) (y : Nat) :
    leVal (A ++ [y]) = leVal A + y * 2 ^ (8 * A.length) := by
  induction A with
  | nil => simp [leVal]
  | cons x A ih =>
    simp only [leVal, List.cons_append, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.mul_add, Nat.mul_add 8, Nat.pow_add]
    have : (2 : Nat) ^ (8 * 1) = 256 := by decide
    rw [this]; ring

theorem take_succ_eq (l : List Nat) (i : Nat) (h : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_succ, List.getElem?_eq_getElem h]; rfl

theorem accVal_step (msb : Bool) (enc : Nat) (l : List Nat) (hx : ∀ x ∈ l, x < 256)
    (i : Nat) (hi : i < l.length) (hl : l.length ≤ enc) :
    accVal msb enc (l.take i) ||| l[i] * 2 ^ (8 * ordN msb enc i) = accVal msb enc (l.take (i + 1)) := by
  have hy : l[i] < 256 := hx _ (List.getElem_mem hi)
  have hti : (l.take i).length = i := by simp; omega
  have htj : (l.take (i + 1)).length = i + 1 := by simp; omega
  rw [take_succ_eq l i hi]
  cases msb with
  | true =>
    simp only [accVal, ordN, ite_true, beVal_append, List.length_append, hti, List.length_singleton]
    have hs : 8 * (enc - i) = 8 * (enc - 1 - i) + 8 := by omega
    have hs' : 8 * (enc - (i + 1)) = 8 * (enc - 1 - i) := by omega
    rw [hs, hs', Nat.pow_add]
    set t := 8 * (enc - 1 - i)
    set B := beVal (List.take i l)
    rw [show B * (2 ^ t * 2 ^ 8) = (2 ^ 8 * B) * 2 ^ t by ring]
    rw [← Nat.shiftLeft_eq (2 ^ 8 * B) t, ← Nat.shiftLeft_eq l[i] t, ← Nat.shiftLeft_or_distrib,
      ← Nat.two_pow_add_eq_or_of_lt (show l[i] < 2 ^ 8 by simpa using hy) B, Nat.shiftLeft_eq]
  | false =>
    simp only [accVal, ordN, Bool.false_eq_true, ite_false, leVal_append_single, hti]
    have hL : leVal (l.take i) < 2 ^ (8 * i) := by
      have := leVal_lt (l.take i) (fun x hx' => hx x (List.mem_of_mem_take hx')); rwa [hti] at this
    rw [Nat.or_comm, Nat.mul_comm l[i], ← Nat.two_pow_add_eq_or_of_lt hL, Nat.add_comm]

theorem accVal_lt (msb : Bool) (enc : Nat) (l : List Nat) (hx : ∀ x ∈ l, x < 256)
    (hl : l.length ≤ enc) : accVal msb enc l < 2 ^ (8 * enc) := by
  cases msb with
  | true =>
    simp only [accVal, ite_true]
    have h := beVal_lt l hx
    have : 2 ^ (8 * enc) = 2 ^ (8 * l.length) * 2 ^ (8 * (enc - l.length)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
  | false =>
    simp only [accVal, Bool.false_eq_true, ite_false]
    exact Nat.lt_of_lt_of_le (leVal_lt l hx) (Nat.pow_le_pow_right (by decide) (by omega))

theorem accVal_nil (msb : Bool) (enc : Nat) : accVal msb enc [] = 0 := by
  cases msb <;> simp [accVal, beVal, leVal]

/-! ## Block decomposition of `encode` -/

theorem chunks_append_mul {α : Type} (n : Nat) (hn : 1 ≤ n) (i : Nat) :
    ∀ (A B : List α), A.length = n * i → chunks n (A ++ B) = chunks n A ++ chunks n B := by
  induction i with
  | zero => intro A B hA; simp at hA; subst hA; simp [chunks_nil]
  | succ i ih =>
    intro A B hA
    have h1 : (A.take n).length = n := by
      rw [List.length_take, hA]; apply Nat.min_eq_left; rw [Nat.mul_succ]; omega
    have h2 : (A.drop n).length = n * i := by rw [List.length_drop, hA, Nat.mul_succ]; omega
    rw [← List.take_append_drop n A, List.append_assoc, chunks_append n hn _ _ h1,
      chunks_append n hn _ _ h1, ih _ _ h2]
    rfl

theorem encode_append_mul (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (pad : Option Nat) (i : Nat) (A B : List Nat) (hA : A.length = encLen b * i) :
    encode b msb alpha pad (A ++ B) = encode b msb alpha pad A ++ encode b msb alpha pad B := by
  unfold encode
  rw [chunks_append_mul (encLen b) (block_sizes b hb1 hb2).2.1 i A B hA, List.flatMap_append]

theorem encode_nil (b : Nat) (msb : Bool) (alpha : List Nat) (pad : Option Nat) :
    encode b msb alpha pad [] = [] := rfl

theorem chunks_single {α : Type} (n : Nat) (l : List α) (h1 : l ≠ []) (h2 : l.length ≤ n) :
    chunks n l = [l] := by
  unfold chunks
  obtain ⟨x, xs, rfl⟩ : ∃ x xs, l = x :: xs := by
    cases l with
    | nil => exact absurd rfl h1
    | cons x xs => exact ⟨x, xs, rfl⟩
  simp only [List.length_cons]
  rw [chunksFuel]
  · simp only [List.take_of_length_le h2, List.drop_eq_nil_of_le h2]
    cases xs.length <;> rfl
  · simp

theorem encodeBlock_length (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha blk : List Nat)
    (hx : ∀ x ∈ blk, x < 256) (hk : blk.length ≤ encLen b) :
    (encodeBlock b msb alpha blk).length = ceilDiv (8 * blk.length) b := by
  rw [encodeBlock_arith b hb1 hb2 msb alpha blk hx hk]; simp

/-- Unpadded encoding of at most one block is `encodeBlock`. -/
theorem encode_none_short (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha l : List Nat)
    (hl : l.length ≤ encLen b) : encode b msb alpha none l = encodeBlock b msb alpha l := by
  by_cases h : l = []
  · subst h
    have : (b - 1) / b = 0 := Nat.div_eq_of_lt (by omega)
    simp [encode_nil, encodeBlock, ceilDiv, this, byteStream, chunks_nil]
  · unfold encode; rw [chunks_single _ _ h hl]; simp

/-- Padded encoding of at most one nonempty block. -/
theorem encode_some_short (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha l : List Nat)
    (p : Nat) (h : l ≠ []) (hl : l.length ≤ encLen b) (hx : ∀ x ∈ l, x < 256) :
    encode b msb alpha (some p) l = encodeBlock b msb alpha l ++
      List.replicate (decLen b - ceilDiv (8 * l.length) b) p := by
  unfold encode; rw [chunks_single _ _ h hl]; simp [encodeBlock_length b hb1 hb2 msb alpha l hx hl]

theorem ceilDiv_add_mul (x b k : Nat) (hb : 1 ≤ b) : ceilDiv (x + b * k) b = ceilDiv x b + k := by
  unfold ceilDiv
  rw [show x + b * k + b - 1 = (x + b - 1) + k * b by rw [Nat.mul_comm]; omega,
    Nat.add_mul_div_right _ _ (by omega)]

theorem ceilDiv_mul (b k : Nat) (hb : 1 ≤ b) : ceilDiv (b * k) b = k := by
  have := ceilDiv_add_mul 0 b k hb; simp [ceilDiv] at this ⊢
  rw [show b * k + b - 1 = (b - 1) + k * b by rw [Nat.mul_comm]; omega,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp

theorem encode_none_prefix_step (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha L : List Nat)
    (i : Nat) (h : encLen b * (i + 1) ≤ L.length) :
    encode b msb alpha none (L.take (encLen b * (i + 1))) =
      encode b msb alpha none (L.take (encLen b * i)) ++
        encodeBlock b msb alpha ((L.drop (encLen b * i)).take (encLen b)) := by
  have hi : encLen b * i ≤ L.length := le_trans (Nat.mul_le_mul_left _ (by omega)) h
  rw [show encLen b * (i + 1) = encLen b * i + encLen b by ring, List.take_add,
    encode_append_mul b hb1 hb2 msb alpha none i _ _ (by simp; omega),
    encode_none_short b hb1 hb2 msb alpha ((L.drop (encLen b * i)).take (encLen b)) (by simp)]

theorem encode_some_full (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat) (p : Nat)
    (i : Nat) : ∀ A : List Nat, A.length = encLen b * i → (∀ x ∈ A, x < 256) →
    encode b msb alpha (some p) A = encode b msb alpha none A := by
  have hsz := block_sizes b hb1 hb2
  induction i with
  | zero => intro A hA _; simp at hA; subst hA; rfl
  | succ i ih =>
    intro A hA hx
    have h1 : (A.take (encLen b)).length = encLen b := by
      rw [List.length_take, hA]; apply Nat.min_eq_left; rw [Nat.mul_succ]; omega
    have h2 : (A.drop (encLen b)).length = encLen b * i := by
      rw [List.length_drop, hA, Nat.mul_succ]; omega
    rw [← List.take_append_drop (encLen b) A,
      encode_append_mul b hb1 hb2 msb alpha (some p) 1 _ _ (by rw [h1]; ring),
      encode_append_mul b hb1 hb2 msb alpha none 1 _ _ (by rw [h1]; ring),
      ih _ h2 (fun x hx' => hx x (List.mem_of_mem_drop hx'))]
    congr 1
    have hne : A.take (encLen b) ≠ [] := by
      intro h; rw [h] at h1; simp at h1; omega
    have hx1 : ∀ x ∈ A.take (encLen b), x < 256 := fun x hx' => hx x (List.mem_of_mem_take hx')
    rw [encode_some_short b hb1 hb2 msb alpha _ p hne (by omega) hx1,
      encode_none_short b hb1 hb2 msb alpha _ (by omega), h1, hsz.1, ceilDiv_mul _ _ hb1]
    simp

/-- Padded encoding = unpadded encoding followed by the padding characters. -/
theorem encode_some_eq (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat) (p : Nat)
    (L : List Nat) (hx : ∀ x ∈ L, x < 256) :
    encode b msb alpha (some p) L = encode b msb alpha none L ++
      List.replicate (encodedLenPad b L.length - encodedLenBase b L.length) p := by
  have hsz := block_sizes b hb1 hb2
  set n := L.length / encLen b
  have hA : (L.take (encLen b * n)).length = encLen b * n := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.mul_div_le _ _)
  have hr : L.length - encLen b * n < encLen b := by
    have := Nat.mod_lt L.length (show encLen b > 0 by omega)
    rw [Nat.mod_eq_sub_mul_div] at this; exact this
  have hle : encLen b * n ≤ L.length := Nat.mul_div_le _ _
  rw [← List.take_append_drop (encLen b * n) L,
    encode_append_mul b hb1 hb2 msb alpha (some p) n _ _ hA,
    encode_append_mul b hb1 hb2 msb alpha none n _ _ hA,
    encode_some_full b hb1 hb2 msb alpha p n _ hA (fun x hx' => hx x (List.mem_of_mem_take hx')),
    List.append_assoc]
  congr 1
  rw [List.length_append, hA, List.length_drop]
  have hsplit : 8 * L.length = 8 * (L.length - encLen b * n) + b * (decLen b * n) := by
    rw [← Nat.mul_assoc, ← hsz.1, Nat.mul_assoc]; omega
  by_cases hd : L.drop (encLen b * n) = []
  · have h0 : L.length - encLen b * n = 0 := by
      have := congrArg List.length hd; simp at this; omega
    rw [hd, encode_nil, encode_nil]
    simp only [List.nil_append, encodedLenPad, encodedLenBase]
    rw [h0, Nat.add_zero]
    have : 8 * (encLen b * n) = b * (decLen b * n) := by rw [← Nat.mul_assoc, hsz.1, Nat.mul_assoc]
    rw [this, ceilDiv_mul _ _ hb1, show encLen b * n = 0 + encLen b * n by omega,
      ceilDiv_add_mul _ _ _ (by omega)]
    simp [ceilDiv]; rw [Nat.div_eq_of_lt (by omega)]; simp; ring_nf; simp
  · have hxd : ∀ x ∈ L.drop (encLen b * n), x < 256 := fun x hx' => hx x (List.mem_of_mem_drop hx')
    have hpos : 0 < L.length - encLen b * n := by
      rcases Nat.eq_zero_or_pos (L.length - encLen b * n) with h | h
      · exfalso; apply hd; apply List.eq_nil_of_length_eq_zero; simp; omega
      · exact h
    rw [encode_some_short b hb1 hb2 msb alpha _ p hd (by simp; omega) hxd,
      encode_none_short b hb1 hb2 msb alpha _ (by simp; omega)]
    congr 2
    simp only [List.length_drop, encodedLenPad, encodedLenBase]
    have e1 : ceilDiv (encLen b * n + (L.length - encLen b * n)) (encLen b) = n + 1 := by
      rw [Nat.add_comm, show encLen b * n = encLen b * n by rfl, ceilDiv_add_mul _ _ _ (by omega)]
      unfold ceilDiv
      have h1 : (L.length - encLen b * n + encLen b - 1) / encLen b = 1 :=
        Nat.div_eq_of_lt_le (by omega) (by omega)
      omega
    rw [show 8 * (encLen b * n + (L.length - encLen b * n)) = 8 * (L.length - encLen b * n) + b * (decLen b * n) by
      rw [Nat.mul_add, Nat.add_comm, ← Nat.mul_assoc, ← Nat.mul_assoc, hsz.1, Nat.mul_assoc]]
    rw [e1, ceilDiv_add_mul _ _ _ hb1]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n]; omega

theorem encode_none_length (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (L : List Nat) (hx : ∀ x ∈ L, x < 256) :
    (encode b msb alpha none L).length = encodedLenBase b L.length := by
  have hsz := block_sizes b hb1 hb2
  set n := L.length / encLen b
  have hA : (L.take (encLen b * n)).length = encLen b * n := by
    rw [List.length_take]; exact Nat.min_eq_left (Nat.mul_div_le _ _)
  have hr : L.length - encLen b * n < encLen b := by
    have := Nat.mod_lt L.length (show encLen b > 0 by omega)
    rw [Nat.mod_eq_sub_mul_div] at this; exact this
  have hle : encLen b * n ≤ L.length := Nat.mul_div_le _ _
  have hfull : ∀ i, ∀ A : List Nat, A.length = encLen b * i → (∀ x ∈ A, x < 256) →
      (encode b msb alpha none A).length = decLen b * i := by
    intro i
    induction i with
    | zero => intro A hA _; simp at hA; subst hA; rfl
    | succ i ih =>
      intro A hA hx'
      have h1 : (A.take (encLen b)).length = encLen b := by
        rw [List.length_take, hA]; apply Nat.min_eq_left; rw [Nat.mul_succ]; omega
      have h2 : (A.drop (encLen b)).length = encLen b * i := by
        rw [List.length_drop, hA, Nat.mul_succ]; omega
      rw [← List.take_append_drop (encLen b) A,
        encode_append_mul b hb1 hb2 msb alpha none 1 _ _ (by rw [h1]; ring), List.length_append,
        ih _ h2 (fun x hx'' => hx' x (List.mem_of_mem_drop hx'')),
        encode_none_short b hb1 hb2 msb alpha _ (by omega),
        encodeBlock_length b hb1 hb2 msb alpha _ (fun x hx'' => hx' x (List.mem_of_mem_take hx''))
          (by omega), h1, hsz.1, ceilDiv_mul _ _ hb1]
      ring
  rw [← List.take_append_drop (encLen b * n) L,
    encode_append_mul b hb1 hb2 msb alpha none n _ _ hA, List.length_append,
    hfull n _ hA (fun x hx' => hx x (List.mem_of_mem_take hx')),
    encode_none_short b hb1 hb2 msb alpha _ (by simp; omega),
    encodeBlock_length b hb1 hb2 msb alpha _ (fun x hx' => hx x (List.mem_of_mem_drop hx'))
      (by simp; omega)]
  simp only [List.length_append, hA, List.length_drop, encodedLenBase]
  rw [show encLen b * n + (L.length - encLen b * n) = L.length by omega]
  have hsplit : 8 * L.length = 8 * (L.length - encLen b * n) + b * (decLen b * n) := by
    rw [← Nat.mul_assoc, ← hsz.1, Nat.mul_assoc]; omega
  rw [hsplit, ceilDiv_add_mul _ _ _ hb1]; omega

theorem encode_some_length (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat)
    (p : Nat) (L : List Nat) (hx : ∀ x ∈ L, x < 256) :
    encodedLenBase b L.length ≤ encodedLenPad b L.length ∧
    (encode b msb alpha (some p) L).length = encodedLenPad b L.length := by
  have hsz := block_sizes b hb1 hb2
  set n := L.length / encLen b
  have hr : L.length - encLen b * n < encLen b := by
    have := Nat.mod_lt L.length (show encLen b > 0 by omega)
    rw [Nat.mod_eq_sub_mul_div] at this; exact this
  have hle : encLen b * n ≤ L.length := Nat.mul_div_le _ _
  have hsplit : 8 * L.length = 8 * (L.length - encLen b * n) + b * (decLen b * n) := by
    rw [← Nat.mul_assoc, ← hsz.1, Nat.mul_assoc]; omega
  have hbase : encodedLenBase b L.length = ceilDiv (8 * (L.length - encLen b * n)) b + decLen b * n := by
    unfold encodedLenBase; rw [hsplit, ceilDiv_add_mul _ _ _ hb1]
  have hrb := nsym_facts b (L.length - encLen b * n) hb1 hb2 (by omega)
  have hpad : encodedLenPad b L.length =
      (if L.length - encLen b * n = 0 then 0 else decLen b) + decLen b * n := by
    unfold encodedLenPad
    rw [show L.length = (L.length - encLen b * n) + encLen b * n by omega, ceilDiv_add_mul _ _ _ (by omega)]
    rw [show L.length - encLen b * n + encLen b * n - encLen b * n = L.length - encLen b * n by omega]
    split
    · rename_i h; rw [h]; simp [ceilDiv]; rw [Nat.div_eq_of_lt (by omega)]; ring
    · have h1 : ceilDiv (L.length - encLen b * n) (encLen b) = 1 := by
        unfold ceilDiv; exact Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [h1]; ring
  have hle2 : encodedLenBase b L.length ≤ encodedLenPad b L.length := by
    rw [hbase, hpad]
    split
    · rename_i h; rw [h]
      have : ceilDiv (8 * 0) b = 0 := by
        unfold ceilDiv; exact Nat.div_eq_of_lt (by omega)
      rw [this]
    · omega
  refine ⟨hle2, ?_⟩
  rw [encode_some_eq b hb1 hb2 msb alpha p L hx, List.length_append,
    encode_none_length b hb1 hb2 msb alpha L hx, List.length_replicate]
  omega

end DataEncodingProofs
