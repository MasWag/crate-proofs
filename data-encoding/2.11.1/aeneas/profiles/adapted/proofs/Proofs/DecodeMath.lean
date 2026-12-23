/-
  Arithmetic facts for the decoding direction: base-2^w digit expansions and the
  inverse of the block encoder's digit extraction. Depends only on EncodeMath.
-/
import EncodeMath

namespace DataEncodingProofs
open DataEncodingSpec

/-- Little-endian base-2^w value (first element least significant). -/
def leW (w : Nat) (l : List Nat) : Nat := l.foldr (fun x a => x + 2 ^ w * a) 0
/-- Big-endian base-2^w value (first element most significant). -/
def beW (w : Nat) (l : List Nat) : Nat := l.foldl (fun a x => 2 ^ w * a + x) 0

theorem leW_cons (w x : Nat) (l : List Nat) : leW w (x :: l) = x + 2 ^ w * leW w l := rfl

theorem beW_eq_leW_reverse (w : Nat) (l : List Nat) : beW w l = leW w l.reverse := by
  unfold beW leW; rw [List.foldr_reverse]; congr; funext a x; omega

theorem leW_append_single (w : Nat) (A : List Nat) (y : Nat) :
    leW w (A ++ [y]) = leW w A + y * 2 ^ (w * A.length) := by
  induction A with
  | nil => simp [leW]
  | cons x A ih =>
    simp only [List.cons_append, leW_cons, ih, List.length_cons, Nat.mul_add, Nat.mul_one,
      Nat.pow_add]
    ring

theorem beW_append_single (w : Nat) (A : List Nat) (y : Nat) :
    beW w (A ++ [y]) = 2 ^ w * beW w A + y := by
  simp [beW, List.foldl_append]

theorem leW_lt (w : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ w) : leW w l < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp [leW]
  | cons x l ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rw [leW_cons, List.length_cons, Nat.mul_add, Nat.mul_one, Nat.pow_add]
    have h2 : 2 ^ w * (leW w l + 1) ≤ 2 ^ w * 2 ^ (w * l.length) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_comm (2 ^ (w * l.length))]; rw [Nat.mul_add] at h2; omega

theorem beW_lt (w : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ w) : beW w l < 2 ^ (w * l.length) := by
  rw [beW_eq_leW_reverse]
  have := leW_lt w l.reverse (fun x hx => h x (List.mem_reverse.mp hx))
  simpa using this

/-- D1: digit `j` of a little-endian value. -/
theorem leW_digit (w : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ w) :
    ∀ j (hj : j < l.length), leW w l / 2 ^ (w * j) % 2 ^ w = l[j] := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons x l ih =>
    intro j hj
    have hx := h x (by simp)
    cases j with
    | zero =>
      simp only [leW_cons, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    | succ j =>
      simp only [leW_cons, List.getElem_cons_succ]
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * j)), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, Nat.zero_add]
      exact ih (fun y hy => h y (by simp [hy])) j (by simp at hj; omega)

/-- D2: digit `j` (from the most significant end) of a big-endian value. -/
theorem beW_digit (w : Nat) (l : List Nat) (h : ∀ x ∈ l, x < 2 ^ w) (j : Nat) (hj : j < l.length) :
    beW w l / 2 ^ (w * (l.length - 1 - j)) % 2 ^ w = l[j] := by
  rw [beW_eq_leW_reverse, leW_digit w l.reverse (fun x hx => h x (List.mem_reverse.mp hx))
    (l.length - 1 - j) (by simp; omega)]
  rw [List.getElem_reverse]; congr 1; omega

/-- E1: a value below 2^(w m) is the little-endian value of its first `m` digits. -/
theorem leW_digits (w : Nat) (m : Nat) : ∀ V, V < 2 ^ (w * m) →
    leW w ((List.range m).map (fun j => V / 2 ^ (w * j) % 2 ^ w)) = V := by
  induction m with
  | zero => intro V hV; simp at hV; simp [leW, hV]
  | succ m ih =>
    intro V hV
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, leW_cons]
    have hV' : V / 2 ^ w < 2 ^ (w * m) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      rw [Nat.mul_succ] at hV; omega
    have := ih (V / 2 ^ w) hV'
    have heq : ((fun j => V / 2 ^ (w * j) % 2 ^ w) ∘ Nat.succ) =
        (fun j => V / 2 ^ w / 2 ^ (w * j) % 2 ^ w) := by
      funext j; simp only [Function.comp, Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_succ]
      congr 3; ring
    rw [heq, this]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    exact Nat.mod_add_div V (2 ^ w)

theorem range_map_reverse {α : Type} (m : Nat) (f : Nat → α) :
    ((List.range m).map f).reverse = (List.range m).map (fun j => f (m - 1 - j)) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]

/-- E2: big-endian version of E1. -/
theorem beW_digits (w m V : Nat) (hV : V < 2 ^ (w * m)) :
    beW w ((List.range m).map (fun j => V / 2 ^ (w * (m - 1 - j)) % 2 ^ w)) = V := by
  rw [beW_eq_leW_reverse, range_map_reverse]
  have hm : (List.range m).map (fun j => V / 2 ^ (w * (m - 1 - (m - 1 - j))) % 2 ^ w) =
      (List.range m).map (fun j => V / 2 ^ (w * j) % 2 ^ w) := by
    apply List.map_congr_left; intro j hj; simp only [List.mem_range] at hj
    rw [show m - 1 - (m - 1 - j) = j by omega]
  rw [hm, leW_digits w m V hV]

theorem beVal_eq_beW (l : List Nat) : beVal l = beW 8 l := by
  unfold beVal beW; rfl

theorem leVal_eq_leW (l : List Nat) : leVal l = leW 8 l := by
  unfold leVal leW; rfl

/-- Accumulated value of a list of `w`-bit digits as the decode loop builds it. -/
def accW (msb : Bool) (w n : Nat) (l : List Nat) : Nat :=
  if msb then beW w l * 2 ^ (w * (n - l.length)) else leW w l

theorem accW_nil (msb : Bool) (w n : Nat) : accW msb w n [] = 0 := by
  cases msb <;> simp [accW, beW, leW]

theorem accW_step (msb : Bool) (w n : Nat) (l : List Nat) (hx : ∀ x ∈ l, x < 2 ^ w)
    (i : Nat) (hi : i < l.length) (hl : l.length ≤ n) :
    accW msb w n (l.take i) ||| l[i] * 2 ^ (w * ordN msb n i) = accW msb w n (l.take (i + 1)) := by
  have hy : l[i] < 2 ^ w := hx _ (List.getElem_mem hi)
  have hti : (l.take i).length = i := by simp; omega
  rw [take_succ_eq l i hi]
  cases msb with
  | true =>
    simp only [accW, ordN, ite_true, beW_append_single, List.length_append, hti, List.length_singleton]
    have hs : w * (n - i) = w * (n - 1 - i) + w := by
      rw [← Nat.mul_succ]; congr 1; omega
    have hs' : w * (n - (i + 1)) = w * (n - 1 - i) := by congr 1; omega
    rw [hs, hs', Nat.pow_add]
    set t := w * (n - 1 - i)
    set B := beW w (List.take i l)
    rw [show B * (2 ^ t * 2 ^ w) = (2 ^ w * B) * 2 ^ t by ring]
    rw [← Nat.shiftLeft_eq (2 ^ w * B) t, ← Nat.shiftLeft_eq l[i] t, ← Nat.shiftLeft_or_distrib,
      ← Nat.two_pow_add_eq_or_of_lt hy B, Nat.shiftLeft_eq]
  | false =>
    simp only [accW, ordN, Bool.false_eq_true, ite_false, leW_append_single, hti]
    have hL : leW w (l.take i) < 2 ^ (w * i) := by
      have := leW_lt w (l.take i) (fun x hx' => hx x (List.mem_of_mem_take hx')); rwa [hti] at this
    rw [Nat.or_comm, Nat.mul_comm l[i], ← Nat.two_pow_add_eq_or_of_lt hL, Nat.add_comm]

theorem accW_lt (msb : Bool) (w n : Nat) (l : List Nat) (hx : ∀ x ∈ l, x < 2 ^ w)
    (hl : l.length ≤ n) : accW msb w n l < 2 ^ (w * n) := by
  cases msb with
  | true =>
    simp only [accW, ite_true]
    have h := beW_lt w l hx
    have : 2 ^ (w * n) = 2 ^ (w * l.length) * 2 ^ (w * (n - l.length)) := by
      rw [← Nat.pow_add]; congr 1; rw [← Nat.mul_add]; congr 1; omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
  | false =>
    simp only [accW, Bool.false_eq_true, ite_false]
    exact Nat.lt_of_lt_of_le (leW_lt w l hx) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hl))

/-- Digits produced by the block encoder (`encodeBlock_arith`) for block value `A`. -/
def blockDigits (b : Nat) (msb : Bool) (A m : Nat) : List Nat :=
  (List.range m).map (fun j => A / 2 ^ (b * ordN msb (decLen b) j) % 2 ^ b)

/-- The decode loop rebuilds the block value from the encoder's digits, and the
block value's bytes are the block. -/
theorem decodeBlock_arith (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (blk : List Nat)
    (hx : ∀ x ∈ blk, x < 256) (hk : blk.length ≤ encLen b) :
    accW msb b (decLen b) (blockDigits b msb (accVal msb (encLen b) blk) (ceilDiv (8 * blk.length) b)) =
        accVal msb (encLen b) blk ∧
    ∀ j (hj : j < blk.length),
      accVal msb (encLen b) blk / 2 ^ (8 * ordN msb (encLen b) j) % 256 = blk[j] := by
  obtain ⟨hs, _, _⟩ := block_sizes b hb1 hb2
  obtain ⟨hn1, hn2, _⟩ := nsym_facts b blk.length hb1 hb2 hk
  set k := blk.length with hkdef
  set m := ceilDiv (8 * k) b with hm
  have h256 : (256 : Nat) = 2 ^ 8 := by decide
  cases msb with
  | true =>
    set z := m * b - 8 * k with hz
    have hBE := beVal_lt blk hx
    have he : 8 * (encLen b - k) = z + b * (decLen b - m) := by
      have e1 : b * m = z + 8 * k := by rw [Nat.mul_comm]; omega
      have e3 : b * (decLen b - m) = b * decLen b - b * m := Nat.mul_sub b _ _
      have e4 : b * m ≤ b * decLen b := Nat.mul_le_mul_left _ hn2
      omega
    have hA : accVal true (encLen b) blk = (beVal blk * 2 ^ z) * 2 ^ (b * (decLen b - m)) := by
      simp only [accVal, ite_true]; rw [he, Nat.pow_add, Nat.mul_assoc]
    have hV : beVal blk * 2 ^ z < 2 ^ (b * m) := by
      rw [show b * m = 8 * k + z by rw [Nat.mul_comm]; omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right hBE (Nat.two_pow_pos _)
    have hdig : blockDigits b true (accVal true (encLen b) blk) m =
        (List.range m).map (fun j => (beVal blk * 2 ^ z) / 2 ^ (b * (m - 1 - j)) % 2 ^ b) := by
      unfold blockDigits
      apply List.map_congr_left; intro j hj; simp only [List.mem_range] at hj
      simp only [ordN, ite_true]
      have hd : b * (decLen b - 1 - j) = b * (decLen b - m) + b * (m - 1 - j) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [hA, hd, Nat.pow_add, Nat.mul_comm (2 ^ (b * (decLen b - m))),
        Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
    constructor
    · rw [hdig]
      simp only [accW, ite_true, List.length_map, List.length_range]
      rw [beW_digits b m _ hV, hA]
    · intro j hj
      simp only [accVal, ordN, ite_true]
      have hsh : 8 * (encLen b - 1 - j) = 8 * (encLen b - k) + 8 * (k - 1 - j) := by
        rw [← Nat.mul_add]; congr 1; omega
      rw [hsh, Nat.pow_add, Nat.mul_comm (2 ^ (8 * (encLen b - k))),
        Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _), h256, beVal_eq_beW]
      exact beW_digit 8 blk (fun x hx' => by have := hx x hx'; omega) j hj
  | false =>
    have hLE := leVal_lt blk hx
    have hV : leVal blk < 2 ^ (b * m) :=
      Nat.lt_of_lt_of_le hLE (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_comm b]; exact hn1))
    constructor
    · simp only [accW, Bool.false_eq_true, ite_false, blockDigits, accVal, ordN]
      exact leW_digits b m _ hV
    · intro j hj
      simp only [accVal, ordN, Bool.false_eq_true, ite_false]
      rw [h256, leVal_eq_leW]
      exact leW_digit 8 blk (fun x hx' => by have := hx x hx'; omega) j hj

/-- Dropping `i` full blocks of input drops `i` full blocks of unpadded output. -/
theorem encode_none_drop (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha x : List Nat)
    (hx : ∀ y ∈ x, y < 256) (i : Nat) (hi : encLen b * i ≤ x.length) :
    (encode b msb alpha none x).drop (decLen b * i) = encode b msb alpha none (x.drop (encLen b * i)) := by
  have hsz := block_sizes b hb1 hb2
  have hA : (x.take (encLen b * i)).length = encLen b * i := by simp; omega
  conv_lhs => rw [← List.take_append_drop (encLen b * i) x]
  rw [encode_append_mul b hb1 hb2 msb alpha none i _ _ hA]
  have hl : (encode b msb alpha none (x.take (encLen b * i))).length = decLen b * i := by
    rw [encode_none_length b hb1 hb2 msb alpha _ (fun y hy => hx y (List.mem_of_mem_take hy)), hA,
      encodedLenBase, ← Nat.mul_assoc, hsz.1, Nat.mul_assoc, ceilDiv_mul _ _ hb1]
  rw [← hl, List.drop_left]

/-- The first block of output is the block encoding of the first input block. -/
theorem encode_none_take_block (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha y : List Nat)
    (hx : ∀ z ∈ y, z < 256) (hy : encLen b ≤ y.length) :
    (encode b msb alpha none y).take (decLen b) = encodeBlock b msb alpha (y.take (encLen b)) := by
  have hsz := block_sizes b hb1 hb2
  have hA : (y.take (encLen b)).length = encLen b * 1 := by simp; omega
  conv_lhs => rw [← List.take_append_drop (encLen b) y]
  rw [encode_append_mul b hb1 hb2 msb alpha none 1 _ _ hA,
    encode_none_short b hb1 hb2 msb alpha _ (by simp)]
  have hl : (encodeBlock b msb alpha (y.take (encLen b))).length = decLen b := by
    rw [encodeBlock_length b hb1 hb2 msb alpha _ (fun z hz => hx z (List.mem_of_mem_take hz)) (by simp),
      hA, Nat.mul_one, hsz.1, ceilDiv_mul _ _ hb1]
  rw [← hl, List.take_left]

/-- Trailing bits of the last digit of a partial block are zero. `z` is the number of
padding bits; MSB-first they are the low `z` bits of the digit, LSB-first the high ones. -/
theorem trail_digit (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (blk : List Nat)
    (hx : ∀ x ∈ blk, x < 256) (hk0 : 0 < blk.length) (hk : blk.length ≤ encLen b) :
    ceilDiv (8 * blk.length) b * b - 8 * blk.length < b ∧ 1 ≤ ceilDiv (8 * blk.length) b ∧
    (if msb then (accVal msb (encLen b) blk / 2 ^ (b * ordN msb (decLen b) (ceilDiv (8 * blk.length) b - 1))
        % 2 ^ b) % 2 ^ (ceilDiv (8 * blk.length) b * b - 8 * blk.length) = 0
     else accVal msb (encLen b) blk / 2 ^ (b * ordN msb (decLen b) (ceilDiv (8 * blk.length) b - 1))
        % 2 ^ b < 2 ^ (b - (ceilDiv (8 * blk.length) b * b - 8 * blk.length))) := by
  obtain ⟨hs, _, _⟩ := block_sizes b hb1 hb2
  obtain ⟨hn1, hn2, hn3⟩ := nsym_facts b blk.length hb1 hb2 hk
  set m := ceilDiv (8 * blk.length) b with hm
  set z := m * b - 8 * blk.length with hz
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso; have : m * b = 0 := by rw [h]; simp
      omega
    · exact h
  refine ⟨by omega, hm1, ?_⟩
  cases msb with
  | true =>
    simp only [ite_true]
    have he : 8 * (encLen b - blk.length) = z + b * (decLen b - m) := by
      have e1 : b * m = z + 8 * blk.length := by rw [Nat.mul_comm]; omega
      have e3 : b * (decLen b - m) = b * decLen b - b * m := Nat.mul_sub b _ _
      have e4 : b * m ≤ b * decLen b := Nat.mul_le_mul_left _ hn2
      omega
    have hd : b * ordN true (decLen b) (m - 1) = b * (decLen b - m) := by
      simp only [ordN, ite_true]; congr 1; omega
    simp only [accVal, ite_true]
    rw [hd, he, Nat.pow_add, ← Nat.mul_assoc, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.mul_mod_left]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    simp only [accVal, ordN, Bool.false_eq_true, ite_false]
    have hLE := leVal_lt blk hx
    have h8 : 8 * blk.length = b * (m - 1) + (b - z) := by
      have : b * (m - 1) = b * m - b := by rw [Nat.mul_sub, Nat.mul_one]
      have : b ≤ b * m := Nat.le_mul_of_pos_right _ hm1
      rw [Nat.mul_comm b m] at *; omega
    have hq : leVal blk / 2 ^ (b * (m - 1)) < 2 ^ (b - z) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.add_comm, ← h8]; exact hLE
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hq

theorem and_mask_low (d z : Nat) (h : d % 2 ^ z = 0) : d &&& (2 ^ z - 1) = 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod, h]

theorem and_mask_high (d s y : Nat) (h : d < 2 ^ s) : d &&& (y <<< s) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft]
  by_cases hi : s ≤ i
  · have : d.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))
    simp [this]
  · simp [hi]

/-- Bit length of unpadded encoder output: `b * L = 8 * |x| + z` with `z < b`, where `z`
is the number of zero bits filling the final symbol. -/
theorem unpadded_bits (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (len : Nat) :
    b * encodedLenBase b len = 8 * len +
        (ceilDiv (8 * (len - encLen b * (len / encLen b))) b * b - 8 * (len - encLen b * (len / encLen b))) ∧
      ceilDiv (8 * (len - encLen b * (len / encLen b))) b * b - 8 * (len - encLen b * (len / encLen b)) < b ∧
      encodedLenBase b len = decLen b * (len / encLen b) + ceilDiv (8 * (len - encLen b * (len / encLen b))) b ∧
      len - encLen b * (len / encLen b) < encLen b ∧ encLen b * (len / encLen b) ≤ len := by
  have hsz := block_sizes b hb1 hb2
  have hr : len - encLen b * (len / encLen b) < encLen b := by
    have := Nat.mod_lt len (show encLen b > 0 by omega)
    rw [Nat.mod_eq_sub_mul_div] at this; exact this
  obtain ⟨hn1, _, hn3⟩ := nsym_facts b (len - encLen b * (len / encLen b)) hb1 hb2 (by omega)
  set n := len / encLen b with hn
  set r := len - encLen b * n with hrdef
  set m := ceilDiv (8 * r) b with hm
  have hen : encLen b * n ≤ len := Nat.mul_div_le _ _
  have hsplit : 8 * len = 8 * r + b * (decLen b * n) := by
    rw [← Nat.mul_assoc, ← hsz.1, Nat.mul_assoc]; omega
  have hL : encodedLenBase b len = decLen b * n + m := by
    unfold encodedLenBase; rw [hsplit, ceilDiv_add_mul _ _ _ hb1]; omega
  refine ⟨?_, by omega, hL, hr, hen⟩
  rw [hL, Nat.mul_add, Nat.mul_comm b m]
  omega

theorem encode_none_last (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha x : List Nat)
    (hx : ∀ y ∈ x, y < 256)
    (hr0 : 0 < x.length - encLen b * (x.length / encLen b)) :
    (encode b msb alpha none x)[encodedLenBase b x.length - 1]? =
      some (alpha.getD (accVal msb (encLen b) (x.drop (encLen b * (x.length / encLen b))) /
        2 ^ (b * ordN msb (decLen b)
          (ceilDiv (8 * (x.drop (encLen b * (x.length / encLen b))).length) b - 1)) % 2 ^ b) 0) := by
  have hsz := block_sizes b hb1 hb2
  obtain ⟨_, _, hL, hr, hen⟩ := unpadded_bits b hb1 hb2 x.length
  have hbl0 : (x.drop (encLen b * (x.length / encLen b))).length =
      x.length - encLen b * (x.length / encLen b) := by simp
  have hxb : ∀ y ∈ x.drop (encLen b * (x.length / encLen b)), y < 256 :=
    fun y hy => hx y (List.mem_of_mem_drop hy)
  obtain ⟨_, hm1, _⟩ := trail_digit b hb1 hb2 msb _ hxb (by omega) (by omega)
  rw [hbl0] at hm1 ⊢
  set n := x.length / encLen b
  set r := x.length - encLen b * n
  set blk := x.drop (encLen b * n) with hblk
  set m := ceilDiv (8 * r) b with hm
  have hA : (x.take (encLen b * n)).length = encLen b * n := by simp; omega
  have hfirst : (encode b msb alpha none (x.take (encLen b * n))).length = decLen b * n := by
    rw [encode_none_length b hb1 hb2 msb alpha _ (fun y hy => hx y (List.mem_of_mem_take hy)), hA,
      encodedLenBase, ← Nat.mul_assoc, hsz.1, Nat.mul_assoc, ceilDiv_mul _ _ hb1]
  have hblkl : blk.length = r := by simp [blk, r]
  have hsplitx : encode b msb alpha none x =
      encode b msb alpha none (x.take (encLen b * n)) ++ encodeBlock b msb alpha blk := by
    conv_lhs => rw [← List.take_append_drop (encLen b * n) x]
    rw [encode_append_mul b hb1 hb2 msb alpha none n _ _ hA,
      encode_none_short b hb1 hb2 msb alpha blk (by omega)]
  rw [hsplitx, encodeBlock_arith b hb1 hb2 msb alpha blk hxb (by omega), hL, hblkl]
  rw [List.getElem?_append_right (by rw [hfirst]; omega), hfirst]
  rw [show decLen b * n + m - 1 - decLen b * n = m - 1 by omega]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  rfl

end DataEncodingProofs
