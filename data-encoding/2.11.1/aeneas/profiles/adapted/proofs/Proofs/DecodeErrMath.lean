/-
  Model lemmas (pure Lean, about SpecModel.lean) for unpadded decoding on arbitrary
  input: the digit view of `decodeRun`, and "decoding then encoding gives the input
  back" when the trailing bits are zero (core of M-DEC-CANON / M-DEC-SUCCESS, unpadded).
-/
import Proofs.DecodeMath

namespace DataEncodingProofs
open DataEncodingSpec

/-! ## List helpers -/

theorem spec_findIdx_eq {α : Type} (p : α → Bool) (l : List α) :
    DataEncodingSpec.findIdx? p l = l.findIdx? p := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [DataEncodingSpec.findIdx?, List.findIdx?_cons, ih]

theorem indexOf_some {l : List Nat} {c : Nat} :
    ∀ {v : Nat}, indexOf? l c = some v → ∃ hv : v < l.length, l[v] = c := by
  induction l with
  | nil => intro v h; simp [indexOf?] at h
  | cons x xs ih =>
    intro v h
    simp only [indexOf?] at h
    split at h
    · rename_i hx; simp only [Option.some.injEq] at h; subst h; exact ⟨by simp, by simp [hx]⟩
    · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨h1, h2⟩ := ih hw
      exact ⟨by simp; omega, by simpa using h2⟩

theorem indexOf_getD {l : List Nat} {c v : Nat} (h : indexOf? l c = some v) : l.getD v 0 = c := by
  obtain ⟨hv, he⟩ := indexOf_some h
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, he]

theorem chunks_flatten {α : Type} (n : Nat) (hn : 1 ≤ n) :
    ∀ G : List (List α), (∀ g ∈ G, g.length = n) → chunks n G.flatten = G := by
  intro G
  induction G with
  | nil => intro _; rfl
  | cons g G ih =>
    intro hG
    rw [List.flatten_cons, chunks_append n hn _ _ (hG g (by simp)), ih (fun g' hg' => hG g' (by simp [hg']))]

/-! ## Bits and group values -/

theorem bitsOf_true_one (v : Nat) : bitsOf true 1 v = [bitAt v 0] := by simp [bitsOf]
theorem bitsOf_false_one (v : Nat) : bitsOf false 1 v = [bitAt v 0] := by simp [bitsOf]

theorem groupValue_true_cons (a : Bool) (g : List Bool) :
    groupValue true (a :: g) = (if a then 1 else 0) * 2 ^ g.length + groupValue true g := by
  unfold groupValue
  simp only [ite_true, List.foldl_cons]
  rw [foldl_bits_acc]; simp

theorem groupValue_false_cons (a : Bool) (g : List Bool) :
    groupValue false (a :: g) = 2 * groupValue false g + (if a then 1 else 0) := by
  unfold groupValue; simp

theorem bits_groupValue (msb : Bool) :
    ∀ g : List Bool, bitsOf msb g.length (groupValue msb g) = g ∧ groupValue msb g < 2 ^ g.length := by
  intro g
  induction g with
  | nil => cases msb <;> simp [bitsOf, groupValue]
  | cons a g ih =>
    obtain ⟨ih1, ih2⟩ := ih
    cases msb with
    | true =>
      rw [groupValue_true_cons]
      have hP := Nat.two_pow_pos g.length
      generalize hG : groupValue true g = G at ih1 ih2
      have hdiv : ((if a then 1 else 0) * 2 ^ g.length + G) / 2 ^ g.length = (if a then 1 else 0) := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt ih2, Nat.zero_add]
      have hmod : ((if a then 1 else 0) * 2 ^ g.length + G) % 2 ^ g.length = G := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ih2]
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, bitsOf_true_add 1 g.length, hdiv,
          ← bitsOf_mod true g.length ((if a then 1 else 0) * 2 ^ g.length + G), hmod, ih1,
          bitsOf_true_one]
        cases a <;> simp [bitAt]
      · rw [List.length_cons, Nat.pow_succ]
        cases a <;> simp <;> omega
    | false =>
      rw [groupValue_false_cons]
      generalize hG : groupValue false g = G at ih1 ih2
      refine ⟨?_, ?_⟩
      · rw [List.length_cons, Nat.add_comm, bitsOf_false_add g.length 1, bitsOf_false_one]
        have h1 : (2 * G + (if a then 1 else 0)) / 2 ^ 1 = G := by cases a <;> simp <;> omega
        rw [h1, ih1]
        cases a <;> simp [bitAt] <;> omega
      · rw [List.length_cons, Nat.pow_succ]
        cases a <;> simp <;> omega

theorem groupValue_bitsOf (msb : Bool) (w x : Nat) : groupValue msb (bitsOf msb w x) = x % 2 ^ w := by
  cases msb
  · exact groupValue_false_bitsOf w x
  · exact groupValue_true_bitsOf w x

theorem bitsOf_any_false (msb : Bool) (w x : Nat) :
    (bitsOf msb w x).any id = false ↔ x % 2 ^ w = 0 := by
  constructor
  · intro h
    have hr : bitsOf msb w x = List.replicate w false := by
      rw [List.eq_replicate_iff]
      refine ⟨bitsOf_length _ _ _, ?_⟩
      intro c hc
      have := List.any_eq_false.mp h c hc
      simpa using this
    have := groupValue_bitsOf msb w x
    rw [hr, ← bitsOf_zero_val msb w, groupValue_bitsOf] at this
    simpa using this.symm
  · intro h
    rw [← bitsOf_mod, h, bitsOf_zero_val]
    simp

theorem byteStream_cons (msb : Bool) (a : Nat) (l : List Nat) :
    byteStream msb (a :: l) = bitsOf msb 8 a ++ byteStream msb l := by
  simp [byteStream]

theorem byteStream_length (msb : Bool) (l : List Nat) : (byteStream msb l).length = 8 * l.length := by
  induction l with
  | nil => simp [byteStream]
  | cons a l ih => rw [byteStream_cons, List.length_append, bitsOf_length, ih]; simp; omega

theorem byteStream_append (msb : Bool) (A B : List Nat) :
    byteStream msb (A ++ B) = byteStream msb A ++ byteStream msb B := by
  simp [byteStream]

/-- Bytes read back from a bit string of `8 k` bits. -/
theorem chunks8_bytes (msb : Bool) :
    ∀ (k : Nat) (B : List Bool), B.length = 8 * k →
      byteStream msb ((chunks 8 B).map (groupValue msb)) = B ∧
      ((chunks 8 B).map (groupValue msb)).length = k ∧
      ∀ y ∈ (chunks 8 B).map (groupValue msb), y < 256 := by
  intro k
  induction k with
  | zero =>
    intro B hB
    have : B = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chunks_nil, byteStream]
  | succ k ih =>
    intro B hB
    have h8 : (B.take 8).length = 8 := by simp; omega
    have hd : (B.drop 8).length = 8 * k := by simp; omega
    obtain ⟨i1, i2, i3⟩ := ih _ hd
    have hc : chunks 8 B = B.take 8 :: chunks 8 (B.drop 8) := by
      conv_lhs => rw [← List.take_append_drop 8 B]
      exact chunks_append 8 (by decide) _ _ h8
    obtain ⟨g1, g2⟩ := bits_groupValue msb (B.take 8)
    rw [h8] at g1 g2
    rw [hc, List.map_cons, byteStream_cons, g1, i1, List.take_append_drop]
    refine ⟨rfl, by simp [i2], ?_⟩
    intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · simpa using g2
    · exact i3 y hy

/-! ## Unpadded encoding is the whole-stream block encoding -/

theorem encodeBlock_eq (b : Nat) (msb : Bool) (alpha input : List Nat) :
    encodeBlock b msb alpha input =
      (chunks b (byteStream msb input ++ List.replicate
        (ceilDiv (8 * input.length) b * b - (byteStream msb input).length) false)).map
        (fun g => alpha.getD (groupValue msb g) 0) := rfl

theorem encodeBlock_append (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha A B : List Nat)
    (hA : A.length = encLen b) :
    encodeBlock b msb alpha (A ++ B) = encodeBlock b msb alpha A ++ encodeBlock b msb alpha B := by
  have hsz := block_sizes b hb1 hb2
  rw [encodeBlock_eq, encodeBlock_eq, encodeBlock_eq, byteStream_append]
  simp only [List.length_append, byteStream_length]
  have hc1 : ceilDiv (8 * (A.length + B.length)) b = ceilDiv (8 * B.length) b + decLen b := by
    rw [Nat.mul_add, hA, hsz.1, Nat.add_comm, ceilDiv_add_mul _ _ _ hb1]
  have hc2 : ceilDiv (8 * A.length) b = decLen b := by rw [hA, hsz.1, ceilDiv_mul _ _ hb1]
  rw [hc1, hc2, hA]
  have hr : (ceilDiv (8 * B.length) b + decLen b) * b - (8 * encLen b + 8 * B.length) =
      ceilDiv (8 * B.length) b * b - 8 * B.length := by
    rw [Nat.add_mul, Nat.mul_comm (decLen b) b, ← hsz.1]; omega
  have hr2 : decLen b * b - 8 * encLen b = 0 := by rw [Nat.mul_comm, hsz.1]; simp
  rw [hr, hr2, List.replicate_zero, List.append_nil, List.append_assoc,
    chunks_append_mul b hb1 (decLen b) _ _ (by rw [byteStream_length, hA, hsz.1]), List.map_append]

theorem encode_none_eq_block (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha : List Nat) :
    ∀ k (x : List Nat), x.length ≤ encLen b * (k + 1) →
      encode b msb alpha none x = encodeBlock b msb alpha x := by
  have hsz := block_sizes b hb1 hb2
  intro k
  induction k with
  | zero => intro x hx; exact encode_none_short b hb1 hb2 msb alpha x (by omega)
  | succ k ih =>
    intro x hx
    by_cases hs : x.length ≤ encLen b
    · exact encode_none_short b hb1 hb2 msb alpha x hs
    · have hA : (x.take (encLen b)).length = encLen b * 1 := by simp; omega
      rw [← List.take_append_drop (encLen b) x, encode_append_mul b hb1 hb2 msb alpha none 1 _ _ hA,
        encode_none_short b hb1 hb2 msb alpha _ (by simp),
        ih _ (by simp; rw [Nat.mul_succ] at hx; omega),
        encodeBlock_append b hb1 hb2 msb alpha _ _ (by simp; omega)]

theorem encode_none_eq_block' (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (alpha x : List Nat) :
    encode b msb alpha none x = encodeBlock b msb alpha x := by
  have hsz := block_sizes b hb1 hb2
  apply encode_none_eq_block b hb1 hb2 msb alpha x.length
  have : x.length ≤ encLen b * x.length := Nat.le_mul_of_pos_left _ (by omega)
  rw [Nat.mul_succ]; omega

/-! ## The digit view of unpadded decoding -/

/-- Bit stream of a list of `b`-bit digits. -/
def bitsD (b : Nat) (msb : Bool) (vs : List Nat) : List Bool := vs.flatMap (bitsOf msb b)

/-- Bytes decoded from a list of digits (the model's `decodeRun` output). -/
def bytesD (b : Nat) (msb : Bool) (vs : List Nat) : List Nat :=
  (chunks 8 ((bitsD b msb vs).take (8 * (vs.length * b / 8)))).map (groupValue msb)

/-- Trailing bits of a digit list (the bits after the last full byte). -/
def trailD (b : Nat) (msb : Bool) (vs : List Nat) : List Bool :=
  (bitsD b msb vs).drop (8 * (vs.length * b / 8))

/-- Model digit of a character (0 for non-symbols, as in `decodeRun`). -/
def mdig (symbols : List Nat) (c : Nat) : Nat := (indexOf? symbols c).getD 0

theorem bitsD_length (b : Nat) (msb : Bool) (vs : List Nat) : (bitsD b msb vs).length = vs.length * b := by
  induction vs with
  | nil => simp [bitsD]
  | cons v vs ih =>
    simp only [bitsD, List.flatMap_cons, List.length_append, bitsOf_length] at ih ⊢
    rw [ih]; simp [Nat.add_mul]; omega

theorem decodeRun_eq (b : Nat) (msb : Bool) (symbols : List Nat) (ctb : Bool) (s : List Nat) (off : Nat) :
    decodeRun b msb symbols ctb s off =
      match s.findIdx? (fun c => (indexOf? symbols c).isNone) with
      | some i => .err .symbol (off + i)
      | none =>
        if ctb && (trailD b msb (s.map (mdig symbols))).any id then .err .trailing (off + s.length - 1)
        else .ok (bytesD b msb (s.map (mdig symbols))) := by
  unfold decodeRun
  rw [spec_findIdx_eq]
  simp only [trailD, bytesD, bitsD, List.length_map]
  rfl

theorem ceil_valid (b L : Nat) (hb1 : 1 ≤ b) (hv : L * b % 8 < b) : ceilDiv (8 * (L * b / 8)) b = L := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (L * b) 8
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, Nat.one_mul]; omega

/-- Decoding then encoding: a digit list of valid unpadded length whose trailing bits are
zero is the encoding (under any alphabet, digit `v` read as `alpha[v]`) of its bytes. -/
theorem bytesD_encode (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (vs : List Nat)
    (hv : ∀ v ∈ vs, v < 2 ^ b) (hval : vs.length * b % 8 < b)
    (htr : (trailD b msb vs).any id = false) (alpha : List Nat) :
    encode b msb alpha none (bytesD b msb vs) = vs.map (fun v => alpha.getD v 0) ∧
      (bytesD b msb vs).length = vs.length * b / 8 ∧ ∀ y ∈ bytesD b msb vs, y < 256 := by
  have hbl := bitsD_length b msb vs
  set n := vs.length * b / 8 with hn
  have hn8 : 8 * n ≤ vs.length * b := by have := Nat.div_mul_le_self (vs.length * b) 8; omega
  have htl : ((bitsD b msb vs).take (8 * n)).length = 8 * n := by simp [hbl]; omega
  obtain ⟨c1, c2, c3⟩ := chunks8_bytes msb n _ htl
  refine ⟨?_, c2, c3⟩
  rw [encode_none_eq_block' b hb1 hb2 msb alpha, encodeBlock_eq]
  unfold bytesD
  rw [← hn, c1, htl, c2, ceil_valid b vs.length hb1 hval]
  have hdrop : (bitsD b msb vs).drop (8 * n) = List.replicate (vs.length * b - 8 * n) false := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp [hbl], ?_⟩
    intro c hc
    have := List.any_eq_false.mp htr c hc
    simpa using this
  rw [← hdrop, List.take_append_drop]
  unfold bitsD
  rw [List.flatMap_def, chunks_flatten b hb1 _ (by
    intro g hg; simp only [List.mem_map] at hg; obtain ⟨v, _, rfl⟩ := hg; exact bitsOf_length _ _ _)]
  rw [List.map_map]
  apply List.map_congr_left
  intro v hvm
  simp only [Function.comp, groupValue_bitsOf, Nat.mod_eq_of_lt (hv v hvm)]

/-- A digit list whose length is a multiple of `decLen b` has no trailing bits. -/
theorem trailD_full (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (vs : List Nat) (k : Nat)
    (hk : vs.length = decLen b * k) : trailD b msb vs = [] ∧ vs.length * b % 8 = 0 := by
  have hsz := block_sizes b hb1 hb2
  have h : vs.length * b = 8 * (encLen b * k) := by
    rw [hk, Nat.mul_comm, ← Nat.mul_assoc, ← hsz.1, Nat.mul_assoc]
  refine ⟨?_, by rw [h]; simp⟩
  unfold trailD
  rw [h, Nat.mul_div_cancel_left _ (by decide)]
  apply List.drop_eq_nil_of_le
  rw [bitsD_length, h]

/-- The trailing bits are the last `(L b) mod 8` bits of the last digit. -/
theorem trailD_snoc (b : Nat) (msb : Bool) (init : List Nat) (v : Nat)
    (hval : (init.length + 1) * b % 8 < b) :
    trailD b msb (init ++ [v]) =
      (if msb then bitsOf true ((init.length + 1) * b % 8) v
       else bitsOf false ((init.length + 1) * b % 8) (v / 2 ^ (b - (init.length + 1) * b % 8))) := by
  unfold trailD bitsD
  rw [List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_singleton]
  have h1 := Nat.div_add_mod ((init.length + 1) * b) 8
  generalize hr : (init.length + 1) * b % 8 = r at h1 hval ⊢
  have hfl : (init.flatMap (bitsOf msb b)).length = init.length * b := bitsD_length b msb init
  have h8 : 8 * ((init.length + 1) * b / 8) = (init.flatMap (bitsOf msb b)).length + (b - r) := by
    rw [hfl]
    have h2 : (init.length + 1) * b = init.length * b + b := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [h8, List.drop_length_add_append]
  cases msb with
  | true =>
    simp only [ite_true]
    have : bitsOf true b v = bitsOf true (b - r) (v / 2 ^ r) ++ bitsOf true r v := by
      rw [← bitsOf_true_add]; congr 1; omega
    rw [this, List.drop_left' (bitsOf_length _ _ _)]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have : bitsOf false b v = bitsOf false (b - r) v ++ bitsOf false r (v / 2 ^ (b - r)) := by
      rw [← bitsOf_false_add]; congr 1; omega
    rw [this, List.drop_left' (bitsOf_length _ _ _)]

theorem trailD_any_snoc (b : Nat) (msb : Bool) (init : List Nat) (v : Nat)
    (hval : (init.length + 1) * b % 8 < b) :
    (trailD b msb (init ++ [v])).any id = false ↔
      (if msb then v % 2 ^ ((init.length + 1) * b % 8) = 0
       else v / 2 ^ (b - (init.length + 1) * b % 8) % 2 ^ ((init.length + 1) * b % 8) = 0) := by
  rw [trailD_snoc b msb init v hval]
  cases msb <;> simp only [ite_true, Bool.false_eq_true, ite_false, bitsOf_any_false]

/-- For bit widths dividing 8 there are no trailing bits. -/
theorem trail_zero_of_dvd (b L : Nat) (hb : 8 % b = 0) (hval : L * b % 8 < b) : L * b % 8 = 0 := by
  have hd : b ∣ L * b % 8 := (Nat.dvd_mod_iff (Nat.dvd_of_mod_eq_zero hb)).mpr (Nat.dvd_mul_left b L)
  exact Nat.eq_zero_of_dvd_of_lt hd hval

end DataEncodingProofs
