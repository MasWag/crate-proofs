import Stage2Proofs.PartialSpec

namespace CrcSliceWide

variable {N : Nat}

def shift (refin : Bool) (x : BitVec N) : BitVec N :=
  if refin then x >>> 8 else x <<< 8

def headByte (refin : Bool) (x : BitVec N) : BitVec 8 :=
  if refin then x.setWidth 8 else (x >>> (N - 8)).setWidth 8

def inject (N : Nat) (refin : Bool) (b : BitVec 8) : BitVec N :=
  if refin then b.setWidth N else CrcCanonicalWide.encodeByte N b

def advance (refin : Bool) (p : BitVec N) (x : BitVec N) : BitVec N :=
  crc.polynomialRun p refin 8 x

def run (refin : Bool) (p : BitVec N) (s : BitVec N) (bs : List (BitVec 8)) :=
  bs.foldl (fun r b => advance refin p (r ^^^ inject N refin b)) s

def lanes (refin : Bool) (p : BitVec N) : BitVec N → List (BitVec 8) → BitVec N
  | _, [] => 0
  | s, b :: bs =>
    lanes refin p (shift refin s) bs ^^^
    (advance refin p)^[bs.length + 1] (inject N refin (b ^^^ headByte refin s))

theorem advance_xor (r : Bool) (p x y : BitVec N) :
    advance r p (x ^^^ y) = advance r p x ^^^ advance r p y := by
  cases r
  · exact CrcCanonicalWide.polynomialRun_xor _ _ _ _
  · exact CrcReflectedWide.polynomialRun_xor _ _ _ _

theorem highByte (hN : 8 ≤ N) (s : BitVec N) :
    inject N false (headByte false s) = (s >>> (N-8)) <<< (N-8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [inject, headByte, CrcCanonicalWide.encodeByte,
    show i - (N-8) < 8 by omega, hi]

theorem advance_split (hN : 8 ≤ N) (r : Bool) (p x : BitVec N) :
    advance r p x = shift r x ^^^ advance r p (inject N r (headByte r x)) := by
  cases r
  · rw [highByte hN]
    exact CrcCanonicalWide.polynomialRun_split8 hN _ _
  · rw [show inject N true (headByte true x) = x &&& 255 from CrcReflectedWide.lowByte_mask x]
    exact CrcReflectedWide.polynomialRun_split8 hN _ _

theorem inject_xor (r : Bool) (x y : BitVec 8) :
    inject N r (x ^^^ y) = inject N r x ^^^ inject N r y := by
  cases r <;> simp [inject, CrcCanonicalWide.encodeByte, BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib]

theorem advance_inject (hN : 8 ≤ N) (r : Bool) (p s : BitVec N) (b : BitVec 8) :
    advance r p (s ^^^ inject N r b) =
      shift r s ^^^ advance r p (inject N r (b ^^^ headByte r s)) := by
  rw [advance_xor, advance_split hN r p s, inject_xor, advance_xor, BitVec.xor_assoc,
    BitVec.xor_comm (advance r p (inject N r b))]

theorem run_xor (r : Bool) (p s a : BitVec N) (bs : List (BitVec 8)) :
    run r p (s ^^^ a) bs = run r p s bs ^^^ (advance r p)^[bs.length] a := by
  induction bs generalizing s a with
  | nil => rfl
  | cons b bs ih =>
    change run r p (advance r p (s ^^^ a ^^^ inject N r b)) bs = _
    rw [BitVec.xor_assoc, BitVec.xor_comm a, ← BitVec.xor_assoc, advance_xor, ih]
    rfl

theorem run_lanes (hN : 8 ≤ N) (r : Bool) (p s : BitVec N) (bs : List (BitVec 8)) :
    run r p s bs =
      (shift r)^[bs.length] s ^^^ lanes r p s bs := by
  induction bs generalizing s with
  | nil => simp [run, lanes]
  | cons b bs ih =>
    change run r p (advance r p (s ^^^ inject N r b)) bs = _
    rw [advance_inject hN, run_xor, ih, BitVec.xor_assoc]
    rfl

theorem shift_iterate (r : Bool) (x : BitVec N) (k : Nat) :
    (shift r)^[k] x = if r then x >>> (8*k) else x <<< (8*k) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    cases r <;> simp [shift, Nat.mul_succ, ← BitVec.shiftLeft_add, ← BitVec.shiftRight_add,
      Nat.add_comm 8]

theorem sixteen (hN : 8 ≤ N) (hm : N ≤ 128) (r : Bool) (p s : BitVec N)
    (bs : List (BitVec 8)) (h : bs.length = 16) :
    run r p s bs = lanes r p s bs := by
  rw [run_lanes hN, shift_iterate, h]
  have hz : (if r then s >>> (8*16 : Nat) else s <<< (8*16 : Nat)) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases r <;> simp [show ¬ 128 ≤ i by omega, BitVec.getLsbD_of_ge s (128+i) (by omega)]
  rw [hz]
  simp


theorem encoded_run {w : Nat} (hw : 1 ≤ w) (hN : w ≤ N) (h8 : 8 ≤ N)
    (r : Bool) (p s : BitVec w) (bs : List (BitVec 8)) :
    run r (CrcPartialSpec.physical N r p) (CrcPartialSpec.physical N r s) bs =
      CrcPartialSpec.physical N r (CrcPartialSpec.run r p s bs) := by
  induction bs generalizing s with
  | nil => cases r <;> rfl
  | cons b bs ih =>
    have hstep : advance r (CrcPartialSpec.physical N r p)
        (CrcPartialSpec.physical N r s ^^^ inject N r b) =
        CrcPartialSpec.physical N r (CrcPartialSpec.byteStep r p s b) := by
      cases r
      · change _ = CrcWidthEncoding.encode N (CrcCanonicalWide.byteStep p s b)
        rw [CrcWidthEncoding.encode_byteStep hw hN, CrcCanonicalWide.byteStep_injection h8]
        rfl
      · change _ = (CrcWidthEncoding.encode N (CrcReflectedWide.byteStep p s b)).reverse
        rw [CrcWidthEndpoints.encode_reflected_byteStep hw hN, CrcReflectedWide.byteStep_injection h8]
        rfl
    change run r _ (advance _ _ _) bs = _
    rw [hstep, ih]
    cases r <;> rfl

theorem lanes_canonical {w : Nat} (hw : 1 ≤ w) (hN : w ≤ N)
    (h8 : 8 ≤ N) (hm : N ≤ 128) (r : Bool) (p s : BitVec w)
    (bs : List (BitVec 8)) (h : bs.length = 16) :
    lanes r (CrcPartialSpec.physical N r p) (CrcPartialSpec.physical N r s) bs =
      CrcPartialSpec.physical N r (CrcPartialSpec.run r p s bs) := by
  rw [← sixteen h8 hm r _ _ bs h, encoded_run hw hN h8]

theorem head_shift (r : Bool) (s : BitVec N) (k : Nat) (h : 8*k + 8 ≤ N) :
    headByte r ((shift r)^[k] s) =
      (s >>> (if r then 8*k else N-8-8*k)).setWidth 8 := by
  rw [shift_iterate]
  cases r
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [headByte, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    simp [hi, show N-8+i < N by omega, show ¬N-8+i < 8*k by omega, show N-8+i-8*k = N-8-8*k+i by omega]
  · rfl

theorem physical_zero {w : Nat} (r : Bool) :
    CrcPartialSpec.physical N r (0 : BitVec w) = 0 := by
  cases r <;> simp [CrcPartialSpec.physical, CrcWidthEndpoints.storedEncode,
    CrcWidthEncoding.encode]

theorem run_zeros (r : Bool) (p s : BitVec N) (k : Nat) :
    run r p s (List.replicate k 0) = (advance r p)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change run r p (advance r p (s ^^^ inject N r 0)) _ = _
    have h : inject N r 0 = 0 := by cases r <;> simp [inject, CrcCanonicalWide.encodeByte]
    rw [h, ih]
    simp

/-- A lane at position k is the encoded transition from zero on its input
    byte followed by k zero bytes, as required by the independent specification. -/
theorem lane_canonical {w : Nat} (hw : 1 ≤ w) (hN : w ≤ N) (h8 : 8 ≤ N)
    (r : Bool) (p : BitVec w) (x : BitVec 8) (k : Nat) :
    (advance r (CrcPartialSpec.physical N r p))^[k + 1] (inject N r x) =
      CrcPartialSpec.physical N r (CrcPartialSpec.run r p 0 (x :: List.replicate k 0)) := by
  rw [← encoded_run hw hN h8, physical_zero]
  change _ = run r _ (advance r _ ((0 : BitVec N) ^^^ inject N r x)) _
  rw [run_zeros]
  simp [Function.iterate_succ_apply]

end CrcSliceWide
