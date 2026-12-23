/-
  Adapted profile: model-level facts for the padded decoder on arbitrary input.

  `dpe_actualBlock` / `dpe_actual` describe the ACTUAL BEHAVIOUR of the adapted padded decoder
  (`decode_pad_mut_a`), NOT the specification: inside a block it checks the padding length
  before the symbols, whereas the specification's `decodePadBlock` checks the symbols first
  (DE-002). The two agree on every successful block and fail on the same blocks.
  `dpe_blockD` is the same block function on values-table digits.
-/
import Proofs.DecodeErr
import Proofs.DecodePadImpl
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-! ## Trailing padding runs -/

theorem dpe_takeWhile_facts (r : Nat) : ∀ t : List Nat,
    (t.takeWhile (· == r)).length ≤ t.length ∧
    (∀ i < (t.takeWhile (· == r)).length, t[i]! = r) ∧
    ((t.takeWhile (· == r)).length < t.length → t[(t.takeWhile (· == r)).length]! ≠ r)
  | [] => by simp
  | a :: t => by
    obtain ⟨h1, h2, h3⟩ := dpe_takeWhile_facts r t
    by_cases ha : a = r
    · subst ha
      have e : (a :: t).takeWhile (· == a) = a :: t.takeWhile (· == a) := by
        simp [List.takeWhile_cons]
      rw [e]
      simp only [List.length_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp
        | succ j => simp only [List.getElem!_cons_succ]; exact h2 j (by omega)
      · intro h; simp only [List.getElem!_cons_succ]; exact h3 (by omega)
    · have e : (a :: t).takeWhile (· == r) = [] := by
        simp [List.takeWhile_cons, ha]
      rw [e]
      simp only [List.length_nil, List.length_cons]
      exact ⟨by omega, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ => by simpa using ha⟩

theorem dpe_rev_getElem! (s : List Nat) (i : Nat) (hi : i < s.length) :
    s.reverse[i]! = s[s.length - 1 - i]! := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_reverse hi]

theorem dpe_ct_facts (r : Nat) (s : List Nat) :
    countTrailing r s ≤ s.length ∧
    (∀ i < countTrailing r s, s[s.length - 1 - i]! = r) ∧
    (countTrailing r s < s.length → s[s.length - 1 - countTrailing r s]! ≠ r) := by
  obtain ⟨h1, h2, h3⟩ := dpe_takeWhile_facts r s.reverse
  unfold countTrailing
  rw [List.length_reverse] at h1 h3
  refine ⟨h1, fun i hi => ?_, fun h => ?_⟩
  · rw [← dpe_rev_getElem! s i (by omega)]; exact h2 i hi
  · rw [← dpe_rev_getElem! s _ h]; exact h3 h

theorem dpe_ct_unique (r : Nat) (s : List Nat) (c : Nat) (hc : c ≤ s.length)
    (hall : ∀ i < c, s[s.length - 1 - i]! = r) (hstop : c < s.length → s[s.length - 1 - c]! ≠ r) :
    countTrailing r s = c := by
  obtain ⟨h1, h2, h3⟩ := dpe_ct_facts r s
  rcases Nat.lt_trichotomy (countTrailing r s) c with h | h | h
  · exact absurd (hall _ h) (h3 (by omega))
  · exact h
  · exact absurd (h2 c h) (hstop (by omega))

theorem dpe_ct_tail (r : Nat) (s : List Nat) (i : Nat) (h1 : s.length - countTrailing r s ≤ i)
    (h2 : i < s.length) : s[i]! = r := by
  obtain ⟨_, hall, _⟩ := dpe_ct_facts r s
  have := hall (s.length - 1 - i) (by omega)
  rwa [show s.length - 1 - (s.length - 1 - i) = i by omega] at this

theorem dpe_takeWhile_map (f : Nat → Nat) (q r : Nat) : ∀ t : List Nat,
    (∀ c ∈ t, (f c = r ↔ c = q)) →
    ((t.map f).takeWhile (· == r)).length = (t.takeWhile (· == q)).length
  | [] => by simp
  | a :: t => by
    intro h
    have ih := dpe_takeWhile_map f q r t (fun c hc => h c (by simp [hc]))
    have ha := h a (by simp)
    by_cases haq : a = q
    · have hfa : f a = r := ha.mpr haq
      simp [List.takeWhile_cons, hfa, haq, ih]
    · have hfa : f a ≠ r := fun e => haq (ha.mp e)
      simp [List.takeWhile_cons, hfa, haq]

theorem dpe_ct_map (f : Nat → Nat) (q r : Nat) (s : List Nat) (h : ∀ c ∈ s, (f c = r ↔ c = q)) :
    countTrailing r (s.map f) = countTrailing q s := by
  unfold countTrailing
  rw [← List.map_reverse]
  exact dpe_takeWhile_map f q r s.reverse (fun c hc => h c (List.mem_reverse.mp hc))

/-! ## Block functions -/

/-- Length of the data part of a block: the block without its trailing run of `q`. -/
def dpe_dataLen (q : Nat) (blk : List Nat) : Nat := blk.length - countTrailing q blk

/-- ACTUAL BEHAVIOUR of the adapted padded decoder on one block (not the specification):
the padding length is checked before the symbols. -/
def dpe_actualBlock (b : Nat) (msb : Bool) (symbols : List Nat) (ctb : Bool) (p : Nat)
    (blk : List Nat) (off : Nat) : DecodeResult :=
  if dpe_dataLen p blk = 0 ∨ ¬validUnpadLen b (dpe_dataLen p blk) then
    .err .padding (off + dpe_dataLen p blk)
  else decodeRun b msb symbols ctb (blk.take (dpe_dataLen p blk)) off

/-- ACTUAL BEHAVIOUR of the adapted decoder for ignore-free encodings (not the specification):
the specification's `decode` with `decodePadBlock` replaced by `dpe_actualBlock`. -/
def dpe_actual (b : Nat) (msb : Bool) (symbols : List Nat) (pad : Option Nat) (ctb : Bool)
    (s : List Nat) : DecodeResult :=
  match pad with
  | none => decode b msb symbols none ctb s
  | some p =>
    if s.length % decLen b = 0 then
      seqBlocks ((List.range (s.length / decLen b)).map fun k =>
        dpe_actualBlock b msb symbols ctb p ((s.drop (k * decLen b)).take (decLen b)) (k * decLen b))
    else .err .length (s.length / decLen b * decLen b)

/-- ACTUAL BEHAVIOUR of `decode_mut` (adapted body) for an ignore-free encoding `P`, with the
error kind and position the code computes. Not the specification (`Params.decode`). -/
def dpe_actualP (P : Params) (s : List Nat) : DecodeResult :=
  dpe_actual P.bit P.msb P.symbols P.pad P.ctbEff (s.map P.translate)

/-- The actual block function on values-table digits (padding is the value 130). -/
def dpe_blockD (b : Nat) (msb ctb : Bool) (blk : List Nat) (off : Nat) : DecodeResult :=
  if dpe_dataLen 130 blk = 0 ∨ ¬validUnpadLen b (dpe_dataLen 130 blk) then
    .err .padding (off + dpe_dataLen 130 blk)
  else
    match (blk.take (dpe_dataLen 130 blk)).findIdx? (badD b) with
    | some i => .err .symbol (off + i)
    | none =>
      if ctb && (trailD b msb (blk.take (dpe_dataLen 130 blk))).any id then
        .err .trailing (off + dpe_dataLen 130 blk - 1)
      else .ok (bytesD b msb (blk.take (dpe_dataLen 130 blk)))

def dpe_blockAt (d : Nat) (ds : List Nat) (k : Nat) : List Nat := (ds.drop (k * d)).take d

def dpe_blocksD (b : Nat) (msb ctb : Bool) (ds : List Nat) (n : Nat) : List DecodeResult :=
  (List.range n).map fun k => dpe_blockD b msb ctb (dpe_blockAt (decLen b) ds k) (k * decLen b)

theorem dpe_blocksD_succ (b : Nat) (msb ctb : Bool) (ds : List Nat) (n : Nat) :
    dpe_blocksD b msb ctb ds (n + 1) =
      dpe_blocksD b msb ctb ds n ++ [dpe_blockD b msb ctb (dpe_blockAt (decLen b) ds n) (n * decLen b)] := by
  simp [dpe_blocksD, List.range_succ]

/-! ## `seqBlocks` -/

theorem dpe_seq_append (A B : List DecodeResult) :
    seqBlocks (A ++ B) = match seqBlocks A with
      | .ok a => (match seqBlocks B with | .ok b => .ok (a ++ b) | e => e)
      | e => e := by
  induction A with
  | nil =>
    simp only [List.nil_append, seqBlocks]
    cases seqBlocks B <;> simp
  | cons r A ih =>
    cases r with
    | err k q => simp [seqBlocks]
    | ok o =>
      simp only [List.cons_append, seqBlocks, ih]
      cases seqBlocks A <;> cases seqBlocks B <;> simp

theorem dpe_seq_append_ok (A B : List DecodeResult) (a b : List Nat) (hA : seqBlocks A = .ok a)
    (hB : seqBlocks B = .ok b) : seqBlocks (A ++ B) = .ok (a ++ b) := by
  rw [dpe_seq_append, hA, hB]

theorem dpe_seq_append_err (A B : List DecodeResult) (a : List Nat) (k : Kind) (q : Nat)
    (hA : seqBlocks A = .ok a) (hB : seqBlocks B = .err k q) : seqBlocks (A ++ B) = .err k q := by
  rw [dpe_seq_append, hA, hB]

theorem dpe_seq_cons_ok (o : List Nat) (L : List DecodeResult) (x : List Nat) :
    seqBlocks (.ok o :: L) = .ok x ↔ ∃ y, seqBlocks L = .ok y ∧ x = o ++ y := by
  simp only [seqBlocks]
  cases seqBlocks L <;> simp [eq_comm]

theorem dpe_seq_agree {α : Type} (f g : α → DecodeResult) : ∀ l : List α,
    (∀ a ∈ l, ∀ o, f a = .ok o ↔ g a = .ok o) →
    ∀ x, seqBlocks (l.map f) = .ok x ↔ seqBlocks (l.map g) = .ok x
  | [] => by simp [seqBlocks]
  | a :: l => by
    intro h x
    have ih := dpe_seq_agree f g l (fun a' ha' => h a' (by simp [ha']))
    simp only [List.map_cons]
    cases hfa : f a with
    | ok o =>
      have hga : g a = .ok o := (h a (by simp) o).mp hfa
      rw [hga, dpe_seq_cons_ok, dpe_seq_cons_ok]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, (ih y).mp hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨y, (ih y).mpr hy, rfl⟩
    | err k q =>
      cases hga : g a with
      | ok o => have := (h a (by simp) o).mpr hga; rw [hfa] at this; cases this
      | err k' q' => simp [seqBlocks]

theorem dpe_not_ok_err (r : DecodeResult) (h : ∀ o, r ≠ .ok o) : ∃ k q, r = .err k q := by
  cases r with
  | ok o => exact absurd rfl (h o)
  | err k q => exact ⟨k, q, rfl⟩

/-! ## Specification blocks against actual blocks -/

theorem dpe_block_agree (b : Nat) (msb : Bool) (symbols : List Nat) (ctb : Bool) (p : Nat)
    (blk : List Nat) (off : Nat) (o : List Nat) :
    decodePadBlock b msb symbols ctb p blk off = .ok o ↔
      dpe_actualBlock b msb symbols ctb p blk off = .ok o := by
  unfold decodePadBlock dpe_actualBlock dpe_dataLen
  dsimp only
  cases hf : findIdx? (fun c => (indexOf? symbols c).isNone)
      (blk.take (blk.length - countTrailing p blk)) with
  | some i =>
    simp only []
    split
    · simp
    · unfold decodeRun; rw [hf]; simp
  | none => simp only []

/-- Specification and actual behaviour accept the same inputs with the same output. -/
theorem dpe_decode_agree (b : Nat) (msb : Bool) (symbols : List Nat) (pad : Option Nat) (ctb : Bool)
    (s : List Nat) (x : List Nat) :
    decode b msb symbols pad ctb s = .ok x ↔ dpe_actual b msb symbols pad ctb s = .ok x := by
  cases pad with
  | none => rfl
  | some p =>
    unfold decode dpe_actual
    dsimp only
    split
    · exact dpe_seq_agree _ _ _ (fun k _ o => dpe_block_agree b msb symbols ctb p _ _ o) x
    · simp

/-! ## Characters against digits -/

/-- A digit map `f` (values table) relates to the alphabet and the padding character. -/
def dpe_Rel (b : Nat) (symbols : List Nat) (p : Nat) (f : Nat → Nat) : Prop :=
  indexOf? symbols p = none ∧ ∀ c < 256,
    (∀ v, indexOf? symbols c = some v → f c = v ∧ v < 2 ^ b) ∧
    (indexOf? symbols c = none → 2 ^ b ≤ f c ∧ (f c = 130 ↔ c = p))

theorem dpe_Rel_pad {b : Nat} {symbols : List Nat} {p : Nat} {f : Nat → Nat} (hb : b ≤ 6)
    (hr : dpe_Rel b symbols p f) (c : Nat) (hc : c < 256) : (f c = 130 ↔ c = p) := by
  have h64 : 2 ^ b ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb; simpa using this
  cases hi : indexOf? symbols c with
  | none => exact ((hr.2 c hc).2 hi).2
  | some v =>
    obtain ⟨hfv, hv⟩ := (hr.2 c hc).1 v hi
    constructor
    · intro h; omega
    · intro h; rw [h, hr.1] at hi; cases hi

theorem dpe_Rel_bad {b : Nat} {symbols : List Nat} {p : Nat} {f : Nat → Nat}
    (hr : dpe_Rel b symbols p f) (c : Nat) (hc : c < 256) :
    (indexOf? symbols c).isNone = badD b (f c) := by
  cases hi : indexOf? symbols c with
  | none =>
    have := ((hr.2 c hc).2 hi).1
    simp [badD, this]
  | some v =>
    obtain ⟨hfv, hv⟩ := (hr.2 c hc).1 v hi
    simp only [Option.isNone_some, badD, hfv]
    exact (decide_eq_false (by omega)).symm

theorem dpe_actualBlock_eq (b : Nat) (msb : Bool) (symbols : List Nat) (ctb : Bool) (p : Nat)
    (f : Nat → Nat) (hb : b ≤ 6) (hr : dpe_Rel b symbols p f) (blk : List Nat)
    (hblk : ∀ c ∈ blk, c < 256) (off : Nat) :
    dpe_actualBlock b msb symbols ctb p blk off = dpe_blockD b msb ctb (blk.map f) off := by
  have hct : countTrailing 130 (blk.map f) = countTrailing p blk :=
    dpe_ct_map f p 130 blk (fun c hc => dpe_Rel_pad hb hr c (hblk c hc))
  have hdl : dpe_dataLen 130 (blk.map f) = dpe_dataLen p blk := by
    unfold dpe_dataLen; rw [hct, List.length_map]
  unfold dpe_actualBlock dpe_blockD
  rw [hdl]
  split
  · rfl
  · rw [decodeRun_eq, ← List.map_take, List.findIdx?_map,
      findIdx_congr (fun c => (indexOf? symbols c).isNone) ((badD b) ∘ f) _
        (fun c hc => by
          simp only [Function.comp]
          exact dpe_Rel_bad hr c (hblk c (List.mem_of_mem_take hc)))]
    have hL : (blk.take (dpe_dataLen p blk)).length = dpe_dataLen p blk := by
      rw [List.length_take]; unfold dpe_dataLen; omega
    cases hf : (blk.take (dpe_dataLen p blk)).findIdx? (badD b ∘ f) with
    | some i => simp
    | none =>
      have hm : (blk.take (dpe_dataLen p blk)).map (mdig symbols) = (blk.take (dpe_dataLen p blk)).map f := by
        apply List.map_congr_left; intro c hc
        have hn := List.findIdx?_eq_none_iff.mp hf c hc
        simp only [Function.comp, badD, decide_eq_true_eq, Bool.not_eq_true, decide_eq_false_iff_not,
          Nat.not_le] at hn
        have hc' := hblk c (List.mem_of_mem_take hc)
        cases hi : indexOf? symbols c with
        | none => have := ((hr.2 c hc').2 hi).1; omega
        | some v => obtain ⟨hfv, _⟩ := (hr.2 c hc').1 v hi; simp [mdig, hi, hfv]
      simp only [hm, hL]

theorem dpe_blockAt_map (d : Nat) (s : List Nat) (f : Nat → Nat) (k : Nat) :
    dpe_blockAt d (s.map f) k = (dpe_blockAt d s k).map f := by
  unfold dpe_blockAt; rw [List.map_take, List.map_drop]

/-- The actual behaviour on characters is the digit block function on values-table digits. -/
theorem dpe_actual_eq (b : Nat) (msb : Bool) (symbols : List Nat) (ctb : Bool) (p : Nat)
    (f : Nat → Nat) (hb : b ≤ 6) (hr : dpe_Rel b symbols p f) (s : List Nat)
    (hs : ∀ c ∈ s, c < 256) (hdiv : s.length % decLen b = 0) :
    dpe_actual b msb symbols (some p) ctb s =
      seqBlocks (dpe_blocksD b msb ctb (s.map f) (s.length / decLen b)) := by
  unfold dpe_actual dpe_blocksD
  dsimp only
  rw [if_pos hdiv]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [dpe_blockAt_map]
  exact dpe_actualBlock_eq b msb symbols ctb p f hb hr _
    (fun c hc => hs c (List.mem_of_mem_drop (List.mem_of_mem_take hc))) _

/-! ## Digit blocks -/

theorem dpe_valid_dec (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) : validUnpadLen b (decLen b) = true := by
  have hs := (block_sizes b hb1 hb2).1
  unfold validUnpadLen
  have : decLen b * b % 8 = 0 := by rw [Nat.mul_comm, ← hs]; simp
  simp [this]; omega

/-- A full block of good digits decodes to its bytes. -/
theorem dpe_blockD_good (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb ctb : Bool) (blk : List Nat)
    (hl : blk.length = decLen b) (hg : ∀ v ∈ blk, v < 2 ^ b) (off : Nat) :
    dpe_blockD b msb ctb blk off = .ok (bytesD b msb blk) := by
  have hdl := decLen_pos b hb1 hb2
  have h64 : 2 ^ b ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2; simpa using this
  have hct : countTrailing 130 blk = 0 := by
    apply dpe_ct_unique _ _ 0 (by omega) (fun i hi => absurd hi (Nat.not_lt_zero _))
    intro h
    have hm : blk[blk.length - 1 - 0]! ∈ blk := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp
    have := hg _ hm
    omega
  have hL : dpe_dataLen 130 blk = decLen b := by unfold dpe_dataLen; rw [hct, hl]; simp
  unfold dpe_blockD
  rw [hL, if_neg (by have := dpe_valid_dec b hb1 hb2; simp [this]; omega)]
  rw [List.take_of_length_le (by rw [hl])]
  rw [(findIdx_none_iff blk b).mpr hg]
  have htr := (trailD_full b hb1 hb2 msb blk 1 (by rw [hl, Nat.mul_one])).1
  simp [htr]

theorem dpe_bytesD_append (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (A B : List Nat) (k : Nat)
    (hA : A.length = decLen b * k) : bytesD b msb (A ++ B) = bytesD b msb A ++ bytesD b msb B := by
  have hs := (block_sizes b hb1 hb2).1
  have hAb : A.length * b = 8 * (encLen b * k) := by
    rw [hA, Nat.mul_comm, ← Nat.mul_assoc, ← hs, Nat.mul_assoc]
  unfold bytesD
  have hbA : (bitsD b msb A).length = 8 * (encLen b * k) := by rw [bitsD_length, hAb]
  have e1 : bitsD b msb (A ++ B) = bitsD b msb A ++ bitsD b msb B := by simp [bitsD]
  have e2 : (A ++ B).length * b / 8 = encLen b * k + B.length * b / 8 := by
    rw [List.length_append, Nat.add_mul, hAb]; omega
  rw [e1, e2, Nat.mul_add, List.take_append, List.take_of_length_le (by rw [hbA]),
    show 8 * (encLen b * k) + 8 * (B.length * b / 8) - (bitsD b msb A).length = 8 * (B.length * b / 8) by
      rw [hbA]; omega]
  rw [hbA.symm ▸ (List.take_of_length_le (le_refl _) : (bitsD b msb A).take (bitsD b msb A).length = _)]
  rw [chunks_append_mul 8 (by decide) (encLen b * k) _ _ hbA, List.map_append]
  congr 2
  rw [List.take_of_length_le (by rw [hbA])]

/-- Good full blocks extend a successful prefix by their bytes. -/
theorem dpe_seq_good (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb ctb : Bool) (ds : List Nat) (i : Nat)
    (o : List Nat) (ho : seqBlocks (dpe_blocksD b msb ctb ds i) = .ok o) :
    ∀ K, decLen b * (i + K) ≤ ds.length →
    (∀ k < decLen b * K, ds[decLen b * i + k]! < 2 ^ b) →
    seqBlocks (dpe_blocksD b msb ctb ds (i + K)) =
      .ok (o ++ bytesD b msb ((ds.drop (decLen b * i)).take (decLen b * K))) := by
  intro K
  induction K with
  | zero => intro _ _; simp [ho]
  | succ K ih =>
    intro hlen hg
    have hlen' : decLen b * (i + K) ≤ ds.length := le_trans (Nat.mul_le_mul_left _ (by omega)) hlen
    have ih' := ih hlen' (fun k hk => hg k (by rw [Nat.mul_succ]; omega))
    rw [show i + (K + 1) = (i + K) + 1 by omega, dpe_blocksD_succ]
    have hblkl : (dpe_blockAt (decLen b) ds (i + K)).length = decLen b := by
      unfold dpe_blockAt; rw [List.length_take, List.length_drop]
      rw [Nat.mul_add] at hlen; rw [Nat.mul_comm (i + K)]
      have := Nat.mul_succ (decLen b) (i + K); omega
    have hgood : ∀ v ∈ dpe_blockAt (decLen b) ds (i + K), v < 2 ^ b := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hblkl] at hj
      have := hg (decLen b * K + j) (by rw [Nat.mul_succ]; omega)
      have e : (dpe_blockAt (decLen b) ds (i + K))[j] = ds[decLen b * i + (decLen b * K + j)]! := by
        unfold dpe_blockAt
        rw [← list_getElem!_eq _ _ (by simpa [dpe_blockAt] using (by rw [hblkl]; exact hj : j < _)),
          getElem!_take' _ _ _ hj, getElem!_drop']
        congr 1; rw [Nat.mul_comm (i + K), Nat.mul_add]; omega
      rw [e]; exact this
    rw [dpe_seq_append_ok _ _ _ _ ih' (by
        show seqBlocks [_] = _
        rw [dpe_blockD_good b hb1 hb2 msb ctb _ hblkl hgood]; simp [seqBlocks])]
    rw [List.append_assoc]
    congr 2
    have hsplit : (ds.drop (decLen b * i)).take (decLen b * (K + 1)) =
        (ds.drop (decLen b * i)).take (decLen b * K) ++ dpe_blockAt (decLen b) ds (i + K) := by
      unfold dpe_blockAt
      rw [Nat.mul_succ, ← List.take_append_drop (decLen b * K) ((ds.drop (decLen b * i)).take _),
        List.take_take, List.drop_take, List.drop_drop]
      congr 2
      · congr 1; omega
      · rw [Nat.mul_comm (i + K), Nat.mul_add]; omega
      · omega
    rw [hsplit, dpe_bytesD_append b hb1 hb2 msb _ _ K (by
      rw [List.length_take, List.length_drop]; rw [Nat.mul_add] at hlen'; omega)]

/-- Error facts of a digit block. -/
theorem dpe_blockD_err (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb ctb : Bool) (blk : List Nat)
    (hl : blk.length = decLen b) (off : Nat) (k : Kind) (q : Nat)
    (h : dpe_blockD b msb ctb blk off = .err k q) :
    off ≤ q ∧ q < off + decLen b ∧ k ≠ .length ∧
    (k = .padding → blk[q - off]! = 130) ∧ (k = .symbol → 2 ^ b ≤ blk[q - off]!) ∧
    (k = .trailing → blk[q - off]! < 2 ^ b ∧ ctb = true) := by
  have hdl := decLen_pos b hb1 hb2
  have hv := dpe_valid_dec b hb1 hb2
  have hct := dpe_ct_facts 130 blk
  unfold dpe_blockD at h
  split at h
  · rename_i hc
    simp only [DecodeResult.err.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hLlt : dpe_dataLen 130 blk < decLen b := by
      unfold dpe_dataLen
      rcases Nat.eq_zero_or_pos (countTrailing 130 blk) with h0 | h0
      · exfalso; unfold dpe_dataLen at hc; rw [h0, hl] at hc; simp [hv] at hc; omega
      · omega
    refine ⟨by omega, by omega, by decide, fun _ => ?_, fun h => by cases h, fun h => by cases h⟩
    rw [show off + dpe_dataLen 130 blk - off = dpe_dataLen 130 blk by omega]
    exact dpe_ct_tail 130 blk _ (by unfold dpe_dataLen; omega) (by omega)
  · rename_i hc
    have hLle : dpe_dataLen 130 blk ≤ decLen b := by unfold dpe_dataLen; omega
    split at h
    · rename_i i hi
      simp only [DecodeResult.err.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hiL, hibad, _⟩ := findIdx_some_lt _ _ i hi
      rw [List.length_take] at hiL
      refine ⟨by omega, by omega, by decide, fun h => by cases h, fun _ => ?_, fun h => by cases h⟩
      rw [show off + i - off = i by omega, ← getElem!_take' _ _ _ (show i < dpe_dataLen 130 blk by omega)]
      exact hibad
    · rename_i hn
      split at h
      · rename_i ht
        simp only [DecodeResult.err.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hL0 : 0 < dpe_dataLen 130 blk := by
          rcases Nat.eq_zero_or_pos (dpe_dataLen 130 blk) with h0 | h0
          · exact absurd (Or.inl h0) hc
          · exact h0
        have hall := (findIdx_none_iff _ _).mp hn
        refine ⟨by omega, by omega, by decide, fun h => by cases h, fun h => by cases h, fun _ => ⟨?_, ?_⟩⟩
        · rw [show off + dpe_dataLen 130 blk - 1 - off = dpe_dataLen 130 blk - 1 by omega,
            ← getElem!_take' _ _ _ (show dpe_dataLen 130 blk - 1 < dpe_dataLen 130 blk by omega)]
          have hlt : dpe_dataLen 130 blk - 1 < (blk.take (dpe_dataLen 130 blk)).length := by
            rw [List.length_take]; omega
          rw [list_getElem!_eq _ _ hlt]
          exact hall _ (List.getElem_mem hlt)
        · simp only [Bool.and_eq_true] at ht; exact ht.1
      · cases h

end DataEncodingProofs
