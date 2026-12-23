/-
  Adapted profile: model facts for the ignored-character decode path on arbitrary input.
  `die_okOf` forgets the error of a model result; the padded model `decode` is a block-wise
  concatenation, so a block-aligned prefix that the model accepts can be split off.
-/
import Proofs.DecodeErrMath
import Proofs.DecodeIgnoreMath

namespace DataEncodingProofs
open DataEncodingSpec

def die_okOf : DecodeResult → Option (List Nat)
  | .ok x => some x
  | .err _ _ => none

def die_allOk : List (Option (List Nat)) → Option (List Nat)
  | [] => some []
  | a :: l => a.bind fun x => (die_allOk l).bind fun y => some (x ++ y)

theorem die_okOf_seq (L : List DecodeResult) :
    die_okOf (seqBlocks L) = die_allOk (L.map die_okOf) := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    cases r with
    | err k i => rfl
    | ok o =>
      simp only [List.map_cons, die_allOk, die_okOf, Option.bind_some, ← ih]
      simp only [seqBlocks]
      cases seqBlocks L <;> rfl

theorem die_okOf_run (b : Nat) (msb : Bool) (syms : List Nat) (ctb : Bool) (s : List Nat)
    (off : Nat) :
    die_okOf (decodeRun b msb syms ctb s off) = die_okOf (decodeRun b msb syms ctb s 0) := by
  rw [decodeRun_eq, decodeRun_eq]
  cases s.findIdx? (fun c => (indexOf? syms c).isNone) with
  | some i => rfl
  | none =>
    simp only
    split <;> rfl

theorem die_okOf_padBlock (b : Nat) (msb : Bool) (syms : List Nat) (ctb : Bool) (p : Nat)
    (blk : List Nat) (off : Nat) :
    die_okOf (decodePadBlock b msb syms ctb p blk off) =
      die_okOf (decodePadBlock b msb syms ctb p blk 0) := by
  simp only [decodePadBlock]
  cases DataEncodingSpec.findIdx? (fun c => (indexOf? syms c).isNone)
      (blk.take (blk.length - countTrailing p blk)) with
  | some i => rfl
  | none =>
    simp only
    split
    · rfl
    · exact die_okOf_run _ _ _ _ _ _

theorem die_okOf_decode (b : Nat) (msb : Bool) (syms : List Nat) (ctb : Bool) (p : Nat)
    (s : List Nat) :
    die_okOf (decode b msb syms (some p) ctb s) =
      if s.length % decLen b = 0 then
        die_allOk ((List.range (s.length / decLen b)).map fun k =>
          die_okOf (decodePadBlock b msb syms ctb p ((s.drop (k * decLen b)).take (decLen b)) 0))
      else none := by
  simp only [decode]
  split
  · rw [die_okOf_seq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact die_okOf_padBlock _ _ _ _ _ _ _
  · rfl

theorem die_decode_nil (b : Nat) (msb : Bool) (syms : List Nat) (ctb : Bool) (p : Nat) :
    die_okOf (decode b msb syms (some p) ctb []) = some [] := by
  rw [die_okOf_decode]; simp [die_allOk]

theorem die_decode_len (b : Nat) (msb : Bool) (syms : List Nat) (ctb : Bool) (p : Nat)
    (s : List Nat) (h : s.length % decLen b ≠ 0) :
    die_okOf (decode b msb syms (some p) ctb s) = none := by
  rw [die_okOf_decode, if_neg h]

/-- Splitting off one block. -/
theorem die_cons_block (b : Nat) (msb : Bool) (syms : List Nat) (ctb : Bool) (p : Nat)
    (hd : 0 < decLen b) (A B : List Nat) (hA : A.length = decLen b) :
    die_okOf (decode b msb syms (some p) ctb (A ++ B)) =
      (die_okOf (decodePadBlock b msb syms ctb p A 0)).bind fun a =>
        (die_okOf (decode b msb syms (some p) ctb B)).bind fun c => some (a ++ c) := by
  rw [die_okOf_decode, die_okOf_decode]
  have hlen : (A ++ B).length = decLen b + B.length := by simp [hA]
  rw [hlen]
  by_cases h : B.length % decLen b = 0
  · have h1 : (decLen b + B.length) % decLen b = 0 := by rw [Nat.add_mod_left]; exact h
    have h2 : (decLen b + B.length) / decLen b = B.length / decLen b + 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ hd]
    rw [if_pos h1, if_pos h, h2, List.range_succ_eq_map, List.map_cons, die_allOk, List.map_map]
    simp only [Nat.zero_mul, List.drop_zero, List.take_left' hA]
    congr 1; funext a; congr 1
    congr 2
    funext k
    simp only [Function.comp_apply, Nat.succ_mul]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hA]; omega), List.nil_append, hA,
      show k * decLen b + decLen b - decLen b = k * decLen b by omega]
  · have h1 : ¬ (decLen b + B.length) % decLen b = 0 := by rw [Nat.add_mod_left]; exact h
    rw [if_neg h1, if_neg h]
    cases die_okOf (decodePadBlock b msb syms ctb p A 0) <;> rfl

/-- Splitting off a block-aligned prefix. -/
theorem die_append (b : Nat) (msb : Bool) (syms : List Nat) (ctb : Bool) (p : Nat)
    (hd : 0 < decLen b) : ∀ (m : Nat) (A B : List Nat), A.length = decLen b * m →
    die_okOf (decode b msb syms (some p) ctb (A ++ B)) =
      (die_okOf (decode b msb syms (some p) ctb A)).bind fun a =>
        (die_okOf (decode b msb syms (some p) ctb B)).bind fun c => some (a ++ c) := by
  intro m
  induction m with
  | zero =>
    intro A B hA
    have : A = [] := List.eq_nil_of_length_eq_zero (by simpa using hA)
    subst this
    rw [die_decode_nil]; simp only [List.nil_append, Option.bind_some]
    cases die_okOf (decode b msb syms (some p) ctb B) <;> rfl
  | succ m ih =>
    intro A B hA
    have h1 : (A.take (decLen b)).length = decLen b := by simp; rw [hA]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (A.drop (decLen b)).length = decLen b * m := by simp [hA, Nat.mul_succ]
    rw [← List.take_append_drop (decLen b) A, List.append_assoc,
      die_cons_block b msb syms ctb p hd _ _ h1, die_cons_block b msb syms ctb p hd _ _ h1,
      ih _ _ h2]
    cases die_okOf (decodePadBlock b msb syms ctb p (A.take (decLen b)) 0) <;>
      cases die_okOf (decode b msb syms (some p) ctb (A.drop (decLen b))) <;>
      cases die_okOf (decode b msb syms (some p) ctb B) <;> simp [List.append_assoc]

theorem die_okOf_ok_mod (b : Nat) (msb : Bool) (syms : List Nat) (ctb : Bool) (p : Nat)
    (s : List Nat) (z : List Nat) (h : die_okOf (decode b msb syms (some p) ctb s) = some z) :
    s.length % decLen b = 0 := by
  by_contra hc; rw [die_decode_len b msb syms ctb p s hc] at h; cases h

theorem die_countTrailing_drop (p : Nat) (s : List Nat) :
    ∀ c ∈ s.drop (s.length - countTrailing p s), c = p := by
  intro c hc
  have ht := List.takeWhile_append_dropWhile (p := (· == p)) (l := s.reverse)
  obtain ⟨t, ht'⟩ : ∃ t, s.reverse.takeWhile (· == p) = t := ⟨_, rfl⟩
  rw [ht'] at ht
  have hct : countTrailing p s = t.length := by unfold countTrailing; rw [ht']
  have h1 : s.reverse.take (countTrailing p s) = s.reverse.takeWhile (· == p) := by
    rw [hct, ht']
    conv_lhs => rw [← ht]
    exact List.take_left' rfl
  rw [List.take_reverse] at h1
  have : c ∈ s.reverse.takeWhile (· == p) := by rw [← h1]; exact List.mem_reverse.mpr hc
  have hall := List.all_takeWhile (l := s.reverse) (p := (· == p))
  rw [List.all_eq_true] at hall
  simpa using hall c this

theorem die_bytesD_length (b : Nat) (msb : Bool) (vs : List Nat) :
    (bytesD b msb vs).length = vs.length * b / 8 := by
  unfold bytesD
  have hbl := bitsD_length b msb vs
  have hn8 : 8 * (vs.length * b / 8) ≤ vs.length * b := by
    have := Nat.div_mul_le_self (vs.length * b) 8; omega
  exact (chunks8_bytes msb (vs.length * b / 8) _ (by simp [hbl]; omega)).2.1

/-- One accepted block: its characters are symbols or the padding character, and it
decodes to at most `encLen b` bytes. -/
theorem die_block_facts (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (syms : List Nat)
    (ctb : Bool) (p : Nat) (A a : List Nat) (hA : A.length = decLen b)
    (h : die_okOf (decodePadBlock b msb syms ctb p A 0) = some a) :
    (∀ c ∈ A, c ∈ syms ∨ c = p) ∧ a.length ≤ encLen b := by
  have hsz := block_sizes b hb1 hb2
  simp only [decodePadBlock] at h
  cases hf : DataEncodingSpec.findIdx? (fun c => (indexOf? syms c).isNone)
      (A.take (A.length - countTrailing p A)) with
  | some i => rw [hf] at h; cases h
  | none =>
    rw [hf] at h
    try simp only at h
    split at h
    · cases h
    rw [decodeRun_eq] at h
    rw [spec_findIdx_eq] at hf
    rw [hf] at h
    try simp only at h
    split at h
    · cases h
    simp only [die_okOf, Option.some.injEq] at h
    have hsym : ∀ c ∈ A.take (A.length - countTrailing p A), c ∈ syms := by
      intro c hc
      have := List.findIdx?_eq_none_iff.mp hf c hc
      cases hi : indexOf? syms c with
      | none => simp [hi] at this
      | some v =>
        obtain ⟨hv, he⟩ := indexOf_some hi
        rw [← he]; exact List.getElem_mem hv
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [← List.take_append_drop (A.length - countTrailing p A) A, List.mem_append] at hc
      rcases hc with hc | hc
      · exact Or.inl (hsym c hc)
      · exact Or.inr (die_countTrailing_drop p A c hc)
    · rw [← h, die_bytesD_length, List.length_map, List.length_take]
      have : min (A.length - countTrailing p A) A.length * b ≤ decLen b * b :=
        Nat.mul_le_mul_right _ (by rw [hA]; omega)
      have h8 : decLen b * b / 8 = encLen b := by
        rw [Nat.mul_comm, ← hsz.1]; omega
      calc min (A.length - countTrailing p A) A.length * b / 8 ≤ decLen b * b / 8 :=
            Nat.div_le_div_right this
        _ = encLen b := h8

/-- An accepted input: block-aligned, only symbols and padding characters, at most
`encLen b` bytes per block. -/
theorem die_decode_facts (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (syms : List Nat)
    (ctb : Bool) (p : Nat) : ∀ (m : Nat) (W z : List Nat), W.length = decLen b * m →
    die_okOf (decode b msb syms (some p) ctb W) = some z →
    (∀ c ∈ W, c ∈ syms ∨ c = p) ∧ z.length ≤ m * encLen b := by
  have hd : 0 < decLen b := ew_decLen_pos b hb1 hb2
  intro m
  induction m with
  | zero =>
    intro W z hW h
    have : W = [] := List.eq_nil_of_length_eq_zero (by simpa using hW)
    subst this
    rw [die_decode_nil] at h; cases h; simp
  | succ m ih =>
    intro W z hW h
    have h1 : (W.take (decLen b)).length = decLen b := by
      simp; rw [hW]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : (W.drop (decLen b)).length = decLen b * m := by simp [hW, Nat.mul_succ]
    rw [← List.take_append_drop (decLen b) W, die_cons_block b msb syms ctb p hd _ _ h1] at h
    cases ha : die_okOf (decodePadBlock b msb syms ctb p (W.take (decLen b)) 0) with
    | none => rw [ha] at h; cases h
    | some a =>
      cases hc : die_okOf (decode b msb syms (some p) ctb (W.drop (decLen b))) with
      | none => rw [ha, hc] at h; cases h
      | some c' =>
        rw [ha, hc] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        obtain ⟨hA1, hA2⟩ := die_block_facts b hb1 hb2 msb syms ctb p _ a h1 ha
        obtain ⟨hB1, hB2⟩ := ih _ c' h2 hc
        refine ⟨?_, ?_⟩
        · intro c hcm
          rw [← List.take_append_drop (decLen b) W, List.mem_append] at hcm
          rcases hcm with hcm | hcm
          · exact hA1 c hcm
          · exact hB1 c hcm
        · rw [← h, List.length_append, Nat.succ_mul]; omega

end DataEncodingProofs
