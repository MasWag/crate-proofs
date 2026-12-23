import Proofs.Common

/-! Duration parser, character layer: `next_char_adapted` against the model's
UTF-8 decoder `decodeAt`, and the character-class predicates against the model's
`isWS`, `isDigitC`, `isUnitC`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ x, m = .ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((spec_vis e k).mp (hm ▸ h))

/-! ### Model-side decoding facts -/

theorem decodeAt_eq_nil {l : List Nat} {o : Nat} (h : decodeAt l o = some []) : l = [] := by
  match l with
  | [] => rfl
  | b :: rest =>
    unfold decodeAt at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> simp_all

theorem decodeAt_cons_off {l : List Nat} {o c o' : Nat} {r : Chars}
    (h : decodeAt l o = some ((c, o') :: r)) : o' = o := by
  match l with
  | [] => simp [decodeAt] at h
  | b :: rest =>
    unfold decodeAt at h
    split_ifs at h <;> (try split at h) <;> (try split_ifs at h) <;> simp_all

/-- `cs` is the decoded remainder of `s` from byte position `p`. -/
def At (s : Slice U8) (p : Nat) (cs : Chars) : Prop :=
  p ≤ s.length ∧ decodeAt ((bytes s).drop p) p = some cs

theorem At_off {s : Slice U8} {p : Nat} {cs : Chars} (h : At s p cs) :
    offAt s.length cs = p := by
  obtain ⟨hle, hd⟩ := h
  cases cs with
  | nil =>
    have := decodeAt_eq_nil hd
    have hl := congrArg List.length this
    simp [Slice.length] at hl hle ⊢
    simp [offAt]; omega
  | cons hd' tl =>
    obtain ⟨c, o⟩ := hd'
    simp [offAt, decodeAt_cons_off hd]

theorem At_start {s : Slice U8} (h : ValidUtf8 (bytes s)) :
    ∃ cs, At s 0 cs ∧ decodeAt (bytes s) 0 = some cs := by
  unfold ValidUtf8 at h
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.mp h
  exact ⟨cs, ⟨by omega, by simpa using hcs⟩, hcs⟩

/-! ### Bit arithmetic of the decoder -/

theorem or_mul_pow (a b k : Nat) (hb : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb]

theorem and31 (x : Nat) : x &&& 31 = x % 32 := Nat.and_two_pow_sub_one_eq_mod x 5
theorem and63 (x : Nat) : x &&& 63 = x % 64 := Nat.and_two_pow_sub_one_eq_mod x 6
theorem and15 (x : Nat) : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
theorem and7 (x : Nat) : x &&& 7 = x % 8 := Nat.and_two_pow_sub_one_eq_mod x 3

theorem dec2 (b0 b1 : Nat) :
    (b0 % 32 * 2 ^ 6 % 4294967296) ||| (b1 % 64) = b0 % 32 * 64 + b1 % 64 := by
  have h1 : b0 % 32 * 2 ^ 6 % 4294967296 = b0 % 32 * 2 ^ 6 := Nat.mod_eq_of_lt (by omega)
  rw [h1, or_mul_pow _ _ 6 (by omega)]; rfl

theorem dec3 (b0 b1 b2 : Nat) :
    ((b0 % 16 * 2 ^ 12 % 4294967296) ||| (b1 % 64 * 2 ^ 6 % 4294967296)) ||| (b2 % 64) =
      b0 % 16 * 4096 + b1 % 64 * 64 + b2 % 64 := by
  have h1 : b0 % 16 * 2 ^ 12 % 4294967296 = b0 % 16 * 2 ^ 12 := Nat.mod_eq_of_lt (by omega)
  have h2 : b1 % 64 * 2 ^ 6 % 4294967296 = b1 % 64 * 2 ^ 6 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, or_mul_pow _ _ 12 (by omega)]
  have h3 : b0 % 16 * 2 ^ 12 + b1 % 64 * 2 ^ 6 = (b0 % 16 * 64 + b1 % 64) * 2 ^ 6 := by ring
  rw [h3, or_mul_pow _ _ 6 (by omega)]; ring

theorem dec4 (b0 b1 b2 b3 : Nat) :
    (((b0 % 8 * 2 ^ 18 % 4294967296) ||| (b1 % 64 * 2 ^ 12 % 4294967296)) |||
        (b2 % 64 * 2 ^ 6 % 4294967296)) ||| (b3 % 64) =
      b0 % 8 * 262144 + b1 % 64 * 4096 + b2 % 64 * 64 + b3 % 64 := by
  have h1 : b0 % 8 * 2 ^ 18 % 4294967296 = b0 % 8 * 2 ^ 18 := Nat.mod_eq_of_lt (by omega)
  have h2 : b1 % 64 * 2 ^ 12 % 4294967296 = b1 % 64 * 2 ^ 12 := Nat.mod_eq_of_lt (by omega)
  have h3 : b2 % 64 * 2 ^ 6 % 4294967296 = b2 % 64 * 2 ^ 6 := Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3, or_mul_pow _ _ 18 (by omega)]
  have h4 : b0 % 8 * 2 ^ 18 + b1 % 64 * 2 ^ 12 = (b0 % 8 * 64 + b1 % 64) * 2 ^ 12 := by ring
  rw [h4, or_mul_pow _ _ 12 (by omega)]
  have h6 : (b0 % 8 * 64 + b1 % 64) * 2 ^ 12 + b2 % 64 * 2 ^ 6 =
      ((b0 % 8 * 64 + b1 % 64) * 64 + b2 % 64) * 2 ^ 6 := by ring
  rw [h6, or_mul_pow _ _ 6 (by omega)]; ring

/-! ### List helpers -/

theorem drop_cons_get {l : List Nat} {p b : Nat} {t : List Nat} (h : l.drop p = b :: t) :
    l[p]? = some b ∧ l.drop (p + 1) = t := by
  constructor
  · have := congrArg (·[0]?) h
    simpa [List.getElem?_drop] using this
  · rw [← List.drop_drop, h]; simp

theorem bytes_get {s : Slice U8} {p b : Nat} (h : (bytes s)[p]? = some b) (hp : p < s.length) :
    (s.val[p]'(by simpa [Slice.length] using hp)).val = b := by
  have hp' : p < s.val.length := by simpa [Slice.length] using hp
  simp [bytes, List.getElem?_eq_getElem hp'] at h
  exact h

theorem drop_len_lt {s : Slice U8} {p b : Nat} {t : List Nat} (h : (bytes s).drop p = b :: t) :
    p + t.length + 1 = s.length := by
  have := congrArg List.length h
  simp [Slice.length] at this ⊢; omega

/-- The four well-formed shapes of a decoding step (Unicode Table 3-7). -/
theorem decodeAt_cons_cases {b o : Nat} {t : List Nat} {cs : Chars}
    (h : decodeAt (b :: t) o = some cs) :
    (b < 0x80 ∧ ∃ rest, cs = (b, o) :: rest ∧ decodeAt t (o + 1) = some rest) ∨
    (0xC2 ≤ b ∧ b ≤ 0xDF ∧ ∃ c1 r rest, t = c1 :: r ∧ isCont c1 ∧
      cs = ((b % 32) * 64 + c1 % 64, o) :: rest ∧ decodeAt r (o + 2) = some rest) ∨
    (0xE0 ≤ b ∧ b ≤ 0xEF ∧ ∃ c1 c2 r rest, t = c1 :: c2 :: r ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧ isCont c2 ∧
      cs = ((b % 16) * 4096 + (c1 % 64) * 64 + c2 % 64, o) :: rest ∧ decodeAt r (o + 3) = some rest) ∨
    (0xF0 ≤ b ∧ b ≤ 0xF4 ∧ ∃ c1 c2 c3 r rest, t = c1 :: c2 :: c3 :: r ∧ 0x80 ≤ c1 ∧ c1 ≤ 0xBF ∧
      isCont c2 ∧ isCont c3 ∧
      cs = ((b % 8) * 262144 + (c1 % 64) * 4096 + (c2 % 64) * 64 + c3 % 64, o) :: rest ∧
      decodeAt r (o + 4) = some rest) := by
  unfold decodeAt at h
  by_cases h1 : b < 0x80
  · simp only [h1, ite_true] at h
    obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
    exact Or.inl ⟨h1, rest, rfl, hr⟩
  simp only [h1, ite_false] at h
  by_cases h2 : 0xC2 ≤ b ∧ b ≤ 0xDF
  · simp only [h2, and_self, ite_true] at h
    match t, h with
    | [], h => simp at h
    | c1 :: r, h =>
      simp only at h
      split_ifs at h with hc
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      exact Or.inr (Or.inl ⟨h2.1, h2.2, c1, r, rest, rfl, hc, rfl, hr⟩)
  simp only [h2, ite_false] at h
  by_cases h3 : 0xE0 ≤ b ∧ b ≤ 0xEF
  · simp only [h3, and_self, ite_true] at h
    match t, h with
    | [], h => simp at h
    | [_], h => simp at h
    | c1 :: c2 :: r, h =>
      simp only at h
      by_cases hc : (if b = 0xE0 then 0xA0 else 0x80) ≤ c1 ∧ c1 ≤ (if b = 0xED then 0x9F else 0xBF) ∧
          isCont c2
      swap
      · simp [hc] at h
      simp only [hc, and_self, ↓reduceIte] at h
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      refine Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2, c1, c2, r, rest, rfl, ?_, ?_, hc.2.2, rfl, hr⟩))
      · have := hc.1; split_ifs at this <;> omega
      · have := hc.2.1; split_ifs at this <;> omega
  simp only [h3, ite_false] at h
  by_cases h4 : 0xF0 ≤ b ∧ b ≤ 0xF4
  · simp only [h4, and_self, ite_true] at h
    match t, h with
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], h => simp at h
    | c1 :: c2 :: c3 :: r, h =>
      simp only at h
      by_cases hc : (if b = 0xF0 then 0x90 else 0x80) ≤ c1 ∧ c1 ≤ (if b = 0xF4 then 0x8F else 0xBF) ∧
          isCont c2 ∧ isCont c3
      swap
      · simp [hc] at h
      simp only [hc, and_self, ↓reduceIte] at h
      obtain ⟨rest, hr, rfl⟩ := Option.map_eq_some_iff.mp h
      refine Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2, c1, c2, c3, r, rest, rfl, ?_, ?_, hc.2.2.1, hc.2.2.2, rfl, hr⟩))
      · have := hc.1; split_ifs at this <;> omega
      · have := hc.2.1; split_ifs at this <;> omega
  simp only [h4, ite_false] at h
  simp at h

/-! ### `next_char_adapted` -/

/-- One decoding step: on a decoded remainder, `next_char_adapted` returns the
scalar value of the head character and the position of the decoded tail. -/
theorem next_char_spec (s : Slice U8) (p : Usize) (cs : Chars) (h : At s p.val cs) :
    duration.next_char_adapted s p ⦃ r =>
      match cs with
      | [] => r = none
      | (c, _) :: rest => ∃ c' p', r = some (c', p') ∧ c'.val = c ∧ p.val < p'.val ∧ At s p'.val rest ⦄ := by
  obtain ⟨hle, hd⟩ := h
  by_cases hge : p.val = s.length
  · have : (bytes s).drop p.val = [] := by simp [hge, Slice.length]
    rw [this] at hd
    simp [decodeAt] at hd
    subst hd
    unfold duration.next_char_adapted
    have : p ≥ Slice.len s := by scalar_tac
    simp [this]
  have hp : p.val < s.length := by omega
  obtain ⟨b, t, hbt⟩ : ∃ b t, (bytes s).drop p.val = b :: t := by
    cases hdr : (bytes s).drop p.val with
    | nil => have := congrArg List.length hdr; simp [Slice.length] at this hp; omega
    | cons b t => exact ⟨b, t, rfl⟩
  have hlen := drop_len_lt hbt
  obtain ⟨hb0, hdt⟩ := drop_cons_get hbt
  have hbv := bytes_get hb0 hp
  rw [hbt] at hd
  have hnot : ¬ p ≥ Slice.len s := by scalar_tac
  unfold duration.next_char_adapted
  simp only [hnot, ite_false]
  apply spec_bind (Slice.index_usize_spec s p hp); intro x hx
  have hxv : x.val = b := by rw [hx]; exact hbv
  have hcast : (UScalar.cast UScalarTy.U32 x).val = b := by rw [U8.cast_U32_val_eq]; exact hxv
  simp only [lift, Std.bind_ok]
  rcases decodeAt_cons_cases hd with
    ⟨hb, rest, rfl, hrest⟩ |
    ⟨hb1, hb2, c1, r, rest, rfl, hc1, rfl, hrest⟩ |
    ⟨hb1, hb2, c1, c2, r, rest, rfl, hc1a, hc1b, hc2, rfl, hrest⟩ |
    ⟨hb1, hb2, c1, c2, c3, r, rest, rfl, hc1a, hc1b, hc2, hc3, rfl, hrest⟩
  · have hlt : UScalar.cast UScalarTy.U32 x < 128#u32 := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hmax : s.val.length ≤ Usize.max := s.property
    have hp' : p.val < s.val.length := hp
    step as ⟨i2, hi2⟩
    refine ⟨_, i2, rfl, hcast, by scalar_tac, by scalar_tac, ?_⟩
    rw [hi2, hdt]; exact hrest
  · have hlt : ¬ UScalar.cast UScalarTy.U32 x < 128#u32 := by scalar_tac
    have hlt2 : UScalar.cast UScalarTy.U32 x < 224#u32 := by scalar_tac
    simp only [hlt, hlt2, ↓reduceIte]
    have hmax : s.val.length ≤ Usize.max := s.property
    have hp' : p.val < s.val.length := hp
    obtain ⟨hc1g, hdr⟩ := drop_cons_get hdt
    simp only [List.length_cons] at hlen
    step as ⟨i2, hi2⟩
    have hi2l : i2.val < s.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec s i2 hi2l); intro y hy
    have hyv : y.val = c1 := by rw [hy]; exact bytes_get (by rw [hi2]; exact hc1g) hi2l
    step*
    refine ⟨_, _, rfl, ?_, by scalar_tac, by scalar_tac, ?_⟩
    · have := dec2 b c1
      simp only [UScalar.val_or, UScalar.val_and, i5_post, hcast, U8.cast_U32_val_eq, hyv]
      simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq] at this ⊢
      simpa [and31, and63, Nat.shiftLeft_eq] using this
    · rw [i8_post, show p.val + 2 = p.val + 1 + 1 by omega, hdr]; exact hrest
  · have hlt : ¬ UScalar.cast UScalarTy.U32 x < 128#u32 := by scalar_tac
    have hlt2 : ¬ UScalar.cast UScalarTy.U32 x < 224#u32 := by scalar_tac
    have hlt3 : UScalar.cast UScalarTy.U32 x < 240#u32 := by scalar_tac
    simp only [hlt, hlt2, hlt3, ↓reduceIte]
    have hmax : s.val.length ≤ Usize.max := s.property
    have hp' : p.val < s.val.length := hp
    obtain ⟨hc1g, hdr⟩ := drop_cons_get hdt
    obtain ⟨hc2g, hdr2⟩ := drop_cons_get hdr
    simp only [List.length_cons] at hlen
    step as ⟨i2, hi2⟩
    have hi2l : i2.val < s.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec s i2 hi2l); intro y hy
    have hyv : y.val = c1 := by rw [hy]; exact bytes_get (by rw [hi2]; exact hc1g) hi2l
    step as ⟨i4, hi4⟩
    have hi4l : i4.val < s.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec s i4 hi4l); intro z hz
    have hzv : z.val = c2 := by
      rw [hz]; exact bytes_get (by rw [hi4, show p.val + 2 = p.val + 1 + 1 by omega]; exact hc2g) hi4l
    step*
    refine ⟨_, _, rfl, ?_, by scalar_tac, by scalar_tac, ?_⟩
    · have := dec3 b c1 c2
      simp only [UScalar.val_or, UScalar.val_and, i7_post, i9_post, UScalar.val_and, hcast,
        U8.cast_U32_val_eq, hyv, hzv]
      simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq] at this ⊢
      simpa [and15, and63, Nat.shiftLeft_eq] using this
    · rw [i13_post, show p.val + 3 = p.val + 1 + 1 + 1 by omega, hdr2,
        show p.val + 1 + 1 + 1 = p.val + 3 by omega]
      exact hrest
  · have hlt : ¬ UScalar.cast UScalarTy.U32 x < 128#u32 := by scalar_tac
    have hlt2 : ¬ UScalar.cast UScalarTy.U32 x < 224#u32 := by scalar_tac
    have hlt3 : ¬ UScalar.cast UScalarTy.U32 x < 240#u32 := by scalar_tac
    simp only [hlt, hlt2, hlt3, ↓reduceIte]
    have hmax : s.val.length ≤ Usize.max := s.property
    have hp' : p.val < s.val.length := hp
    obtain ⟨hc1g, hdr⟩ := drop_cons_get hdt
    obtain ⟨hc2g, hdr2⟩ := drop_cons_get hdr
    obtain ⟨hc3g, hdr3⟩ := drop_cons_get hdr2
    simp only [List.length_cons] at hlen
    step as ⟨i2, hi2⟩
    have hi2l : i2.val < s.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec s i2 hi2l); intro y hy
    have hyv : y.val = c1 := by rw [hy]; exact bytes_get (by rw [hi2]; exact hc1g) hi2l
    step as ⟨i4, hi4⟩
    have hi4l : i4.val < s.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec s i4 hi4l); intro z hz
    have hzv : z.val = c2 := by
      rw [hz]; exact bytes_get (by rw [hi4, show p.val + 2 = p.val + 1 + 1 by omega]; exact hc2g) hi4l
    step as ⟨i6, hi6⟩
    have hi6l : i6.val < s.length := by scalar_tac
    apply spec_bind (Slice.index_usize_spec s i6 hi6l); intro w hw
    have hwv : w.val = c3 := by
      rw [hw]; exact bytes_get (by rw [hi6, show p.val + 3 = p.val + 1 + 1 + 1 by omega]; exact hc3g) hi6l
    step*
    refine ⟨_, _, rfl, ?_, by scalar_tac, by scalar_tac, ?_⟩
    · have := dec4 b c1 c2 c3
      simp only [UScalar.val_or, UScalar.val_and, i9_post, i11_post, i14_post, hcast,
        U8.cast_U32_val_eq, hyv, hzv, hwv]
      simp only [U32.size, U32.numBits, UScalarTy.U32_numBits_eq] at this ⊢
      simpa [and7, and63, Nat.shiftLeft_eq] using this
    · rw [i18_post, show p.val + 4 = p.val + 1 + 1 + 1 + 1 by omega, hdr3,
        show p.val + 1 + 1 + 1 + 1 = p.val + 4 by omega]
      exact hrest

/-! ### Character classes -/

theorem isWS_iff (c : Nat) : isWS c = true ↔
    (c = 32 ∨ (9 ≤ c ∧ c ≤ 13) ∨ c = 133 ∨ c = 160 ∨ c = 5760 ∨ (8192 ≤ c ∧ c ≤ 8202) ∨
      c = 8232 ∨ c = 8233 ∨ c = 8239 ∨ c = 8287 ∨ c = 12288) := by
  unfold isWS
  rw [List.contains_iff_mem]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  scalar_tac

theorem is_digit_eq (c : U32) : duration.is_digit_adapted c = .ok (isDigitC c.val) := by
  unfold duration.is_digit_adapted isDigitC
  by_cases h1 : 48#u32 ≤ c
  · have : (48 ≤ c.val) := by scalar_tac
    by_cases h2 : c ≤ 57#u32
    · have : c.val ≤ 57 := by scalar_tac
      simp [*]
    · have : ¬ c.val ≤ 57 := by scalar_tac
      simp [*]
  · have : ¬ (48 ≤ c.val) := by scalar_tac
    simp [*]

theorem ite_ok_ok {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then Result.ok a else Result.ok b) = Result.ok (if p then a else b) := by split <;> rfl

theorem ite_prop_or (p a b : Prop) [Decidable p] : (if p then a else b) ↔ (p ∧ a) ∨ (¬p ∧ b) := by
  by_cases h : p <;> simp [h]

theorem is_whitespace_eq (c : U32) : duration.is_whitespace_adapted c = .ok (isWS c.val) := by
  unfold duration.is_whitespace_adapted
  simp only [ite_ok_ok]
  apply congrArg
  rw [Bool.eq_iff_iff, isWS_iff]
  simp only [Bool.ite_eq_true_distrib, ite_prop_or, decide_eq_true_eq, UScalar.eq_equiv,
    UScalar.le_equiv]
  scalar_tac

theorem is_unit_char_eq (c : U32) : duration.is_unit_char_adapted c = .ok (isUnitC c.val) := by
  unfold duration.is_unit_char_adapted
  simp only [ite_ok_ok]
  apply congrArg
  rw [Bool.eq_iff_iff]
  simp only [isUnitC, Bool.ite_eq_true_distrib, ite_prop_or, decide_eq_true_eq, UScalar.eq_equiv,
    UScalar.le_equiv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  scalar_tac

end HumantimeProofs
