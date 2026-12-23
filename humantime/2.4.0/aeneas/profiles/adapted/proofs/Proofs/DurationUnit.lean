import Proofs.DurationScan
import Proofs.TimestampHelpers

/-! Duration parser, unit words: the bytes of a scanned unit word, and
`unit_from_bytes_adapted` against the model's `lookupUnit`. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

/-! ### UTF-8 encoding of unit characters -/

def enc1 (c : Nat) : List Nat := if c < 128 then [c] else [0xC2, c]
def encW (w : List Nat) : List Nat := w.flatMap enc1
def UnitChars (w : List Nat) : Prop := ∀ c ∈ w, isUnitC c = true

theorem unitC_cases {c : Nat} (h : isUnitC c = true) : c < 128 ∨ c = 181 := by
  simp only [isUnitC, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  omega

theorem encW_inj : ∀ (w1 w2 : List Nat), UnitChars w1 → UnitChars w2 → encW w1 = encW w2 → w1 = w2
  | [], [], _, _, _ => rfl
  | [], b :: r, _, _, h => by
    simp [encW, enc1] at h; split_ifs at h <;> simp at h
  | a :: r, [], _, _, h => by
    simp [encW, enc1] at h; split_ifs at h <;> simp at h
  | a :: r1, b :: r2, h1, h2, h => by
    have ha := unitC_cases (h1 a (by simp))
    have hb := unitC_cases (h2 b (by simp))
    have ih := encW_inj r1 r2 (fun c hc => h1 c (by simp [hc])) (fun c hc => h2 c (by simp [hc]))
    simp only [encW, List.flatMap_cons] at h
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · simp only [enc1, ha, hb, ↓reduceIte, List.singleton_append, List.cons.injEq] at h
      rw [h.1, ih h.2]
    · subst hb; simp only [enc1, ha, ↓reduceIte] at h; simp at h; omega
    · subst ha; simp only [enc1, hb, ↓reduceIte] at h; simp at h; omega
    · subst ha; subst hb; simp only [enc1] at h; simp at h; rw [ih h]

/-- A decoded character of value at most 181 is one byte, or the two-byte
form `C2 xx`. -/
theorem decodeAt_cons_small {b o c o' : Nat} {t : List Nat} {rest : Chars}
    (h : decodeAt (b :: t) o = some ((c, o') :: rest)) (hc : c ≤ 181) :
    (b < 0x80 ∧ c = b ∧ decodeAt t (o + 1) = some rest) ∨
    (b = 0xC2 ∧ ∃ r, t = c :: r ∧ 128 ≤ c ∧ decodeAt r (o + 2) = some rest) := by
  unfold decodeAt at h
  by_cases h1 : b < 0x80
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨rest', hr, he⟩ := Option.map_eq_some_iff.mp h
    simp at he; obtain ⟨rfl, -, rfl⟩ := he
    exact Or.inl ⟨h1, rfl, hr⟩
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : 0xC2 ≤ b ∧ b ≤ 0xDF
  · simp only [h2, and_self, ↓reduceIte] at h
    match t, h with
    | [], h => simp at h
    | c1 :: r, h =>
      simp only at h
      by_cases hc1 : isCont c1 = true
      · simp only [hc1, ↓reduceIte] at h
        obtain ⟨rest', hr, he⟩ := Option.map_eq_some_iff.mp h
        simp at he; obtain ⟨hv, -, rfl⟩ := he
        simp only [isCont, Bool.and_eq_true, decide_eq_true_eq] at hc1
        have hb : b = 0xC2 := by omega
        have hcc : c1 = c := by omega
        subst hcc
        exact Or.inr ⟨hb, r, rfl, by omega, hr⟩
      · simp [hc1] at h
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : 0xE0 ≤ b ∧ b ≤ 0xEF
  · simp only [h3, and_self, ↓reduceIte] at h
    match t, h with
    | [], h => simp at h
    | [_], h => simp at h
    | c1 :: c2 :: r, h =>
      simp only at h
      by_cases hcc : (if b = 0xE0 then 0xA0 else 0x80) ≤ c1 ∧ c1 ≤ (if b = 0xED then 0x9F else 0xBF) ∧
          isCont c2
      swap
      · simp [hcc] at h
      simp only [hcc, and_self, ↓reduceIte] at h
      obtain ⟨rest', hr, he⟩ := Option.map_eq_some_iff.mp h
      simp at he; obtain ⟨hv, -, -⟩ := he
      have h1 := hcc.1
      have h2 := hcc.2.1
      split_ifs at h1 h2 <;> omega
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : 0xF0 ≤ b ∧ b ≤ 0xF4
  · simp only [h4, and_self, ↓reduceIte] at h
    match t, h with
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], h => simp at h
    | c1 :: c2 :: c3 :: r, h =>
      simp only at h
      by_cases hcc : (if b = 0xF0 then 0x90 else 0x80) ≤ c1 ∧ c1 ≤ (if b = 0xF4 then 0x8F else 0xBF) ∧
          isCont c2 ∧ isCont c3
      swap
      · simp [hcc] at h
      simp only [hcc, and_self, ↓reduceIte] at h
      obtain ⟨rest', hr, he⟩ := Option.map_eq_some_iff.mp h
      simp at he; obtain ⟨hv, -, -⟩ := he
      have h1 := hcc.1
      have h2 := hcc.2.1
      split_ifs at h1 h2 <;> omega
  simp only [h4, ↓reduceIte] at h
  simp at h

/-- The bytes of a scanned unit word: from a decoded position, the unit-character
prefix is encoded by `encW`, and the rest starts at the decoded position of the
remainder. -/
theorem unit_word (s : Slice U8) : ∀ (cs : Chars) (p : Nat), At s p cs →
    ∃ q, At s q (cs.dropWhile (fun x => isUnitC x.1)) ∧
      (bytes s).drop p = encW ((cs.takeWhile (fun x => isUnitC x.1)).map (·.1)) ++ (bytes s).drop q ∧
      UnitChars ((cs.takeWhile (fun x => isUnitC x.1)).map (·.1))
  | [], p, h => ⟨p, by simpa using h, by simp [encW], by simp [UnitChars]⟩
  | (c, o) :: rest, p, h => by
    by_cases hu : isUnitC c = true
    · obtain ⟨hle, hd⟩ := h
      have hp : p < s.length := by
        by_contra hc
        have : (bytes s).drop p = [] := by simp [Slice.length] at hc ⊢; omega
        rw [this] at hd; simp [decodeAt] at hd
      obtain ⟨b, t, hbt⟩ : ∃ b t, (bytes s).drop p = b :: t := by
        cases hdr : (bytes s).drop p with
        | nil => have := congrArg List.length hdr; simp [Slice.length] at this hp; omega
        | cons b t => exact ⟨b, t, rfl⟩
      rw [hbt] at hd
      have hlen := drop_len_lt hbt
      obtain ⟨-, hdt⟩ := drop_cons_get hbt
      have h181 : c ≤ 181 := by rcases unitC_cases hu with h | h <;> omega
      rcases decodeAt_cons_small hd h181 with ⟨hb, rfl, hr⟩ | ⟨rfl, r, rfl, hc128, hr⟩
      · obtain ⟨q, hq, hdrop, hU⟩ := unit_word s rest (p + 1) ⟨by omega, by rw [hdt]; exact hr⟩
        refine ⟨q, by simpa [List.dropWhile, hu] using hq, ?_, ?_⟩
        · simp only [List.takeWhile, hu, List.map_cons, encW, List.flatMap_cons]
          rw [hbt, ← hdt, hdrop]; simp [enc1, hb, encW]
        · intro x hx; simp [List.takeWhile, hu] at hx
          rcases hx with rfl | hx
          · exact hu
          · exact hU x (by simpa using hx)
      · obtain ⟨-, hdr⟩ := drop_cons_get hdt
        simp only [List.length_cons] at hlen
        obtain ⟨q, hq, hdrop, hU⟩ := unit_word s rest (p + 2) ⟨by omega, by
          rw [show p + 2 = p + 1 + 1 by omega, hdr]; exact hr⟩
        refine ⟨q, by simpa [List.dropWhile, hu] using hq, ?_, ?_⟩
        · simp only [List.takeWhile, hu, List.map_cons, encW, List.flatMap_cons]
          rw [hbt, ← hdr, show p + 1 + 1 = p + 2 by omega, hdrop]
          simp [enc1, show ¬ c < 128 by omega, encW]
        · intro x hx; simp [List.takeWhile, hu] at hx
          rcases hx with rfl | hx
          · exact hu
          · exact hU x (by simpa using hx)
    · exact ⟨p, by simpa [List.dropWhile, hu] using h, by simp [List.takeWhile, hu, encW],
        by simp [List.takeWhile, hu, UnitChars]⟩

/-! ### Unit lookup -/

def grpLookup {α : Type} : List (List (List Nat) × α) → List Nat → Option α
  | [], _ => none
  | (ks, v) :: gs, w => if w ∈ ks then some v else grpLookup gs w

/-- The specification's unit table, grouped by unit (same order). -/
def unitGroups : List (List (List Nat) × UnitK) :=
  [([[110, 97, 110, 111, 115], [110, 115, 101, 99], [110, 115]], .ns),
   ([[117, 115, 101, 99], [117, 115], [181, 115]], .us),
   ([[109, 105, 108, 108, 105, 115], [109, 115, 101, 99], [109, 115]], .ms),
   ([[115, 101, 99, 111, 110, 100, 115], [115, 101, 99, 111, 110, 100], [115, 101, 99, 115], [115, 101, 99], [115]], .s),
   ([[109, 105, 110, 117, 116, 101, 115], [109, 105, 110, 117, 116, 101], [109, 105, 110], [109, 105, 110, 115], [109]], .min),
   ([[104, 111, 117, 114, 115], [104, 111, 117, 114], [104, 114], [104, 114, 115], [104]], .h),
   ([[100, 97, 121, 115], [100, 97, 121], [100]], .d),
   ([[119, 101, 101, 107, 115], [119, 101, 101, 107], [119, 107], [119, 107, 115], [119]], .w),
   ([[109, 111, 110, 116, 104, 115], [109, 111, 110, 116, 104], [77]], .mo),
   ([[121, 101, 97, 114, 115], [121, 101, 97, 114], [121, 114], [121, 114, 115], [121]], .y)]

theorem unitTable_eq : unitTable = unitGroups.flatMap (fun g => g.1.map (·, g.2)) := by
  decide +kernel

theorem find_map_pair {α : Type} (ks : List (List Nat)) (v : α) (w : List Nat) :
    (ks.map (·, v)).find? (·.1 == w) = if w ∈ ks then some (w, v) else none := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.find?_cons, ih, List.mem_cons]
    by_cases h : k = w
    · subst h; simp
    · have : (k == w) = false := by simpa using h
      simp only [this]
      by_cases h2 : w ∈ ks
      · simp [h2]
      · simp [h2, Ne.symm h]

theorem find_flat {α : Type} (gs : List (List (List Nat) × α)) (w : List Nat) :
    ((gs.flatMap (fun g => g.1.map (·, g.2))).find? (·.1 == w)).map (·.2) = grpLookup gs w := by
  induction gs with
  | nil => simp [grpLookup]
  | cons g gs ih =>
    obtain ⟨ks, v⟩ := g
    simp only [List.flatMap_cons, List.find?_append, find_map_pair, grpLookup]
    by_cases h : w ∈ ks
    · simp [h]
    · simp only [h, ↓reduceIte, Option.none_or]; exact ih

theorem lookupUnit_eq (w : List Nat) : lookupUnit w = grpLookup unitGroups w := by
  unfold lookupUnit; rw [unitTable_eq, find_flat]

def unitCode : UnitK → U8
  | .ns => 0#u8 | .us => 1#u8 | .ms => 2#u8 | .s => 3#u8 | .min => 4#u8
  | .h => 5#u8 | .d => 6#u8 | .w => 7#u8 | .mo => 8#u8 | .y => 9#u8

/-- The release's byte table (the generated literals), grouped as dispatched. -/
def byteGroups : List (List (List Nat) × U8) :=
  [([[110, 97, 110, 111, 115], [110, 115, 101, 99], [110, 115]], 0#u8),
   ([[117, 115, 101, 99], [117, 115], [194, 181, 115]], 1#u8),
   ([[109, 105, 108, 108, 105, 115], [109, 115, 101, 99], [109, 115]], 2#u8),
   ([[115, 101, 99, 111, 110, 100, 115], [115, 101, 99, 111, 110, 100], [115, 101, 99, 115], [115, 101, 99], [115]], 3#u8),
   ([[109, 105, 110, 117, 116, 101, 115], [109, 105, 110, 117, 116, 101], [109, 105, 110], [109, 105, 110, 115], [109]], 4#u8),
   ([[104, 111, 117, 114, 115], [104, 111, 117, 114], [104, 114], [104, 114, 115], [104]], 5#u8),
   ([[100, 97, 121, 115], [100, 97, 121], [100]], 6#u8),
   ([[119, 101, 101, 107, 115], [119, 101, 101, 107], [119, 107], [119, 107, 115], [119]], 7#u8),
   ([[109, 111, 110, 116, 104, 115], [109, 111, 110, 116, 104], [77]], 8#u8),
   ([[121, 101, 97, 114, 115], [121, 101, 97, 114], [121, 114], [121, 114, 115], [121]], 9#u8)]

theorem byteGroups_eq : byteGroups = unitGroups.map (fun g => (g.1.map encW, unitCode g.2)) := by
  decide +kernel

theorem unitGroups_unit : ∀ g ∈ unitGroups, ∀ k ∈ g.1, UnitChars k := by
  unfold UnitChars; decide +kernel

theorem encW_mem {ks : List (List Nat)} {w : List Nat} (hk : ∀ k ∈ ks, UnitChars k) (hw : UnitChars w) :
    encW w ∈ ks.map encW ↔ w ∈ ks := by
  constructor
  · intro h; obtain ⟨k, hk', he⟩ := List.mem_map.mp h
    rw [encW_inj k w (hk k hk') hw he] at hk'; exact hk'
  · intro h; exact List.mem_map.mpr ⟨w, h, rfl⟩

theorem grpLookup_enc {α β : Type} (gs : List (List (List Nat) × α)) (f : α → β) (w : List Nat)
    (hw : UnitChars w) (hk : ∀ g ∈ gs, ∀ k ∈ g.1, UnitChars k) :
    grpLookup (gs.map (fun g => (g.1.map encW, f g.2))) (encW w) = (grpLookup gs w).map f := by
  induction gs with
  | nil => simp [grpLookup]
  | cons g gs ih =>
    obtain ⟨ks, v⟩ := g
    simp only [List.map_cons, grpLookup]
    have hk' := hk (ks, v) (by simp)
    by_cases h : w ∈ ks
    · have h' := (encW_mem hk' hw).mpr h; simp [h, h']
    · have h' : encW w ∉ ks.map encW := fun x => h ((encW_mem hk' hw).mp x)
      simp only [h, h', ↓reduceIte]
      exact ih (fun g hg => hk g (by simp [hg]))

theorem bytes_eq_ok (a b : Slice U8) :
    duration.bytes_eq_adapted a b = .ok (decide (bytes a = bytes b)) := by
  obtain ⟨x, hx, hp⟩ := ok_of_spec (bytes_eq_spec a b); rw [hx, hp]

theorem lit_bytes {n : Usize} (l : List U8) (h : l.length = n.val) :
    bytes (Array.to_slice (Array.make n l h)) = l.map (·.val) := by
  simp [bytes, Array.to_slice, Array.make_val]

macro "unit_is_tac" : tactic => `(tactic| (
  simp only [lift, Std.bind_ok, bytes_eq_ok, lit_bytes, List.map_cons, List.map_nil]
  try simp only [ite_ok_ok]
  apply congrArg
  rw [Bool.eq_iff_iff]
  simp only [Bool.ite_eq_true_distrib, ite_prop_or, decide_eq_true_eq]
  simp only [and_true]
  simp
  try tauto))

theorem unit_is_ns_eq (u : Slice U8) : duration.unit_is_ns_adapted u = .ok (decide (bytes u = [110, 97, 110, 111, 115] ∨ bytes u = [110, 115, 101, 99] ∨ bytes u = [110, 115])) := by
  unfold duration.unit_is_ns_adapted
  unit_is_tac

theorem unit_is_us_eq (u : Slice U8) : duration.unit_is_us_adapted u = .ok (decide (bytes u = [117, 115, 101, 99] ∨ bytes u = [117, 115] ∨ bytes u = [194, 181, 115])) := by
  unfold duration.unit_is_us_adapted
  unit_is_tac

theorem unit_is_ms_eq (u : Slice U8) : duration.unit_is_ms_adapted u = .ok (decide (bytes u = [109, 105, 108, 108, 105, 115] ∨ bytes u = [109, 115, 101, 99] ∨ bytes u = [109, 115])) := by
  unfold duration.unit_is_ms_adapted
  unit_is_tac

theorem unit_is_sec_eq (u : Slice U8) : duration.unit_is_sec_adapted u = .ok (decide (bytes u = [115, 101, 99, 111, 110, 100, 115] ∨ bytes u = [115, 101, 99, 111, 110, 100] ∨ bytes u = [115, 101, 99, 115] ∨ bytes u = [115, 101, 99] ∨ bytes u = [115])) := by
  unfold duration.unit_is_sec_adapted
  unit_is_tac

theorem unit_is_min_eq (u : Slice U8) : duration.unit_is_min_adapted u = .ok (decide (bytes u = [109, 105, 110, 117, 116, 101, 115] ∨ bytes u = [109, 105, 110, 117, 116, 101] ∨ bytes u = [109, 105, 110] ∨ bytes u = [109, 105, 110, 115] ∨ bytes u = [109])) := by
  unfold duration.unit_is_min_adapted
  unit_is_tac

theorem unit_is_hour_eq (u : Slice U8) : duration.unit_is_hour_adapted u = .ok (decide (bytes u = [104, 111, 117, 114, 115] ∨ bytes u = [104, 111, 117, 114] ∨ bytes u = [104, 114] ∨ bytes u = [104, 114, 115] ∨ bytes u = [104])) := by
  unfold duration.unit_is_hour_adapted
  unit_is_tac

theorem unit_is_day_eq (u : Slice U8) : duration.unit_is_day_adapted u = .ok (decide (bytes u = [100, 97, 121, 115] ∨ bytes u = [100, 97, 121] ∨ bytes u = [100])) := by
  unfold duration.unit_is_day_adapted
  unit_is_tac

theorem unit_is_week_eq (u : Slice U8) : duration.unit_is_week_adapted u = .ok (decide (bytes u = [119, 101, 101, 107, 115] ∨ bytes u = [119, 101, 101, 107] ∨ bytes u = [119, 107] ∨ bytes u = [119, 107, 115] ∨ bytes u = [119])) := by
  unfold duration.unit_is_week_adapted
  unit_is_tac

theorem unit_is_month_eq (u : Slice U8) : duration.unit_is_month_adapted u = .ok (decide (bytes u = [109, 111, 110, 116, 104, 115] ∨ bytes u = [109, 111, 110, 116, 104] ∨ bytes u = [77])) := by
  unfold duration.unit_is_month_adapted
  unit_is_tac

theorem unit_is_year_eq (u : Slice U8) : duration.unit_is_year_adapted u = .ok (decide (bytes u = [121, 101, 97, 114, 115] ∨ bytes u = [121, 101, 97, 114] ∨ bytes u = [121, 114] ∨ bytes u = [121, 114, 115] ∨ bytes u = [121])) := by
  unfold duration.unit_is_year_adapted
  unit_is_tac

theorem unit_from_bytes_eq (u : Slice U8) :
    duration.unit_from_bytes_adapted u = .ok (grpLookup byteGroups (bytes u)) := by
  unfold duration.unit_from_bytes_adapted
  simp only [unit_is_ns_eq, unit_is_us_eq, unit_is_ms_eq, unit_is_sec_eq, unit_is_min_eq,
    unit_is_hour_eq, unit_is_day_eq, unit_is_week_eq, unit_is_month_eq, unit_is_year_eq, Std.bind_ok]
  simp only [ite_ok_ok]
  apply congrArg
  simp only [grpLookup, byteGroups, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]

/-- Unit lookup on a scanned word: the release dispatch code is the model's unit. -/
theorem unit_from_bytes_word (u : Slice U8) (w : List Nat) (hb : bytes u = encW w) (hw : UnitChars w) :
    duration.unit_from_bytes_adapted u = .ok ((lookupUnit w).map unitCode) := by
  rw [unit_from_bytes_eq, hb, byteGroups_eq, grpLookup_enc _ _ _ hw unitGroups_unit, lookupUnit_eq]

end HumantimeProofs
