import Proofs.TimestampContracts
import Proofs.FormatSanity

/-! Timestamp specification sanity obligations (`spec-draft/obligations.json`) and T1
(completeness on the canonical sub-language) for the generated parsers. -/

open Aeneas Aeneas.Std Aeneas.Std.WP

namespace HumantimeProofs
open humantime HumantimeSpec

def pre19 (sep y mo d h mi se : Nat) : List Nat :=
  digitsPad 4 y ++ [45] ++ digitsPad 2 mo ++ [45] ++ digitsPad 2 d ++ [sep] ++
  digitsPad 2 h ++ [58] ++ digitsPad 2 mi ++ [58] ++ digitsPad 2 se

def fracBytes : Option (List Nat) → List Nat
  | none => []
  | some ds => 46 :: ds.map (· + 48)

theorem tsText_eq (sep y mo d h mi se : Nat) (frac : Option (List Nat)) (off : List Nat) :
    tsText sep y mo d h mi se frac off = pre19 sep y mo d h mi se ++ (fracBytes frac ++ off) := by
  cases frac <;> simp [tsText, pre19, fracBytes]

theorem digitsPad2 (n : Nat) : digitsPad 2 n = [48 + n / 10 % 10, 48 + n % 10] := by
  simp [digitsPad]

theorem digitsPad4 (n : Nat) :
    digitsPad 4 n = [48 + n / 1000 % 10, 48 + n / 100 % 10, 48 + n / 10 % 10, 48 + n % 10] := by
  simp [digitsPad, Nat.div_div_eq_div_mul]

theorem pre19_eq (sep y mo d h mi se : Nat) :
    pre19 sep y mo d h mi se =
      [48 + y / 1000 % 10, 48 + y / 100 % 10, 48 + y / 10 % 10, 48 + y % 10, 45,
       48 + mo / 10 % 10, 48 + mo % 10, 45, 48 + d / 10 % 10, 48 + d % 10, sep,
       48 + h / 10 % 10, 48 + h % 10, 58, 48 + mi / 10 % 10, 48 + mi % 10, 58,
       48 + se / 10 % 10, 48 + se % 10] := by
  simp [pre19, digitsPad2, digitsPad4]

theorem pre19_length (sep y mo d h mi se : Nat) : (pre19 sep y mo d h mi se).length = 19 := by
  simp [pre19_eq]

theorem isDigitB_digit (n : Nat) : isDigitB (48 + n % 10) = true := by
  simp [isDigitB]; omega

theorem FieldsOK_bounds {y mo d h mi se : Nat} (hf : FieldsOK y mo d h mi se) :
    y < 10000 ∧ mo < 100 ∧ d < 100 ∧ h < 100 ∧ mi < 100 ∧ se < 100 := by
  obtain ⟨⟨_, _, hm2, _, hd2⟩, hy, hh, hmi, hse⟩ := hf
  have : daysInMonth y mo ≤ 31 := by
    unfold daysInMonth; split <;> (try split) <;> omega
  omega

theorem tsPrefix_text (seps : List Nat) (sep y mo d h mi se : Nat) (rest : List Nat)
    (hsep : sep ∈ seps) (hf : FieldsOK y mo d h mi se) :
    tsPrefix seps (pre19 sep y mo d h mi se ++ rest) = .ok (y, mo, d, h, mi, se) := by
  obtain ⟨hy, hmo, hd, hh, hmi, hse⟩ := FieldsOK_bounds hf
  unfold tsPrefix
  simp only [pre19_eq, at_, num2, digitPositions, List.cons_append, List.length_cons,
    List.getD_cons_succ, List.getD_cons_zero, List.any_cons, List.any_nil, isDigitB_digit,
    Nat.add_sub_cancel_left, Bool.not_true, Bool.false_or, Bool.or_false]
  rw [if_neg (by omega), if_neg (by simp [hsep])]
  simp only [Bool.false_eq_true, if_false]
  have e1 : (y / 1000 % 10 * 10 + y / 100 % 10) * 100 + (y / 10 % 10 * 10 + y % 10) = y := by omega
  have e2 : ∀ n, n < 100 → n / 10 % 10 * 10 + n % 10 = n := by intro n hn; omega
  rw [e1, e2 mo hmo, e2 d hd, e2 h hh, e2 mi hmi, e2 se hse]
  simp [hf]


theorem at_eq_getElem (s : List Nat) (k : Nat) (hk : k < s.length) : at_ s k = s[k] := by
  simp [at_, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

theorem tsPrefix_inv (seps s : List Nat) (y mo d h mi se : Nat)
    (hp : tsPrefix seps s = .ok (y, mo, d, h, mi, se)) :
    FieldsOK y mo d h mi se ∧ at_ s 10 ∈ seps ∧ s = pre19 (at_ s 10) y mo d h mi se ++ s.drop 19 := by
  unfold tsPrefix at hp
  split_ifs at hp with h1 h2 h3
  dsimp only at hp
  split_ifs at hp with h4
  simp only [Res.ok.injEq, Prod.mk.injEq] at hp
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hp
  refine ⟨by simpa using h4, by tauto, ?_⟩
  simp only [digitPositions, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true,
    Bool.not_eq_true', isDigitB, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
    not_le] at h3
  push_neg at h2 h3
  conv_lhs => rw [← List.take_append_drop 19 s]
  congr 1
  apply List.ext_getElem
  · simp [pre19_length]; omega
  · intro i hi1 hi2
    have hi : i < 19 := by simp at hi1; omega
    rw [List.getElem_take, ← at_eq_getElem s i (by omega)]
    simp only [num2]
    interval_cases i <;> simp only [pre19_eq, List.getElem_cons_succ, List.getElem_cons_zero, Nat.reduceAdd] <;> omega


theorem utcOffsetsStrict_eq :
    utcOffsetsStrict = [[90], [122], [43, 48, 48, 58, 48, 48], [45, 48, 48, 58, 48, 48]] := by
  decide +kernel

theorem utcOffsetsWeak_eq :
    utcOffsetsWeak = [[], [90], [122], [43, 48, 48, 58, 48, 48], [45, 48, 48, 58, 48, 48]] := by
  decide +kernel

/-- Offsets start with neither `.` nor a digit. -/
theorem off_head (off : List Nat) (h : off ∈ utcOffsetsWeak) :
    ∀ b ∈ off.head?, b ≠ 46 ∧ isDigitB b = false := by
  rw [utcOffsetsWeak_eq] at h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem digits_split (ds off : List Nat) (hd : ∀ x ∈ ds, x < 10)
    (hoff : ∀ b ∈ off.head?, isDigitB b = false) :
    (ds.map (· + 48) ++ off).takeWhile isDigitB = ds.map (· + 48) ∧
      (ds.map (· + 48) ++ off).dropWhile isDigitB = off := by
  induction ds with
  | nil =>
    cases off with
    | nil => simp
    | cons b t => have := hoff b (by simp); simp [List.takeWhile_cons, List.dropWhile_cons, this]
  | cons x t ih =>
    have hx : isDigitB (x + 48) = true := by
      have := hd x (by simp); simp [isDigitB]; omega
    obtain ⟨h1, h2⟩ := ih (fun y hy => hd y (by simp [hy]))
    simp [List.takeWhile_cons, List.dropWhile_cons, hx, h1, h2]

theorem map_sub_add (ds : List Nat) (hd : ∀ x ∈ ds, x < 10) :
    (ds.map (· + 48)).map (· - 48) = ds := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id ds]
  apply List.map_congr_left
  intro x _; simp

theorem suffixDoc_text (offs : List (List Nat)) (frac : Option (List Nat)) (off : List Nat)
    (hoff : off ∈ offs) (hw : off ∈ utcOffsetsWeak) (hfr : FracOK frac) :
    suffixDoc offs (fracBytes frac ++ off) = .ok (frac.getD []) := by
  have hh := off_head off hw
  cases frac with
  | none =>
    simp only [fracBytes, List.nil_append, Option.getD_none]
    unfold suffixDoc
    split
    · have := hh 46 (by simp); simp at this
    · simp [hoff]
  | some ds =>
    obtain ⟨hne, hd⟩ := hfr
    obtain ⟨h1, h2⟩ := digits_split ds off hd (fun b hb => (hh b hb).2)
    simp only [fracBytes, List.cons_append, Option.getD_some]
    unfold suffixDoc
    simp only [h1, h2]
    rw [if_pos ⟨by simpa using hne, hoff⟩, map_sub_add ds hd]

theorem mem_takeWhile_p (p : Nat → Bool) (l : List Nat) (x : Nat) (h : x ∈ l.takeWhile p) :
    p x = true := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.takeWhile_cons] at h
    split at h
    · rename_i ha
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ha
      · exact ih h
    · simp at h

theorem suffixDoc_inv (offs : List (List Nat)) (rest ds : List Nat)
    (h : suffixDoc offs rest = .ok ds) :
    ∃ frac off, FracOK frac ∧ off ∈ offs ∧ rest = fracBytes frac ++ off ∧ ds = frac.getD [] := by
  unfold suffixDoc at h
  split at h
  · rename_i t
    dsimp only at h
    split_ifs at h with hc
    · simp only [Res.ok.injEq] at h
      subst h
      refine ⟨some ((t.takeWhile isDigitB).map (· - 48)), t.dropWhile isDigitB, ⟨?_, ?_⟩, hc.2, ?_, rfl⟩
      · simpa using hc.1
      · intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        have := mem_takeWhile_p _ _ _ hy; simp [isDigitB] at this; omega
      · simp only [fracBytes, List.cons_append, List.cons.injEq, true_and]
        conv_lhs => rw [← List.takeWhile_append_dropWhile (p := isDigitB) (l := t)]
        congr 1
        rw [List.map_map]
        conv_lhs => rw [← List.map_id (t.takeWhile isDigitB)]
        apply List.map_congr_left
        intro x hx
        have := mem_takeWhile_p _ _ _ hx; simp [isDigitB] at this; simp; omega
    · split at h <;> (try split at h) <;> cases h
  · split_ifs at h with hc
    simp only [Res.ok.injEq] at h
    subst h
    exact ⟨none, rest, trivial, hc, by simp [fracBytes], rfl⟩


theorem strict_off_weak (off : List Nat) (h : off ∈ utcOffsetsStrict) : off ∈ utcOffsetsWeak :=
  List.mem_cons_of_mem _ h

theorem strict_sep_weak (sep : Nat) (h : sep ∈ sepsStrict) : sep ∈ sepsWeak := by
  simp only [sepsStrict, sepsWeak, List.mem_cons, List.mem_nil_iff, or_false] at h ⊢; omega

theorem parseWeakDoc_tsText (sep y mo d h mi se : Nat) (frac : Option (List Nat)) (off : List Nat)
    (hsep : sep ∈ sepsWeak) (hoff : off ∈ utcOffsetsWeak) (hf : FieldsOK y mo d h mi se)
    (hfr : FracOK frac) :
    parseWeakDoc (tsText sep y mo d h mi se frac off) = .ok (tsValue y mo d h mi se (frac.getD [])) := by
  rw [tsText_eq]
  unfold parseWeakDoc
  rw [tsPrefix_text _ _ _ _ _ _ _ _ _ hsep hf]
  dsimp only
  rw [List.drop_left' (pre19_length _ _ _ _ _ _ _), suffixDoc_text _ _ _ hoff hoff hfr]

theorem parseStrictDoc_tsText (sep y mo d h mi se : Nat) (frac : Option (List Nat)) (off : List Nat)
    (hsep : sep ∈ sepsStrict) (hoff : off ∈ utcOffsetsStrict) (hf : FieldsOK y mo d h mi se)
    (hfr : FracOK frac) :
    parseStrictDoc (tsText sep y mo d h mi se frac off) =
      .ok (tsValue y mo d h mi se (frac.getD [])) := by
  have hne : off ≠ [] := by
    rw [utcOffsetsStrict_eq] at hoff
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hoff
    rcases hoff with rfl | rfl | rfl | rfl <;> simp
  have hlen : 1 ≤ off.length := by
    cases off with | nil => exact absurd rfl hne | cons _ _ => simp
  rw [tsText_eq]
  unfold parseStrictDoc
  rw [if_neg]
  · rw [tsPrefix_text _ _ _ _ _ _ _ _ _ hsep hf]
    dsimp only
    rw [List.drop_left' (pre19_length _ _ _ _ _ _ _),
      suffixDoc_text _ _ _ hoff (strict_off_weak _ hoff) hfr]
  · have h10 : at_ (pre19 sep y mo d h mi se ++ (fracBytes frac ++ off)) 10 = sep := by
      simp [at_, pre19_eq]
    rw [h10]
    simp only [List.length_append, pre19_length, not_or, not_lt, not_not]
    refine ⟨by omega, hsep, ?_⟩
    rw [List.any_eq_true]
    refine ⟨off, hoff, ?_⟩
    simp only [decide_eq_true_eq]
    refine ⟨hne, ?_⟩
    rw [show 19 + ((fracBytes frac).length + off.length) - off.length =
      (pre19 sep y mo d h mi se ++ fracBytes frac).length by simp [pre19_length]; omega,
      ← List.append_assoc, List.drop_left]

theorem parseWeakDoc_ok_iff (s : List Nat) (v : Nat × Nat) :
    parseWeakDoc s = .ok v ↔ TsDenotes true s v := by
  constructor
  · intro h
    unfold parseWeakDoc at h
    split at h
    · cases h
    rename_i y mo d hh mi se hp
    split at h
    · cases h
    rename_i ds hsuf
    injection h with h
    subst h
    obtain ⟨hf, hsep, hs⟩ := tsPrefix_inv _ _ _ _ _ _ _ _ hp
    obtain ⟨frac, off, hfr, hoff, hrest, rfl⟩ := suffixDoc_inv _ _ _ hsuf
    refine ⟨at_ s 10, y, mo, d, hh, mi, se, frac, off, by simpa using hsep, by simpa using hoff,
      hf, hfr, ?_, rfl⟩
    rw [tsText_eq, ← hrest]; exact hs
  · rintro ⟨sep, y, mo, d, h, mi, se, frac, off, hsep, hoff, hf, hfr, rfl, rfl⟩
    simp only [if_true] at hsep hoff
    exact parseWeakDoc_tsText sep y mo d h mi se frac off hsep hoff hf hfr

theorem parseStrictDoc_ok_iff (s : List Nat) (v : Nat × Nat) :
    parseStrictDoc s = .ok v ↔ TsDenotes false s v := by
  constructor
  · intro h
    unfold parseStrictDoc at h
    split_ifs at h with h0
    split at h
    · cases h
    rename_i y mo d hh mi se hp
    split at h
    · cases h
    rename_i ds hsuf
    injection h with h
    subst h
    obtain ⟨hf, hsep, hs⟩ := tsPrefix_inv _ _ _ _ _ _ _ _ hp
    obtain ⟨frac, off, hfr, hoff, hrest, rfl⟩ := suffixDoc_inv _ _ _ hsuf
    refine ⟨at_ s 10, y, mo, d, hh, mi, se, frac, off, by simpa using hsep, by simpa using hoff,
      hf, hfr, ?_, rfl⟩
    rw [tsText_eq, ← hrest]; exact hs
  · rintro ⟨sep, y, mo, d, h, mi, se, frac, off, hsep, hoff, hf, hfr, rfl, rfl⟩
    simp only [Bool.false_eq_true, if_false] at hsep hoff
    exact parseStrictDoc_tsText sep y mo d h mi se frac off hsep hoff hf hfr

theorem parseStrictDoc_ok_weak (s : List Nat) (v : Nat × Nat) :
    parseStrictDoc s = .ok v → parseWeakDoc s = .ok v := by
  rw [parseStrictDoc_ok_iff, parseWeakDoc_ok_iff]
  rintro ⟨sep, y, mo, d, h, mi, se, frac, off, hsep, hoff, hf, hfr, hs, hv⟩
  simp only [Bool.false_eq_true, if_false] at hsep hoff
  exact ⟨sep, y, mo, d, h, mi, se, frac, off, by simpa using strict_sep_weak _ hsep,
    by simpa using strict_off_weak _ hoff, hf, hfr, hs, hv⟩


/-! ### The observed suffix scanner -/

theorem fracScanObs_err (len i : Nat) (L : List Nat) (e : TErr)
    (h : fracScanObs len i L = .err e) : e = .invalidDigit := by
  induction L generalizing i with
  | nil => simp [fracScanObs] at h
  | cons b t ih =>
    simp only [fracScanObs] at h
    split_ifs at h <;> (try cases h) <;> (try rfl)
    split at h
    · cases h
    · rename_i e' he
      injection h with h; subst h; exact ih _ he

theorem fracScanObs_digits_append (len i : Nat) (tw u : List Nat)
    (hd : ∀ x ∈ tw, isDigitB x = true) :
    fracScanObs len i (tw ++ u) =
      match fracScanObs len (i + tw.length) u with
      | .ok r => .ok (tw.map (· - 48) ++ r)
      | .err e => .err e := by
  induction tw generalizing i with
  | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero, List.map_nil]; split <;> simp_all
  | cons x t ih =>
    have hx := hd x (by simp)
    have hx90 : x ≠ 90 := by intro h; subst h; simp [isDigitB] at hx
    have hx43 : x ≠ 43 := by intro h; subst h; simp [isDigitB] at hx
    simp only [List.cons_append, fracScanObs, hx90, hx43, hx, if_false, if_true]
    rw [ih (i + 1) (fun y hy => hd y (by simp [hy]))]
    simp only [List.length_cons, show i + 1 + t.length = i + (t.length + 1) by omega]
    cases hr : fracScanObs len (i + (t.length + 1)) u <;> simp

theorem bs_Z : bs "Z" = [90] := by decide +kernel
theorem bs_plus : bs "+00:00" = [43, 48, 48, 58, 48, 48] := by decide +kernel

theorem suffixObs_text (sep y mo d h mi se : Nat) (frac : Option (List Nat)) (off : List Nat)
    (hoff : off ∈ [[], bs "Z", bs "+00:00"]) (hfr : FracOK frac) :
    suffixObs (pre19 sep y mo d h mi se ++ (fracBytes frac ++ off)) = .ok (frac.getD []) := by
  rw [bs_Z, bs_plus] at hoff
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hoff
  unfold suffixObs
  cases frac with
  | none =>
    rcases hoff with rfl | rfl | rfl <;> simp [at_, pre19_eq, fracBytes, bs_plus]
  | some ds =>
    obtain ⟨hne, hd⟩ := hfr
    have hdig : ∀ x ∈ ds.map (· + 48), isDigitB x = true := by
      intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
      have := hd y hy; simp [isDigitB]; omega
    have h19 : at_ (pre19 sep y mo d h mi se ++ (fracBytes (some ds) ++ off)) 19 = 46 := by
      simp [at_, pre19_eq, fracBytes]
    have hdrop : (pre19 sep y mo d h mi se ++ (fracBytes (some ds) ++ off)).drop 20 =
        ds.map (· + 48) ++ off := by
      simp [pre19_eq, fracBytes]
    rw [if_pos ⟨by simp [pre19_length, fracBytes], h19⟩, hdrop,
      fracScanObs_digits_append _ _ _ _ hdig, map_sub_add ds hd]
    simp only [List.length_append, pre19_length, fracBytes, List.length_cons, List.length_map,
      Option.getD_some]
    rcases hoff with rfl | rfl | rfl
    · simp [fracScanObs]
    · simp [fracScanObs]; rw [if_pos (by omega)]; simp
    · simp [fracScanObs]; rw [if_pos (by omega)]; simp

theorem weak_doc_canonical_obs (sep y mo d h mi se : Nat) (frac : Option (List Nat))
    (off : List Nat) (hsep : sep ∈ [84, 32]) (hoff : off ∈ [[], bs "Z", bs "+00:00"])
    (hf : FieldsOK y mo d h mi se) (hfr : FracOK frac) :
    parseWeakObs (tsText sep y mo d h mi se frac off) = parseWeakDoc (tsText sep y mo d h mi se frac off) := by
  have hsepW : sep ∈ sepsWeak := by
    simp only [sepsWeak, List.mem_cons, List.mem_nil_iff, or_false] at hsep ⊢; omega
  have hoffW : off ∈ utcOffsetsWeak := by
    rw [utcOffsetsWeak_eq]; rw [bs_Z, bs_plus] at hoff
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hoff ⊢; tauto
  rw [parseWeakDoc_tsText _ _ _ _ _ _ _ _ _ hsepW hoffW hf hfr, tsText_eq]
  unfold parseWeakObs
  rw [tsPrefix_text _ _ _ _ _ _ _ _ _ hsep hf]
  dsimp only
  rw [suffixObs_text _ _ _ _ _ _ _ _ _ hoff hfr]


theorem tsPrefix_weak_eq (s : List Nat) (ht : at_ s 10 ≠ 116) :
    tsPrefix [84, 32] s = tsPrefix sepsWeak s := by
  have : (at_ s 10 ∈ [84, 32]) = (at_ s 10 ∈ sepsWeak) := by
    apply propext; simp [sepsWeak]; omega
  unfold tsPrefix
  simp only [this]

theorem suffix_err_agree (s : List Nat) (h19 : 19 ≤ s.length) (e e' : TErr)
    (ho : suffixObs s = .err e) (hd : suffixDoc utcOffsetsWeak (s.drop 19) = .err e') : e = e' := by
  have hlen := List.length_drop (l := s) (i := 19)
  cases hr : s.drop 19 with
  | nil =>
    rw [hr] at hlen
    simp only [List.length_nil] at hlen
    unfold suffixObs at ho
    rw [if_neg (by omega), if_pos (by omega)] at ho
    cases ho
  | cons b t =>
    rw [hr] at hlen hd
    simp only [List.length_cons] at hlen
    have hb19 : at_ s 19 = b := by
      have h1 : (s.drop 19)[0]? = s[19]? := by rw [List.getElem?_drop]
      rw [hr] at h1
      simp only [at_, List.getD_eq_getElem?_getD, ← h1]; simp
    have hdrop20 : s.drop 20 = t := by
      have : s.drop 20 = (s.drop 19).drop 1 := by simp [List.drop_drop]
      rw [this, hr]; rfl
    by_cases hb : b = 46
    · subst hb
      unfold suffixObs at ho
      rw [if_pos ⟨by omega, hb19⟩, hdrop20] at ho
      have htu := List.takeWhile_append_dropWhile (p := isDigitB) (l := t)
      have hlt : t.length = (t.takeWhile isDigitB).length + (t.dropWhile isDigitB).length := by
        rw [← List.length_append, htu]
      rw [← htu, fracScanObs_digits_append _ _ _ _ (fun x hx => mem_takeWhile_p _ _ _ hx)] at ho
      simp only [suffixDoc] at hd
      generalize t.takeWhile isDigitB = tw at ho hlt hd
      generalize t.dropWhile isDigitB = u at ho hlt hd
      split at ho
      · cases ho
      rename_i e0 hu
      injection ho with ho
      subst ho
      rw [fracScanObs_err _ _ _ _ hu]
      split_ifs at hd with hc
      split at hd
      · simp [fracScanObs] at hu
      · simp only [fracScanObs, if_true] at hu
        simp only [List.length_cons, List.length_nil] at hlt
        rw [if_pos (by omega)] at hu; cases hu
      · injection hd with hd <;> exact hd.symm
      · rename_i v
        split_ifs at hd with hv
        · have h4390 : (43 : Nat) ≠ 90 := by decide
          simp only [fracScanObs, h4390, if_false, if_true] at hu
          simp only [List.length_cons] at hlt
          rw [if_pos (by omega)] at hu; cases hu
        · injection hd with hd <;> exact hd.symm
      · injection hd with hd <;> exact hd.symm
    · unfold suffixObs at ho
      rw [if_neg (fun h => hb (hb19 ▸ h.2)), if_neg (by omega)] at ho
      split_ifs at ho
      injection ho with ho
      subst ho
      unfold suffixDoc at hd
      split at hd
      · rename_i t' heq
        injection heq with h1 h2; exact absurd h1 hb
      · split_ifs at hd
        injection hd

theorem weak_err_agree (s : List Nat) (e e' : TErr) (ht : at_ s 10 ≠ 116) :
    parseWeakObs s = .err e → parseWeakDoc s = .err e' → e = e' := by
  intro ho hd
  unfold parseWeakObs at ho
  unfold parseWeakDoc at hd
  rw [tsPrefix_weak_eq s ht] at ho
  cases hp : tsPrefix sepsWeak s with
  | err e0 =>
    rw [hp] at ho hd
    injection ho with ho; injection hd with hd; rw [← ho, ← hd]
  | ok fs =>
    obtain ⟨y, mo, d, h, mi, se⟩ := fs
    rw [hp] at ho hd
    dsimp only at ho hd
    have h19 : 19 ≤ s.length := by
      unfold tsPrefix at hp; split_ifs at hp; omega
    split at ho
    · rename_i e1 ho1
      injection ho with ho; subst ho
      split at hd
      · rename_i e2 hd2
        injection hd with hd; subst hd
        exact suffix_err_agree s h19 _ _ ho1 hd2
      · cases hd
    · cases ho


theorem parseWeakDoc_value_lt (s : List Nat) (a b : Nat) :
    parseWeakDoc s = .ok (a, b) → a < FMT_LIMIT ∧ b < NS := by
  rw [parseWeakDoc_ok_iff]
  rintro ⟨sep, y, mo, d, h, mi, se, frac, off, -, -, hf, hfr, -, hv⟩
  have h1 := tsValue_le y mo d h mi se (frac.getD []) hf
  have hd : ∀ x ∈ frac.getD [], x ≤ 9 := by
    cases frac with
    | none => simp
    | some ds => intro x hx; have := hfr.2 x hx; omega
  have h2 := placeSum_lt (frac.getD []) 100000000 (by norm_num) hd
  rw [← nanosOfFrac_eq] at h2
  have ha : a = (tsValue y mo d h mi se (frac.getD [])).1 := congrArg Prod.fst hv
  have hb : b = nanosOfFrac (frac.getD []) := by
    have := congrArg Prod.snd hv; simpa [tsValue] using this
  unfold FMT_LIMIT NS
  omega

/-! ### Round trip of the formatter model -/

/-- Decimal digit values of `n mod 10^w`, most significant first. -/
def dvals : Nat → Nat → List Nat
  | 0, _ => []
  | w + 1, n => dvals w (n / 10) ++ [n % 10]

theorem digitsPad_dvals (w n : Nat) : digitsPad w n = (dvals w n).map (· + 48) := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [digitsPad, dvals, ih, Nat.add_comm]

theorem dvals_lt (w n : Nat) : ∀ x ∈ dvals w n, x < 10 := by
  induction w generalizing n with
  | zero => simp [dvals]
  | succ w ih =>
    intro x hx
    simp only [dvals, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ih _ x hx
    · omega

theorem dvals_ne (w n : Nat) (hw : 1 ≤ w) : dvals w n ≠ [] := by
  cases w with
  | zero => omega
  | succ w => simp [dvals]

theorem nanos_dvals9 (n : Nat) (hn : n < 1000000000) : nanosOfFrac (dvals 9 n) = n := by
  rw [nanosOfFrac_eq]
  simp only [dvals, List.nil_append, List.cons_append, placeSum, Nat.reduceDiv]
  omega

theorem nanos_dvals6 (n : Nat) (hn : n < 1000000) : nanosOfFrac (dvals 6 n) = n * 1000 := by
  rw [nanosOfFrac_eq]
  simp only [dvals, List.nil_append, List.cons_append, placeSum, Nat.reduceDiv]
  omega

theorem nanos_dvals3 (n : Nat) (hn : n < 1000) : nanosOfFrac (dvals 3 n) = n * 1000000 := by
  rw [nanosOfFrac_eq]
  simp only [dvals, List.nil_append, List.cons_append, placeSum, Nat.reduceDiv]
  omega

theorem parse_render (secs nanos prec : Nat) (hs : secs < FMT_LIMIT) (hn : nanos < NS)
    (hp : prec ≤ 4) :
    parseStrictDoc (render secs nanos prec) =
      .ok (secs, match prec with
                 | 0 => nanos | 1 => 0 | 2 => nanos / 1000000 * 1000000
                 | 3 => nanos / 1000 * 1000 | _ => nanos) := by
  obtain ⟨hv, hh, hmi, hse, hsecs⟩ := civilOfSecs_spec secs
  have hy := (civilOfSecs_year_lt secs).mp hs
  have hf : FieldsOK (civilOfSecs secs).year (civilOfSecs secs).month (civilOfSecs secs).day
      (civilOfSecs secs).hour (civilOfSecs secs).minute (civilOfSecs secs).second :=
    ⟨hv, hy, by omega, by omega, by omega⟩
  have hZ : [90] ∈ utcOffsetsStrict := by rw [utcOffsetsStrict_eq]; simp
  have hT : (84 : Nat) ∈ sepsStrict := by simp [sepsStrict]
  have hval : ∀ ds, (tsValue (civilOfSecs secs).year (civilOfSecs secs).month (civilOfSecs secs).day
      (civilOfSecs secs).hour (civilOfSecs secs).minute (civilOfSecs secs).second ds).1 = secs := by
    intro ds
    unfold secsOfCivil at hsecs
    simp only [tsValue]
    omega
  unfold NS at hn
  have key : ∀ frac, FracOK frac →
      render secs nanos prec = tsText 84 (civilOfSecs secs).year (civilOfSecs secs).month
        (civilOfSecs secs).day (civilOfSecs secs).hour (civilOfSecs secs).minute
        (civilOfSecs secs).second frac [90] →
      parseStrictDoc (render secs nanos prec) =
        .ok (secs, nanosOfFrac (frac.getD [])) := by
    intro frac hfr he
    rw [he, parseStrictDoc_tsText _ _ _ _ _ _ _ _ _ hT hZ hf hfr]
    congr 1
    exact Prod.ext (hval _) rfl
  have hfr : ∀ w n, 1 ≤ w → FracOK (some (dvals w n)) := fun w n hw => ⟨dvals_ne w n hw, dvals_lt w n⟩
  interval_cases prec
  · by_cases h0 : nanos = 0
    · rw [key none trivial (by simp [render, renderCivil, tsText, fracText, h0])]
      simp [h0, nanosOfFrac]
    · rw [key (some (dvals 9 nanos)) (hfr 9 nanos (by omega))
        (by simp [render, renderCivil, tsText, fracText, h0, digitsPad_dvals])]
      simp [nanos_dvals9 nanos hn]
  · rw [key none trivial (by simp [render, renderCivil, tsText, fracText])]
    simp [nanosOfFrac]
  · rw [key (some (dvals 3 (nanos / 1000000))) (hfr 3 _ (by omega))
      (by simp [render, renderCivil, tsText, fracText, digitsPad_dvals])]
    simp [nanos_dvals3 (nanos / 1000000) (by omega)]
  · rw [key (some (dvals 6 (nanos / 1000))) (hfr 6 _ (by omega))
      (by simp [render, renderCivil, tsText, fracText, digitsPad_dvals])]
    simp [nanos_dvals6 (nanos / 1000) (by omega)]
  · rw [key (some (dvals 9 nanos)) (hfr 9 nanos (by omega))
      (by simp [render, renderCivil, tsText, fracText, digitsPad_dvals])]
    simp [nanos_dvals9 nanos hn]

/-! ## T1 on the generated parsers -/

/-- T1 (weak): completeness of `parse_rfc3339_weak_adapted` on the canonical sub-language. -/
theorem parse_weak_complete (s : Slice U8) (sep y mo d h mi se : Nat) (frac : Option (List Nat))
    (off : List Nat) (hsep : sep ∈ [84, 32]) (hoff : off ∈ [[], bs "Z", bs "+00:00"])
    (hf : FieldsOK y mo d h mi se) (hfr : FracOK frac)
    (hs : bytes s = tsText sep y mo d h mi se frac off) :
    date.parse_rfc3339_weak_adapted s ⦃ r => resTs r = .ok (tsValue y mo d h mi se (frac.getD [])) ⦄ := by
  have hsepW : sep ∈ sepsWeak := by
    simp only [sepsWeak, List.mem_cons, List.mem_nil_iff, or_false] at hsep ⊢; omega
  have hoffW : off ∈ utcOffsetsWeak := by
    rw [utcOffsetsWeak_eq]; rw [bs_Z, bs_plus] at hoff
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hoff ⊢; tauto
  apply spec_mono (parse_weak_obs s)
  intro r hr
  rw [hr, hs, weak_doc_canonical_obs _ _ _ _ _ _ _ _ _ hsep hoff hf hfr,
    parseWeakDoc_tsText _ _ _ _ _ _ _ _ _ hsepW hoffW hf hfr]

/-- T1 (strict): completeness of `parse_rfc3339_adapted` on the canonical sub-language. -/
theorem parse_strict_complete (s : Slice U8) (y mo d h mi se : Nat) (frac : Option (List Nat))
    (off : List Nat) (hoff : off ∈ [bs "Z", bs "+00:00"])
    (hf : FieldsOK y mo d h mi se) (hfr : FracOK frac)
    (hs : bytes s = tsText 84 y mo d h mi se frac off) :
    date.parse_rfc3339_adapted s ⦃ r => resTs r = .ok (tsValue y mo d h mi se (frac.getD [])) ⦄ := by
  have hoff' : off ∈ [[], bs "Z", bs "+00:00"] := List.mem_cons_of_mem _ hoff
  have hsepW : (84 : Nat) ∈ sepsWeak := by simp [sepsWeak]
  have hoffW : off ∈ utcOffsetsWeak := by
    rw [utcOffsetsWeak_eq]; rw [bs_Z, bs_plus] at hoff
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hoff ⊢; tauto
  have hm : parseStrictObs (tsText 84 y mo d h mi se frac off) =
      parseWeakObs (tsText 84 y mo d h mi se frac off) := by
    unfold parseStrictObs
    rw [if_neg]
    rw [tsText_eq]
    rw [bs_Z, bs_plus] at hoff
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hoff
    have h10 : at_ (pre19 84 y mo d h mi se ++ (fracBytes frac ++ off)) 10 = 84 := by
      simp [at_, pre19_eq]
    rw [h10]
    rcases hoff with rfl | rfl
    · have hlast : at_ (pre19 84 y mo d h mi se ++ (fracBytes frac ++ [90]))
          ((pre19 84 y mo d h mi se ++ (fracBytes frac ++ [90])).length - 1) = 90 := by
        rw [← List.append_assoc]
        simp [at_, List.getD_eq_getElem?_getD]
      simp only [List.length_append, pre19_length, List.length_cons, List.length_nil] at hlast ⊢
      omega
    · have hdrop : (pre19 84 y mo d h mi se ++ (fracBytes frac ++ [43, 48, 48, 58, 48, 48])).drop
          ((pre19 84 y mo d h mi se ++ (fracBytes frac ++ [43, 48, 48, 58, 48, 48])).length - 6) =
          [43, 48, 48, 58, 48, 48] := by
        rw [← List.append_assoc, List.length_append,
          show (pre19 84 y mo d h mi se ++ fracBytes frac).length + [43, 48, 48, 58, 48, 48].length - 6
            = (pre19 84 y mo d h mi se ++ fracBytes frac).length by simp, List.drop_left]
      rw [bs_plus]
      simp only [List.length_append, pre19_length, List.length_cons, List.length_nil] at hdrop ⊢
      refine fun h => ?_
      rcases h with h | h | ⟨_, h2⟩
      · omega
      · exact h rfl
      · exact h2 hdrop
  apply spec_mono (parse_strict_obs s)
  intro r hr
  rw [hr, hs, hm, weak_doc_canonical_obs _ _ _ _ _ _ _ _ _ (by simp) hoff' hf hfr,
    parseWeakDoc_tsText _ _ _ _ _ _ _ _ _ hsepW hoffW hf hfr]

end HumantimeProofs
