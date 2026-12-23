import MimeAdapted
import SpecModel

/-!
# Adapted-profile proofs for mime 0.3.18

Every theorem here is about an **adapted** function in `Generated/<target>/MimeAdapted.lean`,
the byte-level rewrite of a release body added by `../patches/adapted-bodies.patch`.
None of them is a theorem about the release API; release correspondence is a separate
obligation (see `../specification.md` and `../results.md`).

Main results:
- `parse_spec` / `parse_total` (A1-B): for every byte slice the adapted parser succeeds,
  and its observable outcome (`resObs`, built from the abstraction function `obsOf`)
  equals the behavioural model `relParse` of `SpecModel.lean`.
- `from_str_total`: the same for `Mime::from_str`.
- `refute_*`: concrete inputs on which the adapted parser's outcome contradicts the
  intended contract `specParse` (A1-I).
- `name_eq_str_total`, `name_eq_total`, `name_cmp_total`, `name_partial_cmp_total`
  (A3-N1, A3-N2).
- `parse_valid`: every value returned by `parse` satisfies the representation bounds
  `ValidM` the accessors need.
- `as_ref_total`, `type_total`, `essence_str_total`, `subtype_total`, `suffix_total` and
  `parsed_accessors` (A2): the accessors return the observables of `obsOf`; for parsed
  values (`parsed_accessors`) without any premise.
-/
open Aeneas Aeneas.Std Result WP
open mime MimeSpecModel

namespace MimeProofs

def bv (s : Slice U8) : List Nat := s.val.map (·.val)

@[simp] theorem bv_length (s : Slice U8) : (bv s).length = s.length := by simp [bv, Slice.length]

theorem bv_getElem (s : Slice U8) (k : Nat) (h : k < s.val.length) :
    (bv s)[k]'(by simp [bv]; exact h) = (s.val[k]).val := by simp [bv]

set_option maxRecDepth 100000 in
theorem token_map_all : ∀ i : Fin 256, parse.TOKEN_MAP.val[i.val]! = isTchar i.val := by
  unfold parse.TOKEN_MAP
  decide

@[step]
theorem is_token_spec (c : U8) : parse.is_token c ⦃ r => r = isTchar c.val ⦄ := by
  unfold parse.is_token
  have hc : c.val < 256 := by scalar_tac
  step as ⟨i, hi⟩
  have hlen : parse.TOKEN_MAP.length = 256 := by simp [Array.length]
  have hi' : i.val < parse.TOKEN_MAP.length := by rw [hlen]; scalar_tac
  apply spec_mono (Array.index_usize_spec parse.TOKEN_MAP i hi')
  intro r hr
  have := token_map_all ⟨c.val, hc⟩
  simp only at this
  rw [hr, ← this]
  have hcv : i.val = c.val := by simp [hi]
  have hlt : c.val < parse.TOKEN_MAP.val.length := by simp [Array.length] at hlen ⊢; scalar_tac
  simp only [hcv, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

@[step]
theorem is_restricted_spec (c : U8) :
    parse.is_restricted_quoted_char c ⦃ r => r = isRestrictedQuoted c.val ⦄ := by
  unfold parse.is_restricted_quoted_char isRestrictedQuoted
  split
  · simp only [spec_ok]
    have h1 : 31 < c.val := by scalar_tac
    by_cases h : c.val = 127
    · have : c = 127#u8 := UScalar.eq_of_val_eq (by simp [h])
      simp [this, h]
    · have : c ≠ 127#u8 := fun e => h (by simp [e])
      simp [this, h, h1]
  · simp only [spec_ok]
    have : ¬ 31 < c.val := by scalar_tac
    simp [this]

/-! ## Byte helpers -/



@[step]
theorem ascii_lower_spec (c : U8) : parse.adapted.ascii_lower c ⦃ r => r.val = lowerByte c.val ⦄ := by
  unfold parse.adapted.ascii_lower lowerByte
  split
  · split
    · step as ⟨r, hr⟩
      have h1 : 65 ≤ c.val := by scalar_tac
      have h2 : c.val ≤ 90 := by scalar_tac
      simp [hr, h1, h2]
    · simp only [spec_ok]
      have : ¬ c.val ≤ 90 := by scalar_tac
      simp [this]
  · simp only [spec_ok]
    have : ¬ 65 ≤ c.val := by scalar_tac
    simp [this]

theorem bytes_eq_loop_spec (a b : Slice U8) (i : Usize) (hlen : a.length = b.length)
    (hi : i.val ≤ a.length) (hpre : a.val.take i.val = b.val.take i.val) :
    parse.adapted.bytes_eq_loop a b i ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold parse.adapted.bytes_eq_loop
  apply loop.spec_decr_nat (fun j : Usize => a.length - j.val)
    (fun j : Usize => j.val ≤ a.length ∧ a.val.take j.val = b.val.take j.val)
  · rintro j ⟨hj, hp⟩
    unfold parse.adapted.bytes_eq_loop.body
    dsimp only
    split
    · step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      split
      · simp only [spec_ok]
        rename_i hne
        have hne' : x ≠ y := by simpa using hne
        have : a.val ≠ b.val := by
          intro h; apply hne'; simp [hx, hy, h]
        simp [this]
      · step as ⟨j', hj'⟩
        rename_i heq
        have hxy : x = y := by have := heq; simp at this; exact UScalar.eq_of_val_eq this
        have hj1 : j.val < a.val.length := by simp [Slice.length] at *; scalar_tac
        have hj2 : j.val < b.val.length := by simp [Slice.length] at hlen; omega
        have ht : List.take j'.val a.val = List.take j'.val b.val := by
          rw [show j'.val = j.val + 1 by scalar_tac]
          rw [List.take_add_one, List.take_add_one, hp]
          simp [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2, ← hx, ← hy, hxy]
        and_intros <;> first | exact ht | scalar_tac
    · simp only [spec_ok]
      have h1 : j.val = a.length := by scalar_tac
      have ha : a.val.take j.val = a.val := List.take_of_length_le (by simp [h1, Slice.length])
      have hb : b.val.take j.val = b.val := List.take_of_length_le (by simp [h1, hlen, Slice.length])
      rw [← ha, ← hb, hp]; simp
  · exact ⟨hi, hpre⟩

@[step]
theorem bytes_eq_spec (a b : Slice U8) :
    parse.adapted.bytes_eq a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  unfold parse.adapted.bytes_eq
  dsimp only
  split
  · simp only [spec_ok]; rename_i h
    have : a.val ≠ b.val := by intro e; simp [Slice.len, Slice.length, e] at h
    simp [this]
  · rename_i h
    apply bytes_eq_loop_spec
    · simpa [Slice.len, Slice.length] using h
    · simp
    · simp


theorem eq_ignore_ascii_case_loop_spec (a b : Slice U8) (i : Usize) (hlen : a.length = b.length)
    (hi : i.val ≤ a.length) (hpre : ((bv a).take i.val).map lowerByte = ((bv b).take i.val).map lowerByte) :
    parse.adapted.eq_ignore_ascii_case_loop a b i
      ⦃ r => r = decide ((bv a).map lowerByte = (bv b).map lowerByte) ⦄ := by
  unfold parse.adapted.eq_ignore_ascii_case_loop
  apply loop.spec_decr_nat (fun j : Usize => a.length - j.val)
    (fun j : Usize => j.val ≤ a.length ∧ ((bv a).take j.val).map lowerByte = ((bv b).take j.val).map lowerByte)
  · rintro j ⟨hj, hp⟩
    unfold parse.adapted.eq_ignore_ascii_case_loop.body
    dsimp only
    have hla : (bv a).length = a.length := by simp [bv, Slice.length]
    have hlb : (bv b).length = b.length := by simp [bv, Slice.length]
    split
    · have hj1 : j.val < a.val.length := by simp [Slice.length] at *; scalar_tac
      have hj2 : j.val < b.val.length := by simp [Slice.length] at hlen; omega
      step as ⟨x, hx⟩
      step as ⟨lx, hlx⟩
      step as ⟨y, hy⟩
      step as ⟨ly, hly⟩
      split
      · simp only [spec_ok]
        rename_i hne
        have hne' : lx.val ≠ ly.val := by intro e; simp [UScalar.eq_of_val_eq e] at hne
        have : (bv a).map lowerByte ≠ (bv b).map lowerByte := by
          intro h
          have := congrArg (fun l => l[j.val]?) h
          simp [bv, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at this
          apply hne'; rw [hlx, hly, hx, hy]; exact this
        simp [this]
      · step as ⟨j', hj'⟩
        rename_i heq
        have hxy : lx.val = ly.val := by have := heq; simp at this; rw [this]
        have ht : ((bv a).take j'.val).map lowerByte = ((bv b).take j'.val).map lowerByte := by
          rw [show j'.val = j.val + 1 by scalar_tac]
          rw [List.take_add_one, List.take_add_one, List.map_append, List.map_append, hp]
          simp [bv, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
          rw [← hx, ← hy, ← hlx, ← hly, hxy]
        and_intros <;> first | exact ht | scalar_tac
    · simp only [spec_ok]
      have h1 : j.val = a.length := by scalar_tac
      have ha : (bv a).take j.val = bv a := List.take_of_length_le (by simp [h1, hla])
      have hb : (bv b).take j.val = bv b := List.take_of_length_le (by simp [h1, hlen, hlb])
      rw [← ha, ← hb, hp]; simp
  · exact ⟨hi, hpre⟩

@[step]
theorem eq_ignore_ascii_case_spec (a b : Slice U8) :
    parse.adapted.eq_ignore_ascii_case a b ⦃ r => r = decide ((bv a).map lowerByte = (bv b).map lowerByte) ⦄ := by
  unfold parse.adapted.eq_ignore_ascii_case
  dsimp only
  split
  · simp only [spec_ok]; rename_i h
    have : (bv a).map lowerByte ≠ (bv b).map lowerByte := by
      intro e; have := congrArg List.length e; simp [bv, Slice.len, Slice.length] at this h; omega
    simp [this]
  · rename_i h
    apply eq_ignore_ascii_case_loop_spec
    · simpa [Slice.len, Slice.length] using h
    · simp
    · simp

theorem to_ascii_lowercase_loop_spec (s : Slice U8) (out : alloc.vec.Vec U8) (i : Usize)
    (hi : i.val ≤ s.length) (hout : out.val.map (·.val) = ((bv s).take i.val).map lowerByte) :
    parse.adapted.to_ascii_lowercase_loop s out i
      ⦃ r => r.val.map (·.val) = (bv s).map lowerByte ⦄ := by
  unfold parse.adapted.to_ascii_lowercase_loop
  apply loop.spec_decr_nat (fun st : alloc.vec.Vec U8 × Usize => s.length - st.2.val)
    (fun st : alloc.vec.Vec U8 × Usize => st.2.val ≤ s.length ∧
       st.1.val.map (·.val) = ((bv s).take st.2.val).map lowerByte)
  · rintro ⟨o, j⟩ ⟨hj, hp⟩
    dsimp only at hj hp
    unfold parse.adapted.to_ascii_lowercase_loop.body
    dsimp only
    split
    · have hj1 : j.val < s.val.length := by simp [Slice.length] at *; scalar_tac
      have holen : o.val.length = j.val := by
        have := congrArg List.length hp; simp [bv] at this; omega
      step as ⟨x, hx⟩
      step as ⟨lx, hlx⟩
      have hpush : o.val.length < Usize.max := by
        have : s.val.length ≤ Usize.max := by scalar_tac
        omega
      step as ⟨o', ho'⟩
      step as ⟨j', hj'⟩
      have ht : o'.val.map (·.val) = ((bv s).take j'.val).map lowerByte := by
        rw [show j'.val = j.val + 1 by scalar_tac, ho', List.take_add_one, List.map_append, List.map_append, ← hp]
        simp [bv, List.getElem?_eq_getElem hj1, hlx, hx]
      and_intros <;> first | exact ht | scalar_tac
    · simp only [spec_ok]
      have h1 : j.val = s.length := by scalar_tac
      have ha : (bv s).take j.val = bv s := List.take_of_length_le (by simp [h1, bv, Slice.length])
      rw [hp, ha]
  · exact ⟨hi, hout⟩

@[step]
theorem to_ascii_lowercase_spec (s : Slice U8) :
    parse.adapted.to_ascii_lowercase s ⦃ r => r.val.map (·.val) = (bv s).map lowerByte ⦄ := by
  unfold parse.adapted.to_ascii_lowercase
  apply to_ascii_lowercase_loop_spec
  · simp
  · simp [alloc.vec.Vec.new]

theorem make_ascii_lowercase_loop_spec (s0 s : Slice U8) (i : Usize) (hlen : s.length = s0.length)
    (hi : i.val ≤ s.length)
    (hs : bv s = ((bv s0).take i.val).map lowerByte ++ (bv s0).drop i.val) :
    parse.adapted.make_ascii_lowercase_loop s i
      ⦃ r => bv r = (bv s0).map lowerByte ⦄ := by
  unfold parse.adapted.make_ascii_lowercase_loop
  apply loop.spec_decr_nat (fun st : Slice U8 × Usize => s0.length - st.2.val)
    (fun st : Slice U8 × Usize => st.1.length = s0.length ∧ st.2.val ≤ s0.length ∧
       bv st.1 = ((bv s0).take st.2.val).map lowerByte ++ (bv s0).drop st.2.val)
  · rintro ⟨t, j⟩ ⟨htl, hj, hp⟩
    dsimp only at htl hj hp
    unfold parse.adapted.make_ascii_lowercase_loop.body
    dsimp only
    split
    · have hj1 : j.val < t.val.length := by simp [Slice.length] at *; scalar_tac
      have hj0 : j.val < s0.val.length := by simp [Slice.length] at *; omega
      step as ⟨x, hx⟩
      step as ⟨lx, hlx⟩
      step as ⟨t', ht'⟩
      step as ⟨j', hj'⟩
      have hB : (bv s0).drop j.val = (bv s0)[j.val]'(by simp [bv]; omega) :: (bv s0).drop (j.val + 1) :=
        List.drop_eq_getElem_cons _
      have hAlen : (((bv s0).take j.val).map lowerByte).length = j.val := by simp [bv]; omega
      have hxv : x.val = (bv s0)[j.val]'(by simp [bv]; omega) := by
        have h1 : (bv t)[j.val]? = some x.val := by simp [bv, List.getElem?_eq_getElem hj1, hx]
        rw [hp, hB, List.getElem?_append_right (by omega), hAlen] at h1
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h1
        exact h1.symm
      have ht : bv t' = ((bv s0).take j'.val).map lowerByte ++ (bv s0).drop j'.val := by
        have hset : bv t' = (bv t).set j.val lx.val := by
          rw [ht']; simp [bv, Slice.set, Slice.setAtNat, List.map_set]
        have hjs : j.val < (bv s0).length := by simp [bv]; omega
        rw [hset, hp, List.set_append_right _ _ (by omega), hAlen, Nat.sub_self, hB, List.set_cons_zero,
          show j'.val = j.val + 1 by scalar_tac, List.take_add_one, List.getElem?_eq_getElem hjs,
          Option.toList_some, List.map_append, List.append_assoc, hlx, hxv]
        rfl
      and_intros <;> first | exact ht | (simp [Slice.length, Slice.set] at *; scalar_tac) | scalar_tac
    · simp only [spec_ok]
      have h1 : j.val = s0.length := by scalar_tac
      have ha : (bv s0).take j.val = bv s0 := List.take_of_length_le (by simp [h1, bv, Slice.length])
      have hb : (bv s0).drop j.val = [] := List.drop_of_length_le (by simp [h1, bv, Slice.length])
      rw [hp, ha, hb]; simp
  · exact ⟨hlen, by rw [← hlen]; exact hi, hs⟩

theorem lexCmp_nil_left (l : List Nat) : lexCmp [] l = cmpNat 0 l.length := by
  cases l <;> simp [lexCmp, cmpNat]
theorem lexCmp_nil_right (l : List Nat) : lexCmp l [] = cmpNat l.length 0 := by
  cases l <;> simp [lexCmp, cmpNat]

@[step]
theorem u8_cmp_spec (a b : U8) : parse.adapted.u8_cmp a b ⦃ r => r = cmpNat a.val b.val ⦄ := by
  unfold parse.adapted.u8_cmp cmpNat
  split
  · simp only [spec_ok]; have : a.val < b.val := by scalar_tac
    simp [this]
  · split
    · simp only [spec_ok]; rename_i h1 h2; simp [h2]
    · simp only [spec_ok]; rename_i h1 h2
      have : ¬ a.val < b.val := by scalar_tac
      have : a.val ≠ b.val := fun e => h2 (UScalar.eq_of_val_eq e)
      simp [*]

@[step]
theorem usize_cmp_spec (a b : Usize) : parse.adapted.usize_cmp a b ⦃ r => r = cmpNat a.val b.val ⦄ := by
  unfold parse.adapted.usize_cmp cmpNat
  split
  · simp only [spec_ok]; have : a.val < b.val := by scalar_tac
    simp [this]
  · split
    · simp only [spec_ok]; rename_i h1 h2; simp [h2]
    · simp only [spec_ok]; rename_i h1 h2
      have : ¬ a.val < b.val := by scalar_tac
      have : a.val ≠ b.val := fun e => h2 (UScalar.eq_of_val_eq e)
      simp [*]

theorem bytes_cmp_loop_spec (a b : Slice U8) (l i : Usize) (hl : l.val = min a.length b.length)
    (hi : i.val ≤ l.val) (hpre : lexCmp (bv a) (bv b) = lexCmp ((bv a).drop i.val) ((bv b).drop i.val)) :
    parse.adapted.bytes_cmp_loop a b l i ⦃ r => r = lexCmp (bv a) (bv b) ⦄ := by
  unfold parse.adapted.bytes_cmp_loop
  apply loop.spec_decr_nat (fun j : Usize => l.val - j.val)
    (fun j : Usize => j.val ≤ l.val ∧ lexCmp (bv a) (bv b) = lexCmp ((bv a).drop j.val) ((bv b).drop j.val))
  · rintro j ⟨hj, hp⟩
    unfold parse.adapted.bytes_cmp_loop.body
    have hla : (bv a).length = a.length := by simp [bv, Slice.length]
    have hlb : (bv b).length = b.length := by simp [bv, Slice.length]
    split
    · have hj1 : j.val < a.val.length := by simp [Slice.length] at *; omega
      have hj2 : j.val < b.val.length := by simp [Slice.length] at *; omega
      have hda : (bv a).drop j.val = (bv a)[j.val]'(by rw [hla]; simp [Slice.length]; omega) :: (bv a).drop (j.val+1) :=
        List.drop_eq_getElem_cons _
      have hdb : (bv b).drop j.val = (bv b)[j.val]'(by rw [hlb]; simp [Slice.length]; omega) :: (bv b).drop (j.val+1) :=
        List.drop_eq_getElem_cons _
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      have hxv : (bv a)[j.val]'(by rw [hla]; simp [Slice.length]; omega) = x.val := by simp [bv, hx]
      have hyv : (bv b)[j.val]'(by rw [hlb]; simp [Slice.length]; omega) = y.val := by simp [bv, hy]
      rw [hda, hdb, hxv, hyv] at hp
      step as ⟨o, ho⟩
      split
      · rw [hp]; simp [lexCmp, ← ho]
      · step as ⟨j', hj'⟩
        rename_i heq
        have ht : lexCmp (bv a) (bv b) = lexCmp ((bv a).drop j'.val) ((bv b).drop j'.val) := by
          rw [hp, show j'.val = j.val + 1 by scalar_tac]
          simp [lexCmp, ← ho]
        and_intros <;> first | exact ht | scalar_tac
      · rw [hp]; simp [lexCmp, ← ho]
    · step as ⟨o, ho⟩
      rename_i hge
      have hjl : j.val = l.val := by scalar_tac
      rw [hp, ho, hjl, hl]
      have e1 : (Slice.len a).val = a.length := by simp [Slice.len, Slice.length]
      have e2 : (Slice.len b).val = b.length := by simp [Slice.len, Slice.length]
      rw [e1, e2]
      rcases Nat.le_total a.length b.length with h | h
      · rw [Nat.min_eq_left h, List.drop_of_length_le (by rw [hla]), lexCmp_nil_left]
        simp only [List.length_drop, hlb, cmpNat]
        by_cases h' : a.length < b.length
        · simp [h', show 0 < b.length - a.length by omega]
        · have : a.length = b.length := by omega
          simp [this]
      · rw [Nat.min_eq_right h, List.drop_of_length_le (l := bv b) (by rw [hlb]), lexCmp_nil_right]
        simp only [List.length_drop, hla, cmpNat]
        by_cases h' : b.length < a.length
        · simp [show ¬ a.length < b.length by omega, show a.length ≠ b.length by omega, show a.length - b.length ≠ 0 by omega]
        · have : a.length = b.length := by omega
          simp [this]
  · exact ⟨hi, hpre⟩

@[step]
theorem bytes_cmp_spec (a b : Slice U8) :
    parse.adapted.bytes_cmp a b ⦃ r => r = lexCmp (bv a) (bv b) ⦄ := by
  unfold parse.adapted.bytes_cmp
  dsimp only
  split
  · simp only [bind_tc_ok, bind_ok, Bind.bind]
    apply bytes_cmp_loop_spec
    · simp [Slice.len, Slice.length] at *; omega
    · simp
    · simp
  · simp only [bind_tc_ok, bind_ok, Bind.bind]
    apply bytes_cmp_loop_spec
    · simp [Slice.len, Slice.length] at *; omega
    · simp
    · simp


/-! ## Behavioural run from an index -/

def errObs : parse.ParseError → ParseErr
  | .MissingSlash => .missingSlash
  | .MissingEqual => .missingEqual
  | .MissingQuote => .missingQuote
  | .InvalidToken p b => .invalidToken p.val b.val

def R (L : List Nat) (st : RSt) (a : Acc) (i : Nat) : Res ParseErr MimeObs := relRun st a i (L.drop i)

theorem R_lt (L : List Nat) (st : RSt) (a : Acc) (i : Nat) (h : i < L.length) :
    R L st a i = match relStep st a L[i] with
      | none => .error (.invalidToken i L[i])
      | some (st', a') => R L st' a' (i + 1) := by
  unfold R
  rw [List.drop_eq_getElem_cons h]
  rfl

theorem R_ge (L : List Nat) (st : RSt) (a : Acc) (i : Nat) (h : L.length ≤ i) :
    R L st a i = relEof st a := by
  unfold R; rw [List.drop_of_length_le h]; rfl

theorem lower_take_succ (L : List Nat) (i : Nat) (h : i < L.length) :
    lower (L.take (i + 1)) = lower (L.take i) ++ [lowerByte L[i]] := by
  unfold lower; rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some, List.map_append]; rfl

@[simp] theorem lowerByte_47 : lowerByte 47 = 47 := by decide
@[simp] theorem lowerByte_59 : lowerByte 59 = 59 := by decide
@[simp] theorem lowerByte_32 : lowerByte 32 = 32 := by decide
@[simp] theorem lowerByte_61 : lowerByte 61 = 61 := by decide
@[simp] theorem lowerByte_34 : lowerByte 34 = 34 := by decide

/-- Accumulator inside the type loop. -/
def accT (L : List Nat) (i : Nat) : Acc := { typ := lower (L.take i), out := lower (L.take i) }

/-- Accumulator inside the subtype loop (`sl` is the slash). -/
def accS (L : List Nat) (sl i : Nat) : Acc :=
  { typ := lower (L.take sl), sub := lower ((L.take i).drop (sl + 1)), out := lower (L.take i) }

theorem parse_type_loop_spec (s : Slice U8) (i : Usize) (T : Res ParseErr MimeObs)
    (hi : i.val ≤ s.length) (hT : R (bv s) .ty (accT (bv s) i.val) i.val = T) :
    parse.adapted.parse_type_loop s i ⦃ r => match r with
      | .Ok sl => 0 < sl.val ∧ sl.val < s.length ∧ (bv s)[sl.val]? = some 47 ∧
          R (bv s) .sub (accS (bv s) sl.val (sl.val + 1)) (sl.val + 1) = T
      | .Err e => T = .error (errObs e) ⦄ := by
  unfold parse.adapted.parse_type_loop
  apply loop.spec_decr_nat (fun j : Usize => s.length - j.val)
    (fun j : Usize => j.val ≤ s.length ∧ R (bv s) .ty (accT (bv s) j.val) j.val = T)
  · rintro j ⟨hj, hp⟩
    unfold parse.adapted.parse_type_loop.body
    dsimp only
    split
    · have hj1 : j.val < s.val.length := by simp [Slice.length] at *; scalar_tac
      have hjL : j.val < (bv s).length := by simp [Slice.length]; exact hj1
      step as ⟨c, hc⟩
      have hcL : (bv s)[j.val] = c.val := by simp [bv, hc]
      rw [R_lt _ _ _ _ hjL, hcL] at hp
      step as ⟨b, hb⟩
      split
      · step as ⟨j', hj'⟩
        rename_i htok
        have ht : R (bv s) .ty (accT (bv s) j'.val) j'.val = T := by
          rw [← hp]
          simp only [relStep, ← hb, htok, ite_true]
          rw [show j'.val = j.val + 1 by scalar_tac]
          congr 1
          simp [accT, Acc.addTyp, lower_take_succ _ _ hjL, hcL]
        and_intros <;> first | exact ht | scalar_tac
      · rename_i htok
        split
        · rename_i h47
          split
          · simp only [spec_ok]
            rename_i hpos
            have hc47 : c.val = 47 := by simp [h47]
            refine ⟨by scalar_tac, by scalar_tac, by rw [List.getElem?_eq_getElem hjL, hcL, hc47], ?_⟩
            rw [← hp]
            have hne : (accT (bv s) j.val).typ ≠ [] := by
              have : (bv s) ≠ [] := by intro h; simp [h] at hjL
              simp [accT, lower, this]; scalar_tac
            simp only [relStep, ← hb, htok, hc47, hne, Bool.false_eq_true, ite_false, ne_eq, not_false_eq_true, and_self, ite_true]
            congr 1
            have hd : ((bv s).take (j.val+1)).drop (j.val+1) = [] := List.drop_of_length_le (by simp)
            simp only [accS, accT, Acc.emit, hd]
            rw [lower_take_succ _ _ hjL, hcL, hc47, lowerByte_47]
            rfl
          · simp only [spec_ok]
            rename_i hpos
            have hc47 : c.val = 47 := by simp [h47]
            have hj0 : j.val = 0 := by scalar_tac
            rw [← hp]
            have h47t : isTchar 47 = false := by decide
            simp [relStep, ← hb, htok, hc47, accT, hj0, errObs, hcL, h47t, lower]
        · simp only [spec_ok]
          rename_i h47
          have hc47 : c.val ≠ 47 := fun e => h47 (UScalar.eq_of_val_eq (by simp [e]))
          rw [← hp]
          simp [relStep, ← hb, htok, hc47, errObs, hcL]
    · simp only [spec_ok]
      rw [← hp, R_ge _ _ _ _ (by simp; scalar_tac)]
      simp [relEof, errObs]
  · exact ⟨hi, hT⟩

/-! ## Subtype loop -/

theorem lastPlus_append (xs : List Nat) (b : Nat) : ∀ (k : Nat) (acc : Option Nat),
    lastPlus k acc (xs ++ [b]) =
      (if b = 43 ∧ 1 ≤ k + xs.length then some (k + xs.length) else lastPlus k acc xs) := by
  induction xs with
  | nil => intro k acc; simp [lastPlus]
  | cons x xs ih =>
    intro k acc
    simp only [List.cons_append, lastPlus]
    rw [ih]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem lowerByte_eq_43 (b : Nat) : lowerByte b = 43 ↔ b = 43 := by
  unfold lowerByte; split <;> omega

theorem lastPlus_lower (xs : List Nat) : ∀ (k : Nat) (acc : Option Nat),
    lastPlus k acc (lower xs) = lastPlus k acc xs := by
  induction xs with
  | nil => intro k acc; simp [lower, lastPlus]
  | cons x xs ih =>
    intro k acc
    have := ih (k + 1) (if lowerByte x = 43 ∧ 1 ≤ k then some k else acc)
    simp only [lower, List.map_cons, lastPlus] at this ⊢
    rw [this]; simp only [lowerByte_eq_43]

/-- Plus bookkeeping of the subtype loop: the last `+` after the first subtype byte. -/
def PlusInv (L : List Nat) (start i : Nat) (plus : Option Usize) : Prop :=
  plus.map (·.val) = (lastPlus 0 none ((L.take i).drop start)).map (· + start)

/-- Accumulator right after the `;` that ends the subtype (`sl` slash, `semi` semicolon). -/
def accP0 (L : List Nat) (sl semi : Nat) : Acc :=
  { typ := lower (L.take sl), sub := lower ((L.take semi).drop (sl + 1)), out := lower (L.take (semi + 1)) }

theorem plusInv_step (L : List Nat) (start j : Nat) (p p' : Option Usize)
    (hp : PlusInv L start j p) (hj : j < L.length) (hs : start ≤ j)
    (hp' : p'.map (·.val) = if L[j] = 43 ∧ start < j then some j else p.map (·.val)) :
    PlusInv L start (j + 1) p' := by
  unfold PlusInv at *
  rw [hp', List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.drop_append_of_le_length (by rw [List.length_take]; omega), lastPlus_append]
  have hl : ((L.take j).drop start).length = j - start := by simp; omega
  rw [hl]
  by_cases h : L[j] = 43 ∧ start < j
  · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
    simp only [Option.map_some]; congr 1; omega
  · have : ¬ (L[j] = 43 ∧ 1 ≤ 0 + (j - start)) := by omega
    rw [if_neg h, if_neg this, hp]

theorem parse_subtype_loop_spec (s : Slice U8) (sl : Nat) (plus : Option Usize) (i start : Usize)
    (T : Res ParseErr MimeObs) (hstart : start.val = sl + 1) (hsi : start.val ≤ i.val) (hi : i.val ≤ s.length)
    (hplus : PlusInv (bv s) start.val i.val plus)
    (hT : R (bv s) .sub (accS (bv s) sl i.val) i.val = T) :
    parse.adapted.parse_subtype_loop s start plus i ⦃ r => match r with
      | .Ok (p, none) => PlusInv (bv s) start.val s.length p ∧
          T = relEof .sub (accS (bv s) sl s.length)
      | .Ok (p, some semi) => start.val < semi.val ∧ semi.val < s.length ∧ (bv s)[semi.val]? = some 59 ∧
          PlusInv (bv s) start.val semi.val p ∧
          R (bv s) .pname (accP0 (bv s) sl semi.val) (semi.val + 1) = T
      | .Err e => T = .error (errObs e) ⦄ := by
  unfold parse.adapted.parse_subtype_loop
  apply loop.spec_decr_nat (fun st : Option Usize × Usize => s.length - st.2.val)
    (fun st : Option Usize × Usize => start.val ≤ st.2.val ∧ st.2.val ≤ s.length ∧
      PlusInv (bv s) start.val st.2.val st.1 ∧ R (bv s) .sub (accS (bv s) sl st.2.val) st.2.val = T)
  · rintro ⟨p, j⟩ ⟨hsj, hj, hpj, hp⟩
    dsimp only at hsj hj hpj hp
    unfold parse.adapted.parse_subtype_loop.body
    dsimp only
    split
    · have hj1 : j.val < s.val.length := by simp [Slice.length] at *; scalar_tac
      have hjL : j.val < (bv s).length := by simp [Slice.length]; exact hj1
      step as ⟨c, hc⟩
      have hcL : (bv s)[j.val] = c.val := by simp [bv, hc]
      rw [R_lt _ _ _ _ hjL, hcL] at hp
      have hsubne : ((accS (bv s) sl j.val).sub ≠ []) ↔ start.val < j.val := by
        simp [accS, lower]; omega
      have hnext : ∀ j' : Usize, j'.val = j.val + 1 → isTchar c.val = true →
          R (bv s) .sub (accS (bv s) sl j'.val) j'.val = R (bv s) .sub ((accS (bv s) sl j.val).addSub c.val) (j.val + 1) := by
        intro j' hj' _
        rw [hj']; congr 1
        simp only [accS, Acc.addSub]
        rw [lower_take_succ _ _ hjL, hcL, List.take_add_one, List.getElem?_eq_getElem hjL, hcL]
        simp [lower, List.drop_append_of_le_length (show sl + 1 ≤ ((bv s).take j.val).length by rw [List.length_take]; simp only [bv_length]; omega)]
      have h59t : isTchar 59 = false := by decide
      have h43t : isTchar 43 = true := by decide
      split
      · rename_i h43
        have hc43 : c.val = 43 := by simp [h43]
        split
        · rename_i hgt
          step as ⟨j', hj'⟩
          have hs : start.val < j.val := by scalar_tac
          refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
          · rw [show j'.val = j.val + 1 by scalar_tac]
            apply plusInv_step _ _ _ p _ hpj hjL hsj
            simp [hcL, hc43, hs]
          · rw [hnext j' (by scalar_tac) (by rw [hc43]; exact h43t), ← hp]
            have : ¬ (c.val = 59) := by omega
            simp [relStep, this, hc43, h43t]
        · rename_i hngt
          have hs : ¬ start.val < j.val := by scalar_tac
          split
          · rename_i h59; have : c.val = 59 := by simp [h59]
            omega
          · step as ⟨b, hb⟩
            split
            · step as ⟨j', hj'⟩
              refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
              · rw [show j'.val = j.val + 1 by scalar_tac]
                apply plusInv_step _ _ _ p _ hpj hjL hsj
                simp [hcL, hc43, hs]
              · rw [hnext j' (by scalar_tac) (by rw [hc43]; exact h43t), ← hp]
                have : ¬ (c.val = 59) := by omega
                simp [relStep, this, hc43, h43t]
            · rename_i hnb; rw [hb, hc43] at hnb; simp [h43t] at hnb
      · rename_i hn43
        have hc43 : c.val ≠ 43 := fun e => hn43 (UScalar.eq_of_val_eq (by simp [e]))
        split
        · rename_i h59
          have hc59 : c.val = 59 := by simp [h59]
          split
          · rename_i hgt
            simp only [spec_ok]
            have hs : start.val < j.val := by scalar_tac
            refine ⟨hs, by scalar_tac, by rw [List.getElem?_eq_getElem hjL, hcL, hc59], ?_, ?_⟩
            · exact hpj
            · rw [← hp]
              have hne : (accS (bv s) sl j.val).sub ≠ [] := hsubne.mpr hs
              simp only [relStep, hc59, hne, ne_eq, not_false_eq_true, and_self, if_true]
              congr 1
              simp only [accP0, accS, Acc.emit, hstart]
              rw [lower_take_succ _ _ hjL, hcL, hc59, lowerByte_59]
          · rename_i hngt
            have hs : ¬ start.val < j.val := by scalar_tac
            step as ⟨b, hb⟩
            split
            · rename_i hb'; rw [hb, hc59] at hb'; simp [h59t] at hb'
            · simp only [spec_ok]
              rw [← hp]
              have he : ¬ (accS (bv s) sl j.val).sub ≠ [] := fun h => hs (hsubne.mp h)
              simp only [relStep, hc59, he, and_false, if_false, h59t, Bool.false_eq_true]
              simp [errObs, hc59]
        · rename_i hn59
          have hc59 : c.val ≠ 59 := fun e => hn59 (UScalar.eq_of_val_eq (by simp [e]))
          step as ⟨b, hb⟩
          split
          · step as ⟨j', hj'⟩
            rename_i htok
            refine ⟨by scalar_tac, by scalar_tac, ?_, ?_, by scalar_tac⟩
            · rw [show j'.val = j.val + 1 by scalar_tac]
              apply plusInv_step _ _ _ p _ hpj hjL hsj
              simp [hcL, hc43]
            · rw [hnext j' (by scalar_tac) (by rw [← hb]; exact htok), ← hp]
              simp [relStep, hc59, ← hb, htok]
          · simp only [spec_ok]
            rename_i htok
            rw [← hp]
            simp [relStep, hc59, ← hb, htok, errObs]
    · simp only [spec_ok]
      have hjn : j.val = s.length := by scalar_tac
      rw [← hp, R_ge _ _ _ _ (by rw [bv_length]; omega), hjn]
      refine ⟨?_, rfl⟩
      rw [← hjn]; exact hpj
  · exact ⟨hsi, hi, hplus, hT⟩

/-! ## Parameter phase: pointwise normalisation of the consumed input -/

def inR (rs : List (Nat × Nat)) (k : Nat) : Bool := rs.any (fun r => decide (r.1 ≤ k ∧ k < r.2))

def normAt (L : List Nat) (rs : List (Nat × Nat)) (k : Nat) : Nat :=
  if inR rs k then lowerByte (L.getD k 0) else L.getD k 0

/-- The consumed prefix of length `k` with the given ranges lowercased. -/
def norm (L : List Nat) (rs : List (Nat × Nat)) (k : Nat) : List Nat := (List.range k).map (normAt L rs)

theorem norm_succ (L : List Nat) (rs : List (Nat × Nat)) (k : Nat) :
    norm L rs (k + 1) = norm L rs k ++ [normAt L rs k] := by
  simp [norm, List.range_succ]

theorem norm_congr (L : List Nat) (rs rs' : List (Nat × Nat)) (k : Nat)
    (h : ∀ j, j < k → inR rs j = inR rs' j) : norm L rs k = norm L rs' k := by
  unfold norm normAt
  apply List.map_congr_left
  intro j hj; simp at hj; rw [h j hj]

theorem inR_append (rs rs' : List (Nat × Nat)) (k : Nat) : inR (rs ++ rs') k = (inR rs k || inR rs' k) := by
  simp [inR, List.any_append]

theorem inR_single (a b k : Nat) : inR [(a, b)] k = decide (a ≤ k ∧ k < b) := by simp [inR]

/-- All ranges end at or before `k`. -/
def Below (rs : List (Nat × Nat)) (k : Nat) : Prop := ∀ r ∈ rs, r.2 ≤ k

theorem inR_below (rs : List (Nat × Nat)) (k j : Nat) (h : Below rs k) (hj : k ≤ j) : inR rs j = false := by
  simp only [inR, List.any_eq_false]
  intro r hr; have := h r hr; simp; omega

theorem norm_lower_take (L : List Nat) (semi k : Nat) (hk : k ≤ L.length) (hfix : ∀ j, semi ≤ j → j < k → lowerByte (L.getD j 0) = L.getD j 0) :
    norm L [(0, semi)] k = lower (L.take k) := by
  apply List.ext_getElem
  · simp [norm, lower]; omega
  · intro j h1 h2
    simp [norm, normAt, inR, lower] at h1 ⊢
    have hj : j < L.length := by omega
    have hg : L[j]?.getD 0 = L[j] := by simp [List.getElem?_eq_getElem hj]
    by_cases hs : j < semi
    · simp [hs, hg]
    · simp [hs, hg]
      have := hfix j (by omega) h1
      rw [List.getD_eq_getElem _ _ hj] at this
      rw [this]

/-- Accumulator of the parameter phase. -/
def mkAcc (L : List Nat) (sl semi : Nat) (pars : List Param) (out nm vl : List Nat) : Acc :=
  { typ := lower (L.take sl), sub := lower ((L.take semi).drop (sl + 1)), out := out,
    params := pars, «name» := nm, value := vl }

def slc (L : List Nat) (r : Nat × Nat) : List Nat := (L.take r.2).drop r.1

/-- Observable parameter of a pair of ranges into the original input. -/
def pObs (L : List Nat) (p : (Nat × Nat) × (Nat × Nat)) : Param :=
  let nm := lower (slc L p.1)
  ⟨nm, if isCharset nm then lower (slc L p.2) else slc L p.2, isCharset nm⟩

/-- Ranges lowercased by the release: names, and values of `charset` parameters. -/
def pRanges (L : List Nat) (p : (Nat × Nat) × (Nat × Nat)) : List (Nat × Nat) :=
  p.1 :: (if isCharset (lower (slc L p.1)) then [p.2] else [])

def allRanges (L : List Nat) (semi : Nat) (ps : List ((Nat × Nat) × (Nat × Nat))) : List (Nat × Nat) :=
  (0, semi) :: ps.flatMap (pRanges L)

theorem norm_ext_in (L : List Nat) (rs : List (Nat × Nat)) (j : Nat) (hj : j < L.length) (h : inR rs j = true) :
    norm L rs (j + 1) = norm L rs j ++ [lowerByte L[j]] := by
  rw [norm_succ]; simp [normAt, h, List.getElem?_eq_getElem hj]

theorem norm_ext_out (L : List Nat) (rs : List (Nat × Nat)) (j : Nat) (hj : j < L.length) (h : inR rs j = false) :
    norm L rs (j + 1) = norm L rs j ++ [L[j]] := by
  rw [norm_succ]; simp [normAt, h, List.getElem?_eq_getElem hj]

theorem slc_succ (L : List Nat) (a b : Nat) (hab : a ≤ b) (hb : b < L.length) :
    slc L (a, b + 1) = slc L (a, b) ++ [L[b]] := by
  simp only [slc]
  rw [List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some,
    List.drop_append_of_le_length (by rw [List.length_take]; omega)]

theorem slc_empty (L : List Nat) (a : Nat) : slc L (a, a) = [] := by
  simp [slc]

theorem lower_append (a b : List Nat) : lower (a ++ b) = lower a ++ lower b := by simp [lower]

theorem lower_eq_nil (a : List Nat) : lower a = [] ↔ a = [] := by simp [lower]

theorem slc_eq_nil (L : List Nat) (a b : Nat) (hb : b ≤ L.length) : slc L (a, b) = [] ↔ b ≤ a := by
  simp [slc]; omega

theorem scan_name_loop_spec (s : Slice U8) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat))
    (start i : Usize) (T : Res ParseErr MimeObs)
    (hsi : start.val ≤ i.val) (hi : i.val ≤ s.length) (hbelow : Below rs start.val) (hsl : start.val < s.length)
    (hT : R (bv s) .pname (mkAcc (bv s) sl semi pars (norm (bv s) (rs ++ [(start.val, i.val)]) i.val)
            (lower (slc (bv s) (start.val, i.val))) []) i.val = T) :
    parse.adapted.scan_name_loop s start i ⦃ r => match r with
      | .Ok (.Skip nx) => nx.val = start.val + 1 ∧ start.val < s.length ∧ (bv s)[start.val]? = some 32 ∧
          R (bv s) .pname (mkAcc (bv s) sl semi pars (norm (bv s) rs (start.val + 1)) [] []) (start.val + 1) = T
      | .Ok (.Eq e) => start.val < e.val ∧ e.val < s.length ∧ (bv s)[e.val]? = some 61 ∧
          R (bv s) .val (mkAcc (bv s) sl semi pars (norm (bv s) (rs ++ [(start.val, e.val)]) (e.val + 1))
            (lower (slc (bv s) (start.val, e.val))) []) (e.val + 1) = T
      | .Err e => T = .error (errObs e) ⦄ := by
  unfold parse.adapted.scan_name_loop
  apply loop.spec_decr_nat (fun j : Usize => s.length - j.val)
    (fun j : Usize => start.val ≤ j.val ∧ j.val ≤ s.length ∧
      R (bv s) .pname (mkAcc (bv s) sl semi pars (norm (bv s) (rs ++ [(start.val, j.val)]) j.val)
            (lower (slc (bv s) (start.val, j.val))) []) j.val = T)
  · rintro j ⟨hsj, hj, hp⟩
    unfold parse.adapted.scan_name_loop.body
    dsimp only
    have h32t : isTchar 32 = false := by decide
    have h61t : isTchar 61 = false := by decide
    split
    · have hj1 : j.val < s.val.length := by simp [Slice.length] at *; scalar_tac
      have hjL : j.val < (bv s).length := by simp [Slice.length]; exact hj1
      step as ⟨c, hc⟩
      have hcL : (bv s)[j.val] = c.val := by simp [bv, hc]
      rw [R_lt _ _ _ _ hjL, hcL] at hp
      have hnm : (lower (slc (bv s) (start.val, j.val)) = []) ↔ j.val = start.val := by
        rw [lower_eq_nil, slc_eq_nil _ _ _ (by omega)]; omega
      have hjrs : inR rs j.val = false := inR_below rs start.val j.val hbelow hsj
      -- token byte: extend the name
      have htokcase : ∀ j' : Usize, j'.val = j.val + 1 → isTchar c.val = true →
          R (bv s) .pname (mkAcc (bv s) sl semi pars (norm (bv s) (rs ++ [(start.val, j'.val)]) j'.val)
            (lower (slc (bv s) (start.val, j'.val))) []) j'.val = T := by
        intro j' hj' ht
        rw [← hp]
        have hn32 : ¬ (c.val = 32 ∧ lower (slc (bv s) (start.val, j.val)) = []) := by
          intro h; rw [h.1] at ht; simp [h32t] at ht
        simp only [relStep, mkAcc, hn32, ht, if_false, if_true]
        rw [hj']
        congr 1
        simp only [mkAcc, Acc.addName]
        rw [slc_succ _ _ _ hsj hjL, lower_append, hcL]
        rw [norm_ext_in _ _ _ hjL (by rw [inR_append, inR_single]; simp; omega)]
        rw [norm_congr _ (rs ++ [(start.val, j.val + 1)]) (rs ++ [(start.val, j.val)]) j.val
          (by intro k hk; rw [inR_append, inR_append, inR_single, inR_single]; congr 1
              simp only [decide_eq_decide]; omega), hcL]
        rfl
      have hjout : inR (rs ++ [(start.val, j.val)]) j.val = false := by
        rw [inR_append, hjrs, inR_single]; simp
      split
      · rename_i h32
        have hc32 : c.val = 32 := by simp [h32]
        split
        · rename_i hjs
          have hjs' : j.val = start.val := by simp [hjs]
          step as ⟨j', hj'⟩
          refine ⟨by scalar_tac, by omega, by rw [← hjs', List.getElem?_eq_getElem hjL, hcL, hc32], ?_⟩
          rw [← hp]
          have hn : lower (slc (bv s) (start.val, j.val)) = [] := hnm.mpr hjs'
          simp only [relStep, mkAcc, hc32, hn, and_self, if_true]
          rw [← hjs']
          congr 1
          simp only [mkAcc, Acc.emit]
          rw [norm_ext_out _ _ _ hjL hjrs, hcL, hc32, norm_congr _ rs (rs ++ [(j.val, j.val)]) j.val
            (by intro k hk; rw [inR_append, inR_single]; simp)]
        · rename_i hjs
          have hjs' : j.val ≠ start.val := fun e => hjs (UScalar.eq_of_val_eq e)
          step as ⟨b, hb⟩
          have hb' : b = false := by rw [hb, hc32]; exact h32t
          simp only [hb', Bool.false_eq_true, if_false]
          have : ¬ (c = 61#u8) := by intro e; rw [e] at hc32; simp at hc32
          simp only [this, if_false, spec_ok]
          rw [← hp]
          have hn : lower (slc (bv s) (start.val, j.val)) ≠ [] := fun e => hjs' (hnm.mp e)
          simp [relStep, mkAcc, hc32, hn, h32t, errObs]
      · rename_i h32
        have hc32 : c.val ≠ 32 := fun e => h32 (UScalar.eq_of_val_eq (by simp [e]))
        step as ⟨b, hb⟩
        split
        · rename_i htok
          step as ⟨j', hj'⟩
          refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
          exact htokcase j' hj' (by rw [← hb]; exact htok)
        · rename_i htok
          have htok' : isTchar c.val = false := by rw [← hb]; simpa using htok
          split
          · rename_i h61
            have hc61 : c.val = 61 := by simp [h61]
            split
            · rename_i hgt
              simp only [spec_ok]
              have hs : start.val < j.val := by scalar_tac
              refine ⟨hs, hj1, by rw [List.getElem?_eq_getElem hjL, hcL, hc61], ?_⟩
              rw [← hp]
              have hn : lower (slc (bv s) (start.val, j.val)) ≠ [] := fun e => by have := hnm.mp e; omega
              simp only [relStep, mkAcc, hc32, false_and, if_false, htok', Bool.false_eq_true, hc61, ne_eq, hn,
                not_false_eq_true, and_self, if_true]
              congr 1
              simp only [mkAcc, Acc.emit]
              rw [norm_ext_out _ _ _ hjL hjout, hcL, hc61]
            · rename_i hngt
              simp only [spec_ok]
              have hs : j.val = start.val := by scalar_tac
              rw [← hp]
              have hn : lower (slc (bv s) (start.val, j.val)) = [] := hnm.mpr hs
              simp [relStep, mkAcc, hc32, htok', hc61, hn, errObs, h61t]
          · rename_i h61
            have hc61 : c.val ≠ 61 := fun e => h61 (UScalar.eq_of_val_eq (by simp [e]))
            simp only [spec_ok]
            rw [← hp]
            simp [relStep, mkAcc, hc32, htok', hc61, errObs]
    · simp only [spec_ok]
      rw [← hp, R_ge _ _ _ _ (by rw [bv_length]; scalar_tac)]
      have hne : lower (slc (bv s) (start.val, j.val)) ≠ [] := by
        rw [Ne, lower_eq_nil, slc_eq_nil _ _ _ (by simp; omega)]; scalar_tac
      simp [relEof, mkAcc, errObs, hne]
  · exact ⟨hsi, hi, hT⟩

/-! ## Value loop -/

def valT (ch : Bool) (l : List Nat) : List Nat := if ch then lower l else l

def cvR (ch : Bool) (r : Nat × Nat) : List (Nat × Nat) := if ch then [r] else []

theorem inR_cvR (ch : Bool) (a b k : Nat) : inR (cvR ch (a, b)) k = (ch && decide (a ≤ k ∧ k < b)) := by
  cases ch <;> simp [cvR, inR]

/-- Accumulator inside the value loop: name range `(st, e)`, value bytes from `v0` to `j`. -/
def accV (L : List Nat) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat)) (st e v0 j : Nat) : Acc :=
  let nm := lower (slc L (st, e))
  mkAcc L sl semi pars (norm L (rs ++ [(st, e)] ++ cvR (isCharset nm) (v0, j)) j) nm
    (valT (isCharset nm) (slc L (v0, j)))

/-- Accumulator at the top of the parameter loop after a parameter has been added. -/
def accTop (L : List Nat) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat)) (k : Nat) : Acc :=
  mkAcc L sl semi pars (norm L rs k) [] []

theorem pRanges_eq (L : List Nat) (st e v0 v1 : Nat) :
    pRanges L ((st, e), (v0, v1)) = (st, e) :: cvR (isCharset (lower (slc L (st, e)))) (v0, v1) := by
  simp [pRanges, cvR]

theorem finish_accV (L : List Nat) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat)) (st e v0 j : Nat) :
    (accV L sl semi pars rs st e v0 j).finish =
      mkAcc L sl semi (pars ++ [pObs L ((st, e), (v0, j))]) (norm L (rs ++ pRanges L ((st, e), (v0, j))) j) [] [] := by
  simp only [accV, Acc.finish, mkAcc, pObs, pRanges_eq, valT]
  congr 1
  simp [List.append_assoc]

section ValueLoop
variable (L : List Nat) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat)) (st e : Nat)

theorem inR_V_out (hb : Below rs st) (hse : st ≤ e) (v0 j : Nat) (hj : e < j) :
    inR (rs ++ [(st, e)] ++ cvR (isCharset (lower (slc L (st, e)))) (v0, j)) j = false := by
  rw [inR_append, inR_append, inR_below rs st j hb (by omega), inR_single, inR_cvR]; simp; omega

theorem accV_addVal (hb : Below rs st) (hse : st ≤ e) (v0 j : Nat) (hv : e < v0) (hvj : v0 ≤ j) (hj : j < L.length) :
    accV L sl semi pars rs st e v0 (j + 1) = (accV L sl semi pars rs st e v0 j).addVal L[j] := by
  simp only [accV, Acc.addVal, mkAcc]
  congr 1
  · by_cases hc : isCharset (lower (slc L (st, e))) = true
    swap
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, if_false]
      rw [norm_ext_out _ _ _ hj (by rw [inR_append, inR_append, inR_below rs st j hb (by omega), inR_single, inR_cvR]; simp [hc]; omega)]
      rw [norm_congr L _ (rs ++ [(st, e)] ++ cvR false (v0, j)) j
        (by intro k hk; rw [inR_append, inR_append, inR_append, inR_append, inR_cvR, inR_cvR]; simp)]
    · simp only [hc, if_true]
      rw [norm_ext_in _ _ _ hj (by rw [inR_append, inR_cvR]; simp; omega)]
      rw [norm_congr L _ (rs ++ [(st, e)] ++ cvR true (v0, j)) j
        (by intro k hk; rw [inR_append, inR_append, inR_append, inR_append, inR_cvR, inR_cvR]; congr 1
            simp only [Bool.true_and, decide_eq_decide]; omega)]
  · rw [slc_succ _ _ _ hvj hj]
    by_cases hc : isCharset (lower (slc L (st, e))) = true
    · simp only [valT, hc, if_true, lower_append]; rfl
    · simp only [Bool.not_eq_true] at hc; simp only [valT, hc, Bool.false_eq_true, if_false]

theorem accV_quote (hb : Below rs st) (hse : st ≤ e) (j : Nat) (hj : e < j) (hjL : j < L.length) (h34 : L[j] = 34) :
    accV L sl semi pars rs st e (j + 1) (j + 1) = (accV L sl semi pars rs st e j j).emit 34 := by
  simp only [accV, Acc.emit, mkAcc, slc_empty]
  congr 1
  have hout : inR (rs ++ [(st, e)] ++ cvR (isCharset (lower (slc L (st, e)))) (j + 1, j + 1)) j = false := by
    rw [inR_append, inR_append, inR_below rs st j hb (by omega), inR_single, inR_cvR]; simp; omega
  rw [norm_ext_out _ _ _ hjL hout, h34]
  congr 1
  apply norm_congr
  intro k hk; rw [inR_append, inR_append, inR_append, inR_append, inR_cvR, inR_cvR]
  congr 1; congr 1; simp only [decide_eq_decide]; omega

theorem accV_finish_emit (hb : Below rs st) (hse : st ≤ e) (v0 j : Nat) (hj : e < j) (hjL : j < L.length) :
    (accV L sl semi pars rs st e v0 j).finish.emit L[j] =
      accTop L sl semi (pars ++ [pObs L ((st, e), (v0, j))]) (rs ++ pRanges L ((st, e), (v0, j))) (j + 1) := by
  rw [finish_accV]
  simp only [Acc.emit, accTop, mkAcc]
  rw [norm_ext_out _ _ _ hjL]
  rw [pRanges_eq, ← List.singleton_append, ← List.append_assoc]
  exact inR_V_out L rs st e hb hse v0 j hj

theorem slc_val_nil (v0 j : Nat) (hj : j ≤ L.length) (ch : Bool) :
    valT ch (slc L (v0, j)) = [] ↔ j ≤ v0 := by
  rw [← slc_eq_nil L v0 j hj]; cases ch <;> simp [valT, lower]

end ValueLoop

theorem scan_value_loop_spec (s : Slice U8) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat))
    (st e : Nat) (v0 j : Usize) (q : Bool) (T : Res ParseErr MimeObs)
    (hb : Below rs st) (hse : st < e) (hv : e < v0.val) (hvj : v0.val ≤ j.val) (hj : j.val ≤ s.length)
    (hq : q = false → v0.val = e + 1)
    (hT : R (bv s) (if q then .quo else .val) (accV (bv s) sl semi pars rs st e v0.val j.val) j.val = T) :
    parse.adapted.scan_value_loop s v0 j q ⦃ r => match r with
      | .Ok v => (v.value.1.val ≤ v.value.2.val ∧ e < v.value.1.val ∧ v.value.2.val ≤ s.length) ∧
          (v.is_quoted = false → v.value.1.val = e + 1 ∧ v.start.val ≤ s.length ∧
            R (bv s) .pname (accTop (bv s) sl semi (pars ++ [pObs (bv s) ((st, e), (v.value.1.val, v.value.2.val))])
              (rs ++ pRanges (bv s) ((st, e), (v.value.1.val, v.value.2.val))) v.start.val) v.start.val = T ∧
            ((v.value.2.val = s.length ∧ v.start.val = s.length) ∨
              (v.value.2.val < s.length ∧ (bv s)[v.value.2.val]? = some 59 ∧ v.start.val = v.value.2.val + 1))) ∧
          (v.is_quoted = true → v.pos.val = v.value.2.val + 1 ∧ v.value.2.val < s.length ∧
            R (bv s) .ws (accTop (bv s) sl semi (pars ++ [pObs (bv s) ((st, e), (v.value.1.val, v.value.2.val))])
              (rs ++ pRanges (bv s) ((st, e), (v.value.1.val, v.value.2.val))) v.pos.val) v.pos.val = T)
      | .Err err => T = .error (errObs err) ⦄ := by
  unfold parse.adapted.scan_value_loop
  apply loop.spec_decr_nat (fun x : Usize × Usize × Bool => s.length - x.2.1.val + (if x.2.2 then 0 else 1))
    (fun x : Usize × Usize × Bool => e < x.1.val ∧ x.1.val ≤ x.2.1.val ∧ x.2.1.val ≤ s.length ∧
      (x.2.2 = false → x.1.val = e + 1) ∧
      R (bv s) (if x.2.2 then .quo else .val) (accV (bv s) sl semi pars rs st e x.1.val x.2.1.val) x.2.1.val = T)
  · rintro ⟨w0, k, qq⟩ ⟨hw, hwk, hk, hqq, hp⟩
    dsimp only at hw hwk hk hqq hp
    unfold parse.adapted.scan_value_loop.body
    dsimp only
    have h34t : isTchar 34 = false := by decide
    have h59t : isTchar 59 = false := by decide
    have h34r : isRestrictedQuoted 34 = true := by decide
    split
    · have hk1 : k.val < s.val.length := by simp [Slice.length] at *; scalar_tac
      have hkL : k.val < (bv s).length := by simp [Slice.length]; exact hk1
      step as ⟨c, hc⟩
      have hcL : (bv s)[k.val] = c.val := by simp [bv, hc]
      rw [R_lt _ _ _ _ hkL, hcL] at hp
      have hvnil : ∀ ch, valT ch (slc (bv s) (w0.val, k.val)) = [] ↔ k.val ≤ w0.val :=
        fun ch => slc_val_nil (bv s) w0.val k.val (by omega) ch
      have haddv : ∀ k' : Usize, k'.val = k.val + 1 →
          accV (bv s) sl semi pars rs st e w0.val k'.val = (accV (bv s) sl semi pars rs st e w0.val k.val).addVal c.val := by
        intro k' hk'; rw [hk', accV_addVal (bv s) sl semi pars rs st e hb (by omega) w0.val k.val hw hwk hkL, hcL]
      split
      · -- quoted
        rename_i hqt
        simp only [hqt, if_true] at hp
        split
        · rename_i h34
          have hc34 : c.val = 34 := by simp [h34]
          split
          · rename_i hgt
            step as ⟨k1, hk1'⟩
            have hlt : w0.val < k.val := by scalar_tac
            have hne : (accV (bv s) sl semi pars rs st e w0.val k.val).value ≠ [] := by
              simp only [accV, mkAcc]; rw [Ne, hvnil]; omega
            refine ⟨by omega, hw, by omega, fun h => absurd h (by decide), fun _ => ⟨hk1', by simpa using hkL, ?_⟩⟩
            rw [← hp, hk1']
            simp only [relStep, hc34, ne_eq, hne, not_false_eq_true, and_self, if_true]
            have := accV_finish_emit (bv s) sl semi pars rs st e hb (by omega) w0.val k.val (by omega) hkL
            rw [hcL, hc34] at this
            rw [← this]
          · rename_i hngt
            have hkw : k.val = w0.val := by scalar_tac
            have hnil : (accV (bv s) sl semi pars rs st e w0.val k.val).value = [] := by
              simp only [accV, mkAcc]; rw [hvnil]; omega
            step as ⟨b, hb'⟩
            have hbt : b = true := by rw [hb', hc34]; exact h34r
            simp only [hbt, if_true]
            step as ⟨k1, hk1'⟩
            and_intros
            all_goals (try (first | omega | scalar_tac | (intro h; simp [hqt] at h)))
            try (rw [hqt]; simp only [if_true])
            rw [haddv k1 hk1', hk1', ← hp]
            simp [relStep, hc34, hnil, h34r]
        · rename_i h34
          have hc34 : c.val ≠ 34 := fun e => h34 (UScalar.eq_of_val_eq (by simp [e]))
          step as ⟨b, hb'⟩
          split
          · rename_i hbt
            step as ⟨k1, hk1'⟩
            and_intros
            all_goals (try (first | omega | scalar_tac | (intro h; simp [hqt] at h)))
            try (rw [hqt]; simp only [if_true])
            rw [haddv k1 hk1', hk1', ← hp]
            have : isRestrictedQuoted c.val = true := by rw [← hb']; exact hbt
            simp [relStep, hc34, this]
          · rename_i hbt
            apply (WP.spec_ok _).mpr
            have : isRestrictedQuoted c.val = false := by rw [← hb']; simpa using hbt
            rw [← hp]; simp [relStep, hc34, this, errObs]
      · -- unquoted
        rename_i hqt
        have hqf : qq = false := by simpa using hqt
        have hw1 : w0.val = e + 1 := hqq hqf
        simp only [hqf, Bool.false_eq_true, if_false] at hp
        split
        · rename_i h34
          have hc34 : c.val = 34 := by simp [h34]
          split
          · rename_i hkw
            have hkw' : k.val = w0.val := by simp [hkw]
            have hnil : (accV (bv s) sl semi pars rs st e w0.val k.val).value = [] := by
              simp only [accV, mkAcc]; rw [hvnil]; omega
            step as ⟨k1, hk1'⟩
            and_intros
            all_goals (try (first | omega | scalar_tac | (intro h; simp at h)))
            try simp only [if_true]
            rw [hk1', accV_quote (bv s) sl semi pars rs st e hb (by omega) k.val (by omega) hkL (by rw [hcL, hc34]), ← hp]
            rw [← hkw'] at hnil
            simp [relStep, hc34, hnil, ← hkw']
          · rename_i hkw
            have hkw' : k.val ≠ w0.val := fun e => hkw (UScalar.eq_of_val_eq e)
            have hne : (accV (bv s) sl semi pars rs st e w0.val k.val).value ≠ [] := by
              simp only [accV, mkAcc]; rw [Ne, hvnil]; omega
            step as ⟨b, hb'⟩
            have hbf : b = false := by rw [hb', hc34]; exact h34t
            simp only [hbf, Bool.false_eq_true, if_false]
            have : ¬ (c = 59#u8) := by intro h; rw [h] at hc34; simp at hc34
            simp only [this, if_false]
            apply (WP.spec_ok _).mpr
            rw [← hp]; simp [relStep, hc34, hne, h34t, errObs]
        · rename_i h34
          have hc34 : c.val ≠ 34 := fun e => h34 (UScalar.eq_of_val_eq (by simp [e]))
          step as ⟨b, hb'⟩
          split
          · rename_i hbt
            step as ⟨k1, hk1'⟩
            and_intros
            all_goals (try (first | omega | scalar_tac | exact hqq | (intro _; exact hw1) | (simp [hqf]; omega)))
            try (rw [hqf]; simp only [Bool.false_eq_true, if_false])
            rw [haddv k1 hk1', hk1', ← hp]
            have : isTchar c.val = true := by rw [← hb']; exact hbt
            simp [relStep, hc34, this]
          · rename_i hbt
            have htf : isTchar c.val = false := by rw [← hb']; simpa using hbt
            split
            · rename_i h59
              have hc59 : c.val = 59 := by simp [h59]
              split
              · rename_i hgt
                have hlt : w0.val < k.val := by scalar_tac
                have hne : (accV (bv s) sl semi pars rs st e w0.val k.val).value ≠ [] := by
                  simp only [accV, mkAcc]; rw [Ne, hvnil]; omega
                step as ⟨k1, hk1'⟩
                refine ⟨by omega, hw, by omega, fun _ => ⟨hw1, by scalar_tac, ?_,
                  Or.inr ⟨by simpa using hkL, by rw [List.getElem?_eq_getElem hkL, hcL, hc59], hk1'⟩⟩, fun h => absurd h (by decide)⟩
                rw [← hp, hk1']
                simp only [relStep, hc34, htf, hc59, ne_eq, hne, not_false_eq_true, and_self, if_true, false_and,
                  if_false, Bool.false_eq_true, h59t, and_false]
                have := accV_finish_emit (bv s) sl semi pars rs st e hb (by omega) w0.val k.val (by omega) hkL
                rw [hcL, hc59] at this
                rw [← this]
              · rename_i hngt
                have hkw : k.val ≤ w0.val := by scalar_tac
                have hnil : (accV (bv s) sl semi pars rs st e w0.val k.val).value = [] := by
                  simp only [accV, mkAcc]; rw [hvnil]; omega
                apply (WP.spec_ok _).mpr
                rw [← hp]; simp [relStep, hc34, htf, hc59, hnil, errObs, h59t]
            · rename_i h59
              have hc59 : c.val ≠ 59 := fun e => h59 (UScalar.eq_of_val_eq (by simp [e]))
              apply (WP.spec_ok _).mpr
              rw [← hp]; simp [relStep, hc34, htf, hc59, errObs]
    · rename_i hge
      have hkn : k.val = s.length := by scalar_tac
      split
      · rename_i hqt
        apply (WP.spec_ok _).mpr
        rw [← hp, R_ge _ _ _ _ (by rw [bv_length]; omega)]
        simp [hqt, relEof, errObs]
      · rename_i hqt
        have hqf : qq = false := by simpa using hqt
        apply (WP.spec_ok _).mpr
        dsimp only
        refine ⟨⟨by scalar_tac, hw, by scalar_tac⟩, fun _ => ⟨hqq hqf, by scalar_tac, ?_,
          Or.inl ⟨by simp [Slice.len, Slice.length], by simp [Slice.len, Slice.length]⟩⟩, fun h => absurd h (by decide)⟩
        have hlen : (Slice.len s).val = k.val := by simp [Slice.len, Slice.length] at *; omega
        rw [hlen, ← hp, R_ge _ _ _ _ (by rw [bv_length]; omega), R_ge _ _ _ _ (by rw [bv_length]; omega)]
        simp only [hqf, Bool.false_eq_true, if_false, relEof]
        rw [finish_accV]
        simp [accTop, mkAcc]
  · exact ⟨hv, hvj, hj, hq, hT⟩


theorem accTop_emit (L : List Nat) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat)) (j : Nat)
    (hj : j < L.length) (h : inR rs j = false) :
    (accTop L sl semi pars rs j).emit L[j] = accTop L sl semi pars rs (j + 1) := by
  simp only [accTop, mkAcc, Acc.emit, norm_ext_out _ _ _ hj h]

theorem scan_ws_loop_spec (s : Slice U8) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat))
    (i : Usize) (T : Res ParseErr MimeObs) (hb : Below rs i.val) (hi : i.val ≤ s.length)
    (hT : R (bv s) .ws (accTop (bv s) sl semi pars rs i.val) i.val = T) :
    parse.adapted.scan_ws_loop s i ⦃ r => match r with
      | .Ok n => i.val ≤ n.val ∧ n.val ≤ s.length ∧ R (bv s) .pname (accTop (bv s) sl semi pars rs n.val) n.val = T
      | .Err err => T = .error (errObs err) ⦄ := by
  unfold parse.adapted.scan_ws_loop
  apply loop.spec_decr_nat (fun j : Usize => s.length - j.val)
    (fun j : Usize => i.val ≤ j.val ∧ j.val ≤ s.length ∧ R (bv s) .ws (accTop (bv s) sl semi pars rs j.val) j.val = T)
  · rintro j ⟨hij, hj, hp⟩
    unfold parse.adapted.scan_ws_loop.body
    dsimp only
    split
    · have hj1 : j.val < s.val.length := by simp [Slice.length] at *; scalar_tac
      have hjL : j.val < (bv s).length := by simp [Slice.length]; exact hj1
      step as ⟨c, hc⟩
      have hcL : (bv s)[j.val] = c.val := by simp [bv, hc]
      have hout : inR rs j.val = false := inR_below rs i.val j.val hb hij
      rw [R_lt _ _ _ _ hjL] at hp
      have hemit := accTop_emit (bv s) sl semi pars rs j.val hjL hout
      rw [hcL] at hp hemit
      split
      · rename_i h59
        have hc59 : c.val = 59 := by simp [h59]
        step as ⟨n, hn⟩
        refine ⟨by omega, by scalar_tac, ?_⟩
        rw [hn, ← hp]; rw [hc59] at hemit ⊢
        simp only [relStep, if_true]
        rw [hemit]
      · rename_i h59
        have hc59 : c.val ≠ 59 := fun e => h59 (UScalar.eq_of_val_eq (by simp [e]))
        split
        · rename_i h32
          have hc32 : c.val = 32 := by simp [h32]
          step as ⟨n, hn⟩
          and_intros
          all_goals (try (first | omega | scalar_tac))
          rw [hn, ← hp]; rw [hc32] at hemit ⊢
          simp only [relStep]
          simp only [show (32:Nat) ≠ 59 by decide, if_false, if_true]
          rw [hemit]
        · rename_i h32
          have hc32 : c.val ≠ 32 := fun e => h32 (UScalar.eq_of_val_eq (by simp [e]))
          apply (WP.spec_ok _).mpr
          rw [← hp]; simp [relStep, hc59, hc32, errObs]
    · apply (WP.spec_ok _).mpr
      have hjn : j.val = s.length := by scalar_tac
      have hlen : (Slice.len s).val = s.length := by simp [Slice.len, Slice.length]
      refine ⟨by rw [hlen]; omega, by rw [hlen], ?_⟩
      rw [← hp, hlen, R_ge _ _ _ _ (by rw [bv_length]), R_ge _ _ _ _ (by rw [bv_length]; omega), hjn]
      simp [relEof, accTop, mkAcc]
  · exact ⟨le_refl _, hi, hT⟩


/-! ## `push_param` -/

abbrev PS := parse.adapted.ParamSourceA

def ixv (p : Indexed × Indexed) : (Nat × Nat) × (Nat × Nat) := ((p.1.1.val, p.1.2.val), (p.2.1.val, p.2.2.val))

def pairsOf : PS → List ((Nat × Nat) × (Nat × Nat))
  | .Utf8 i => [((i.val + 2, i.val + 9), (i.val + 10, i.val + 15))]
  | .Custom _ v => v.val.map ixv
  | .None => []

/-- Shape facts of a parameter source built by the parser. -/
def PsShape (L : List Nat) (semi : Nat) (ps : PS) : Prop :=
  match ps with
  | .Utf8 i => i.val = semi ∧ i.val + 15 ≤ L.length ∧ lower (slc L (semi + 2, semi + 9)) = CHARSET ∧
      lower (slc L (semi + 10, semi + 15)) = UTF8NAME
  | .Custom i v => i.val = semi ∧ v.val ≠ []
  | .None => True

theorem eqic_lower (a b : List Nat) (h : decide (lower a = lower b) = true) : lower a = lower b := by simpa using h

theorem lower_CHARSET : lower CHARSET = CHARSET := by decide
theorem lower_UTF8NAME : lower UTF8NAME = UTF8NAME := by decide
theorem CHARSET_length : CHARSET.length = 7 := by decide
theorem UTF8NAME_length : UTF8NAME.length = 5 := by decide

theorem bv_CHARSET : bv parse.adapted.CHARSET_BYTES = CHARSET := by
  simp [bv, parse.adapted.CHARSET_BYTES, CHARSET]; decide
theorem bv_UTF8 : bv parse.adapted.UTF_8_BYTES = UTF8NAME := by
  simp [bv, parse.adapted.UTF_8_BYTES, UTF8NAME]; decide


theorem pairs_push (v : alloc.vec.Vec (Indexed × Indexed)) (x : Indexed × Indexed) (v' : alloc.vec.Vec (Indexed × Indexed))
    (h : v'.val = v.val ++ [x]) : v'.val.map ixv = v.val.map ixv ++ [ixv x] := by simp [h]

theorem map_slice_eq (l : List U8) (a b : Nat) :
    (l.slice a b).map (·.val) = slc (l.map (·.val)) (a, b) := by
  simp only [List.slice, slc, List.map_take, List.map_drop, List.drop_take]

theorem eqic_len (a b : List Nat) (h : lower a = lower b) : a.length = b.length := by
  have := congrArg List.length h; simpa [lower] using this

theorem push_param_spec (s : Slice U8) (semicolon : Usize) (ps : PS) (nst ne v0 v1 : Usize) (q : Bool)
    (hsemi : semicolon.val < nst.val) (hn : nst.val < ne.val) (hv : ne.val < v0.val) (hvv : v0.val ≤ v1.val)
    (hvl : v1.val ≤ s.length) (hq : q = false → v0.val = ne.val + 1)
    (hshape : PsShape (bv s) semicolon.val ps) (hcount : (pairsOf ps).length ≤ nst.val) :
    parse.adapted.push_param s semicolon ps (nst, ne) (v0, v1) q ⦃ ps' =>
      pairsOf ps' = pairsOf ps ++ [((nst.val, ne.val), (v0.val, v1.val))] ∧ PsShape (bv s) semicolon.val ps' ∧
      (∀ i, ps' = .Utf8 i → ps = .None ∧ q = false) ⦄ := by
  have hlen : s.length ≤ Usize.max := by scalar_tac
  have hbl : (bv s).length = s.length := bv_length s
  unfold parse.adapted.push_param
  cases ps with
  | Utf8 i =>
    obtain ⟨hi, hi15, hch, hutf⟩ := hshape
    simp only
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨w, hw⟩
    step as ⟨w1, hw1⟩
    refine ⟨?_, by simp [PsShape, hw1], by intro i h; cases h⟩
    simp only [pairsOf]
    rw [pairs_push _ _ _ hw1, hw]
    simp [ixv]; omega
  | Custom i vec =>
    simp only
    have : vec.val.length < Usize.max := by simp [pairsOf] at hcount; omega
    step as ⟨w1, hw1⟩
    refine ⟨?_, ⟨hshape.1, by simp [hw1]⟩, by intro i h; cases h⟩
    simp only [pairsOf]
    rw [pairs_push _ _ _ hw1]; simp [ixv]
  | None =>
    simp only
    step as ⟨i, hi⟩
    split
    · rename_i hi1
      have hnst : nst.val = semicolon.val + 2 := by rw [← hi]; simp [hi1]
      step as ⟨s1, hs1, hs1l⟩
      step as ⟨b, hb⟩
      split
      · rename_i hbt
        have hch : lower CHARSET = lower (slc (bv s) (nst.val, ne.val)) := by
          have h2 := hb.symm.trans hbt; rw [bv_CHARSET] at h2
          have : bv s1 = slc (bv s) (nst.val, ne.val) := by simp only [bv, hs1, map_slice_eq]
          rw [← this]; simpa [lower] using h2
        have hne : ne.val = semicolon.val + 9 := by
          have := eqic_len _ _ hch; rw [CHARSET_length] at this
          have hle : ne.val ≤ (bv s).length := by rw [hbl]; omega
          simp only [slc, List.length_drop, List.length_take] at this; omega
        split
        · step as ⟨w, hw⟩
          refine ⟨?_, ⟨rfl, by simp [hw]⟩, by intro i h; cases h⟩
          simp [pairsOf, hw, alloc.vec.Vec.new, ixv]
        · rename_i hqf
          have hqf' : q = false := by simpa using hqf
          have hv0 : v0.val = semicolon.val + 10 := by rw [hq hqf']; omega
          step as ⟨s2, hs2, hs2l⟩
          step as ⟨b1, hb1⟩
          split
          · rename_i hb1t
            have hu : lower UTF8NAME = lower (slc (bv s) (v0.val, v1.val)) := by
              have h2 := hb1.symm.trans hb1t; rw [bv_UTF8] at h2
              have : bv s2 = slc (bv s) (v0.val, v1.val) := by simp only [bv, hs2, map_slice_eq]
              rw [← this]; simpa [lower] using h2
            have hv1 : v1.val = semicolon.val + 15 := by
              have := eqic_len _ _ hu; rw [UTF8NAME_length] at this
              have hle : v1.val ≤ (bv s).length := by rw [hbl]; omega
              simp only [slc, List.length_drop, List.length_take] at this; omega
            apply (WP.spec_ok _).mpr
            refine ⟨?_, ?_, fun _ _ => by simp [hqf']⟩
            · simp [pairsOf]; omega
            simp only [PsShape]
            refine ⟨by simp, by rw [hbl]; omega, ?_, ?_⟩
            · rw [show semicolon.val + 2 = nst.val by omega, show semicolon.val + 9 = ne.val by omega, ← hch, lower_CHARSET]
            · rw [show semicolon.val + 10 = v0.val by omega, show semicolon.val + 15 = v1.val by omega, ← hu, lower_UTF8NAME]
          · step as ⟨w, hw⟩
            refine ⟨?_, ⟨rfl, by simp [hw]⟩, by intro i h; cases h⟩
            simp [pairsOf, hw, alloc.vec.Vec.new, ixv]
      · step as ⟨w, hw⟩
        refine ⟨?_, ⟨rfl, by simp [hw]⟩, by intro i h; cases h⟩
        simp [pairsOf, hw, alloc.vec.Vec.new, ixv]
    · step as ⟨w, hw⟩
      refine ⟨?_, ⟨rfl, by simp [hw]⟩, by intro i h; cases h⟩
      simp [pairsOf, hw, alloc.vec.Vec.new, ixv]


/-! ## Parameter loop invariant -/

def Ordered (semi len : Nat) (ps : List ((Nat × Nat) × (Nat × Nat))) : Prop :=
  ps.Pairwise (fun p q => p.2.2 < q.1.1) ∧
    ∀ p ∈ ps, semi < p.1.1 ∧ p.1.1 < p.1.2 ∧ p.1.2 < p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ len

def FixInv (L : List Nat) (semi start : Nat) (ps : PS) : Prop :=
  (ps = .None ∨ ∃ i, ps = .Utf8 i) → ∀ k, semi ≤ k → k < start →
    inR (allRanges L semi (pairsOf ps)) k = false → lowerByte (L.getD k 0) = L.getD k 0

def PInv (L : List Nat) (sl semi : Nat) (T : Res ParseErr MimeObs) (start : Nat) (ps : PS) : Prop :=
  semi < start ∧ start ≤ L.length ∧ L[semi]? = some 59 ∧ PsShape L semi ps ∧ (pairsOf ps).length ≤ start ∧
  Ordered semi L.length (pairsOf ps) ∧ (∀ p ∈ pairsOf ps, p.2.2 < start ∨ start = L.length) ∧
  FixInv L semi start ps ∧
  R L .pname (accTop L sl semi ((pairsOf ps).map (pObs L)) (allRanges L semi (pairsOf ps)) start) start = T

theorem allRanges_append (L : List Nat) (semi : Nat) (ps : List ((Nat × Nat) × (Nat × Nat))) (p) :
    allRanges L semi (ps ++ [p]) = allRanges L semi ps ++ pRanges L p := by
  simp [allRanges, List.flatMap_append]

theorem below_allRanges (L : List Nat) (semi start : Nat) (ps : List ((Nat × Nat) × (Nat × Nat)))
    (hs : semi < start) (hsl : start ≤ L.length) (ho : Ordered semi L.length ps)
    (hend : ∀ p ∈ ps, p.2.2 < start ∨ start = L.length) : Below (allRanges L semi ps) start := by
  intro r hr
  simp only [allRanges, List.mem_cons, List.mem_flatMap] at hr
  rcases hr with rfl | ⟨p, hp, hr⟩
  · simp; omega
  · have h1 := ho.2 p hp
    have h2 := hend p hp
    simp only [pRanges, List.mem_cons] at hr
    rcases hr with rfl | hr
    · omega
    · split at hr
      · simp at hr; subst hr; omega
      · simp at hr

theorem fix_byte (b : Nat) (h : b = 32 ∨ b = 59 ∨ b = 61) : lowerByte b = b := by
  rcases h with rfl | rfl | rfl <;> decide

theorem getD_of_getElem? (L : List Nat) (k b : Nat) (h : L[k]? = some b) : L.getD k 0 = b := by
  simp [List.getD, h]


theorem inR_allRanges_mono (L : List Nat) (semi : Nat) (ps : List ((Nat × Nat) × (Nat × Nat))) (p) (k : Nat)
    (h : inR (allRanges L semi (ps ++ [p])) k = false) : inR (allRanges L semi ps) k = false := by
  rw [allRanges_append, inR_append] at h; simp at h; simpa using h.1

/-- The invariant after a parameter has been added. -/
theorem pinv_after (L : List Nat) (sl semi : Nat) (T : Res ParseErr MimeObs) (start nx : Nat) (ps ps' : PS)
    (st e v0 v1 : Nat) (q : Bool)
    (hinv : PInv L sl semi T start ps) (hlt : start < L.length)
    (hst : st = start) (hse : start < e) (hev : e < v0) (hvv : v0 ≤ v1) (hv1 : v1 ≤ L.length) (hnx : nx ≤ L.length)
    (hq : q = false → v0 = e + 1) (he61 : L[e]? = some 61)
    (hvnx : v1 < nx ∨ nx = L.length) (hv1nx : v1 ≤ nx)
    (hsemiend : q = false → v1 < nx → L[v1]? = some 59 ∧ nx = v1 + 1)
    (hpairs : pairsOf ps' = pairsOf ps ++ [((st, e), (v0, v1))]) (hshape : PsShape L semi ps')
    (hutf : ∀ i, ps' = .Utf8 i → ps = .None ∧ q = false)
    (hR : R L .pname (accTop L sl semi ((pairsOf ps).map (pObs L) ++ [pObs L ((st, e), (v0, v1))])
        (allRanges L semi (pairsOf ps) ++ pRanges L ((st, e), (v0, v1))) nx) nx = T) :
    PInv L sl semi T nx ps' ∧ start < nx := by
  obtain ⟨hs, hsl, h59, _, hcnt, ⟨hpw, hbd⟩, hend, hfix, _⟩ := hinv
  have hnxs : start < nx := by omega
  subst hst
  refine ⟨⟨by omega, hnx, h59, hshape, by rw [hpairs]; simp; omega, ⟨?_, ?_⟩, ?_, ?_, ?_⟩, hnxs⟩
  · rw [hpairs, List.pairwise_append]
    refine ⟨hpw, by simp, ?_⟩
    intro p hp r hr; simp at hr; subst hr
    rcases hend p hp with h | h <;> simp <;> omega
  · rw [hpairs]; intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hbd p hp
    · simp; omega
  · rw [hpairs]; intro p hp
    simp only [List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · rcases hend p hp with h | h
      · left; omega
      · omega
    · exact hvnx
  · intro hcase k hk1 hk2 hk3
    have hnone : ps = .None := by
      rcases hcase with h | ⟨i, h⟩
      · have := congrArg List.length hpairs; rw [h] at this; simp [pairsOf] at this
      · exact (hutf i h).1
    have hqf : q = false := by
      rcases hcase with h | ⟨i, h⟩
      · have := congrArg List.length hpairs; rw [h] at this; simp [pairsOf] at this
      · exact (hutf i h).2
    rw [hpairs] at hk3
    by_cases hks : k < st
    · exact hfix (Or.inl hnone) k hk1 hks (inR_allRanges_mono L semi _ _ k hk3)
    · rw [allRanges_append, inR_append] at hk3
      simp only [Bool.or_eq_false_iff] at hk3
      have hk4 := hk3.2
      rcases ps' with i | _ | _
      · obtain ⟨hi, _, hch, _⟩ := hshape
        have hpp := hpairs; rw [hnone] at hpp; simp [pairsOf] at hpp
        have hch' : isCharset (lower (slc L (st, e))) = true := by
          rw [show st = semi + 2 by omega, show e = semi + 9 by omega, hch]; decide
        simp only [pRanges, hch', if_true, inR, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_false_iff, decide_eq_false_iff_not] at hk4
        have hv0 := hq hqf
        by_cases hke : k = e
        · subst hke; rw [getD_of_getElem? L k 61 he61]; decide
        · have : v1 ≤ k := by omega
          have hk1' : k = v1 := by
            by_cases hlt' : v1 < nx
            · have := (hsemiend hqf hlt').2; omega
            · omega
          subst hk1'
          obtain ⟨h59', _⟩ := hsemiend hqf (by omega)
          rw [getD_of_getElem? L k 59 h59']; decide
      · rcases hcase with h | ⟨i, h⟩ <;> cases h
      · simp [pairsOf] at hpairs
  · rw [hpairs, List.map_append, allRanges_append]; exact hR


theorem pinv_skip (L : List Nat) (sl semi : Nat) (T : Res ParseErr MimeObs) (start : Nat) (ps : PS)
    (hinv : PInv L sl semi T start ps) (hlt : start < L.length) (h32 : L[start]? = some 32)
    (hR : R L .pname (mkAcc L sl semi ((pairsOf ps).map (pObs L)) (norm L (allRanges L semi (pairsOf ps)) (start + 1)) [] [])
      (start + 1) = T) :
    PInv L sl semi T (start + 1) ps := by
  obtain ⟨hs, hsl, h59, hsh, hcnt, hord, hend, hfix, _⟩ := hinv
  refine ⟨by omega, by omega, h59, hsh, by omega, hord, ?_, ?_, hR⟩
  · intro p hp; rcases hend p hp with h | h <;> [left; omega] <;> omega
  · intro hc k hk1 hk2 hk3
    by_cases hks : k < start
    · exact hfix hc k hk1 hks hk3
    · have : k = start := by omega
      subst this; rw [getD_of_getElem? L k 32 h32]; decide

theorem accTop_name0 (L : List Nat) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat)) (start : Nat) :
    accTop L sl semi pars rs start =
      mkAcc L sl semi pars (norm L (rs ++ [(start, start)]) start) (lower (slc L (start, start))) [] := by
  simp only [accTop, slc_empty]
  congr 1
  apply norm_congr; intro k hk; rw [inR_append, inR_single]; simp

theorem accV0 (L : List Nat) (sl semi : Nat) (pars : List Param) (rs : List (Nat × Nat)) (st e : Nat) :
    accV L sl semi pars rs st e (e + 1) (e + 1) =
      mkAcc L sl semi pars (norm L (rs ++ [(st, e)]) (e + 1)) (lower (slc L (st, e))) [] := by
  simp only [accV, slc_empty]
  congr 1
  · apply norm_congr; intro k hk; rw [inR_append, inR_cvR]; simp
  · simp [valT, lower]

theorem param_step_spec (s : Slice U8) (sl : Nat) (semicolon start : Usize) (ps : PS) (T : Res ParseErr MimeObs)
    (hinv : PInv (bv s) sl semicolon.val T start.val ps) (hlt : start.val < s.length) :
    parse.adapted.param_step s semicolon start ps ⦃ r => match r with
      | .Ok (nx, ps') => PInv (bv s) sl semicolon.val T nx.val ps' ∧ start.val < nx.val
      | .Err err => T = .error (errObs err) ⦄ := by
  have hinv' := hinv
  obtain ⟨hs, hsl, h59, hshape, hcnt, hord, hend, hfix, hR⟩ := hinv'
  have hbl : (bv s).length = s.length := bv_length s
  have hb := below_allRanges (bv s) semicolon.val start.val (pairsOf ps) hs hsl hord hend
  unfold parse.adapted.param_step
  apply WP.spec_bind (scan_name_loop_spec s sl semicolon.val ((pairsOf ps).map (pObs (bv s)))
    (allRanges (bv s) semicolon.val (pairsOf ps)) start start T (le_refl _) (by omega) hb hlt
    (by rw [← accTop_name0]; exact hR))
  intro r hr
  rcases r with (ns | err)
  rotate_left
  · apply (WP.spec_ok _).mpr; exact hr
  rcases ns with nx | e
  · simp only at hr
    obtain ⟨hnx, _, h32, hR'⟩ := hr
    apply (WP.spec_ok _).mpr
    dsimp only
    rw [hnx]
    exact ⟨pinv_skip _ _ _ _ _ _ hinv (by omega) h32 hR', by omega⟩
  · simp only at hr
    obtain ⟨hse, hel, he61, hR'⟩ := hr
    simp only
    step as ⟨i, hi⟩
    unfold parse.adapted.scan_value
    apply WP.spec_bind (scan_value_loop_spec s sl semicolon.val ((pairsOf ps).map (pObs (bv s)))
      (allRanges (bv s) semicolon.val (pairsOf ps)) start.val e.val i i false T hb hse (by omega) (le_refl _)
      (by omega) (fun _ => hi) (by simp only [Bool.false_eq_true, if_false]; rw [hi, accV0]; exact hR'))
    intro rv hv
    rcases rv with (v | err)
    · obtain ⟨⟨v0, v1⟩, vst, vq, vpos⟩ := v
      simp only at hv
      obtain ⟨⟨hv01, hev0, hv1l⟩, hunq, hquo⟩ := hv
      have hpush := fun (q : Bool) (hq : q = false → v0.val = e.val + 1) =>
        push_param_spec s semicolon ps start e v0 v1 q hs hse hev0 hv01 hv1l hq hshape hcnt
      cases vq
      · obtain ⟨hv0e, hvstl, hRv, hdisj⟩ := hunq rfl
        simp only [Bool.false_eq_true, if_false]
        apply WP.spec_bind (hpush false (fun _ => hv0e))
        intro psa ⟨hpairs, hsh', hutf⟩
        apply (WP.spec_ok _).mpr
        simp only
        apply pinv_after (bv s) sl semicolon.val T start.val vst.val ps psa start.val e.val v0.val v1.val false hinv
          (by omega) rfl hse hev0 hv01 (by omega) (by omega) (fun _ => hv0e) he61
          (by rcases hdisj with h | h <;> [right; left] <;> omega)
          (by rcases hdisj with h | h <;> omega)
          (by intro _ h; rcases hdisj with h' | h' <;> [omega; exact ⟨h'.2.1, h'.2.2⟩])
          hpairs hsh' hutf hRv
      · obtain ⟨hpos, hv1lt, hRw⟩ := hquo rfl
        simp only [if_true]
        unfold parse.adapted.scan_ws
        have hb' : Below (allRanges (bv s) semicolon.val (pairsOf ps) ++ pRanges (bv s) ((start.val, e.val), (v0.val, v1.val))) vpos.val := by
          intro r hr
          simp only [List.mem_append] at hr
          rcases hr with hr | hr
          · have := hb r hr; omega
          · simp only [pRanges, List.mem_cons] at hr
            rcases hr with rfl | hr
            · simp; omega
            · split at hr <;> simp at hr; subst hr; simp; omega
        apply WP.spec_bind (scan_ws_loop_spec s sl semicolon.val _ _ vpos T hb' (by omega) hRw)
        intro rw hw
        rcases rw with (n | err)
        · obtain ⟨hpn, hnl, hRn⟩ := hw
          apply WP.spec_bind (hpush true (fun h => by cases h))
          intro psa ⟨hpairs, hsh', hutf⟩
          apply (WP.spec_ok _).mpr
          simp only
          apply pinv_after (bv s) sl semicolon.val T start.val n.val ps psa start.val e.val v0.val v1.val true hinv
            (by omega) rfl hse hev0 hv01 (by omega) (by omega) (fun h => by cases h) he61
            (Or.inl (by omega)) (by omega) (fun h => by cases h) hpairs hsh' hutf hRn
        · apply (WP.spec_ok _).mpr; exact hw
    · apply (WP.spec_ok _).mpr; exact hv


theorem params_from_str_loop_spec (s : Slice U8) (sl : Nat) (semicolon start : Usize) (ps : PS) (T : Res ParseErr MimeObs)
    (hinv : PInv (bv s) sl semicolon.val T start.val ps) :
    parse.adapted.params_from_str_loop s semicolon start ps ⦃ r => match r with
      | .Ok ps' => PInv (bv s) sl semicolon.val T s.length ps'
      | .Err err => T = .error (errObs err) ⦄ := by
  unfold parse.adapted.params_from_str_loop
  apply loop.spec_decr_nat (fun x : Usize × PS => s.length - x.1.val)
    (fun x : Usize × PS => PInv (bv s) sl semicolon.val T x.1.val x.2)
  · rintro ⟨st, p⟩ hp
    dsimp only at hp
    unfold parse.adapted.params_from_str_loop.body
    dsimp only
    split
    · apply WP.spec_bind (param_step_spec s sl semicolon st p T hp (by scalar_tac))
      intro r hr
      rcases r with (⟨nx, p'⟩ | err)
      · apply (WP.spec_ok _).mpr
        obtain ⟨h1, h2⟩ := hr
        refine ⟨h1, ?_⟩
        have := h1.2.1; simp only [bv_length] at this
        show s.length - nx.val < s.length - st.val
        omega
      · apply (WP.spec_ok _).mpr; exact hr
    · apply (WP.spec_ok _).mpr
      have hle := hp.2.1; simp only [bv_length] at hle
      have : st.val = s.length := by scalar_tac
      rw [← this]; exact hp
  · exact hinv


/-! ## `lower_ascii_with_params` -/

@[step]
theorem make_ascii_lowercase_spec (x : Slice U8) :
    parse.adapted.make_ascii_lowercase x ⦃ r => bv r = lower (bv x) ∧ r.length = x.length ⦄ := by
  unfold parse.adapted.make_ascii_lowercase
  apply WP.spec_mono (make_ascii_lowercase_loop_spec x x 0#usize rfl (by simp) (by simp))
  intro r hr
  refine ⟨hr, ?_⟩
  have := congrArg List.length hr; simp [lower] at this; simpa using this

theorem lowerByte_idem (b : Nat) : lowerByte (lowerByte b) = lowerByte b := by
  unfold lowerByte; by_cases h : 65 ≤ b ∧ b ≤ 90 <;> simp [h] <;> omega

theorem normAt_append_out (L : List Nat) (rs : List (Nat × Nat)) (a b k : Nat) (h : ¬ (a ≤ k ∧ k < b)) :
    normAt L (rs ++ [(a, b)]) k = normAt L rs k := by
  simp only [normAt, inR_append, inR_single, decide_eq_false h, Bool.or_false]

theorem norm_length (L : List Nat) (rs : List (Nat × Nat)) (n : Nat) : (norm L rs n).length = n := by simp [norm]

theorem norm_getElem? (L : List Nat) (rs : List (Nat × Nat)) (n k : Nat) :
    (norm L rs n)[k]? = if k < n then some (normAt L rs k) else none := by
  unfold norm; rw [List.getElem?_map]
  by_cases h : k < n
  · rw [List.getElem?_range h, if_pos h]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), if_neg h]; rfl

/-- Lowercasing the range `[a, b)` of a normalised list adds that range. -/
theorem lower_range_norm (L : List Nat) (rs : List (Nat × Nat)) (a b : Nat) (hab : a ≤ b) (hb : b ≤ L.length) :
    (norm L rs L.length).setSlice! a (lower ((norm L rs L.length).slice a b)) = norm L (rs ++ [(a, b)]) L.length := by
  apply List.ext_getElem?
  intro k
  rw [norm_getElem? _ _ _ k]
  by_cases hka : k < a
  · rw [List.setSlice!_getElem?_prefix _ _ _ _ hka, norm_getElem?]
    split
    · rw [normAt_append_out _ _ _ _ _ (by omega)]
    · rfl
  · by_cases hkb : k < b
    · have hlen : (lower ((norm L rs L.length).slice a b)).length = b - a := by
        simp [lower, List.slice, norm_length]; omega
      rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by omega, by rw [norm_length]; omega⟩]
      simp only [lower, List.getElem?_map, List.slice, List.getElem?_take, List.getElem?_drop]
      rw [if_pos (by omega), norm_getElem?, if_pos (by omega), if_pos (by omega)]
      simp only [Option.map_some, Option.some.injEq, show a + (k - a) = k by omega]
      simp only [normAt, inR_append, inR_single]
      have : decide (a ≤ k ∧ k < b) = true := by simp; omega
      rw [this, Bool.or_true]
      by_cases hr : inR rs k = true <;> simp [hr, lowerByte_idem]
    · have hlen : (lower ((norm L rs L.length).slice a b)).length = b - a := by
        simp [lower, List.slice, norm_length]; omega
      rw [List.setSlice!_getElem?_suffix _ _ _ _ (by rw [hlen]; omega), norm_getElem?]
      split
      · rw [normAt_append_out _ _ _ _ _ (by omega)]
      · rfl

theorem norm_nil (L : List Nat) : norm L [] L.length = L := by
  apply List.ext_getElem?; intro k
  rw [norm_getElem?]; split
  · simp [normAt, inR, List.getElem?_eq_getElem (by omega : k < L.length)]
  · rename_i h; simp [List.getElem?_eq_none (by omega : L.length ≤ k)]

theorem norm_slice_in (L : List Nat) (rs : List (Nat × Nat)) (a b : Nat) (hb : b ≤ L.length)
    (hin : ∀ k, a ≤ k → k < b → inR rs k = true) :
    (norm L rs L.length).slice a b = lower (slc L (a, b)) := by
  apply List.ext_getElem?; intro k
  simp only [List.slice, List.getElem?_take, List.getElem?_drop, lower, slc, List.getElem?_map]
  by_cases hk : k < b - a
  · rw [if_pos hk, norm_getElem?, if_pos (by omega), if_pos (by omega)]
    simp [normAt, hin (a + k) (by omega) (by omega), List.getElem?_eq_getElem (show a + k < L.length by omega)]
  · rw [if_neg hk, if_neg (by omega)]; simp


def vv (v : alloc.vec.Vec U8) : List Nat := v.val.map (·.val)

theorem vv_length (v : alloc.vec.Vec U8) : (vv v).length = v.length := by simp [vv, alloc.vec.Vec.length]

theorem map_val_inj (a b : List U8) : a.map (·.val) = b.map (·.val) ↔ a = b := by
  constructor
  · intro h
    apply List.map_injective_iff.mpr _ h
    intro x y hxy; exact UScalar.eq_of_val_eq hxy
  · intro h; rw [h]

theorem bv_eq_iff (a b : Slice U8) : bv a = bv b ↔ a.val = b.val := map_val_inj _ _

theorem vec_setSlice_val (v : alloc.vec.Vec U8) (a : Nat) (l : List U8) :
    (alloc.vec.Vec.setSlice! v a l).val = v.val.setSlice! a l := by
  simp only [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val, Slice.from_val]

theorem vv_setSlice (v : alloc.vec.Vec U8) (a : Nat) (x : Slice U8) :
    vv (alloc.vec.Vec.setSlice! v a x.val) = (vv v).setSlice! a (bv x) := by
  simp only [vv, bv, vec_setSlice_val, List.map_setSlice!]

theorem map_slice' (l : List U8) (a b : Nat) : (l.slice a b).map (·.val) = (l.map (·.val)).slice a b := by
  simp only [List.slice, List.map_take, List.map_drop]

theorem lower_param_spec (L : List Nat) (rs : List (Nat × Nat)) (owned : alloc.vec.Vec U8) (n0 n1 v0 v1 : Usize)
    (hown : vv owned = norm L rs L.length) (hn : n0.val ≤ n1.val) (hn1 : n1.val ≤ L.length)
    (hv : v0.val ≤ v1.val) (hv1 : v1.val ≤ L.length) :
    parse.adapted.lower_param owned (n0, n1) (v0, v1) ⦃ r =>
      vv r = norm L (rs ++ pRanges L ((n0.val, n1.val), (v0.val, v1.val))) L.length ⦄ := by
  have hol : owned.length = L.length := by rw [← vv_length, hown, norm_length]
  unfold parse.adapted.lower_param
  simp only
  step as ⟨x1, back, hx1, hx1l, hback⟩
  step as ⟨y1, hy1, hy1l⟩
  have hvv1 : vv (back y1) = norm L (rs ++ [(n0.val, n1.val)]) L.length := by
    rw [hback, vv_setSlice, hy1, hown]
    have : bv x1 = (norm L rs L.length).slice n0.val n1.val := by
      rw [← hown]; simp [bv, vv, hx1, map_slice']
    rw [this, lower_range_norm L rs n0.val n1.val hn hn1]
  have hbl : (back y1).length = L.length := by rw [← vv_length, hvv1, norm_length]
  step as ⟨x2, hx2, hx2l⟩
  have hbx2 : bv x2 = lower (slc L (n0.val, n1.val)) := by
    have : bv x2 = (vv (back y1)).slice n0.val n1.val := by simp [bv, vv, hx2, map_slice']
    rw [this, hvv1]
    apply norm_slice_in L _ _ _ hn1
    intro k h1 h2; rw [inR_append, inR_single]; simp; omega
  step as ⟨b, hb⟩
  have hbc : b = isCharset (lower (slc L (n0.val, n1.val))) := by
    rw [hb, isCharset, ← hbx2, ← bv_CHARSET]
    simp only [decide_eq_decide]; rw [bv_eq_iff]
  split
  · rename_i hbt
    step as ⟨x3, back3, hx3, hx3l, hback3⟩
    step as ⟨y3, hy3, hy3l⟩
    rw [hback3, vv_setSlice, hy3]
    have : bv x3 = (vv (back y1)).slice v0.val v1.val := by simp [bv, vv, hx3, map_slice']
    rw [this, hvv1, lower_range_norm L _ v0.val v1.val hv hv1]
    have hch : isCharset (lower (slc L (n0.val, n1.val))) = true := by rw [← hbc]; exact hbt
    simp [pRanges, hch]
  · rename_i hbf
    have hch : isCharset (lower (slc L (n0.val, n1.val))) = false := by rw [← hbc]; simpa using hbf
    apply (WP.spec_ok _).mpr
    rw [hvv1]; simp [pRanges, hch]


theorem lower_ascii_with_params_loop_spec (L : List Nat) (semi : Nat) (params : Slice (Indexed × Indexed))
    (owned : alloc.vec.Vec U8) (k : Usize)
    (hvalid : ∀ p ∈ params.val.map ixv, p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ L.length ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ L.length)
    (hk : k.val ≤ params.length)
    (hown : vv owned = norm L ((0, semi) :: ((params.val.take k.val).map ixv).flatMap (pRanges L)) L.length) :
    parse.adapted.lower_ascii_with_params_loop params owned k ⦃ r =>
      vv r = norm L (allRanges L semi (params.val.map ixv)) L.length ⦄ := by
  unfold parse.adapted.lower_ascii_with_params_loop
  apply loop.spec_decr_nat (fun x : alloc.vec.Vec U8 × Usize => params.length - x.2.val)
    (fun x : alloc.vec.Vec U8 × Usize => x.2.val ≤ params.length ∧
      vv x.1 = norm L ((0, semi) :: ((params.val.take x.2.val).map ixv).flatMap (pRanges L)) L.length)
  · rintro ⟨o, j⟩ ⟨hj, ho⟩
    dsimp only at hj ho
    unfold parse.adapted.lower_ascii_with_params_loop.body
    dsimp only
    split
    · have hj1 : j.val < params.val.length := by simp [Slice.length] at *; scalar_tac
      step as ⟨p, hp⟩
      obtain ⟨⟨n0, n1⟩, ⟨v0, v1⟩⟩ := p
      have hpm : ixv ((n0, n1), (v0, v1)) ∈ params.val.map ixv := by
        rw [List.mem_map]; exact ⟨_, by rw [hp]; exact List.getElem_mem hj1, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hvalid _ hpm
      simp only [ixv] at h1 h2 h3 h4
      apply WP.spec_bind (lower_param_spec L _ o n0 n1 v0 v1 ho h1 h2 h3 h4)
      intro o' ho'
      step as ⟨j', hj'⟩
      have hgoal : vv o' = norm L ((0, semi) :: ((params.val.take j'.val).map ixv).flatMap (pRanges L)) L.length := by
        rw [ho', show j'.val = j.val + 1 by scalar_tac, List.take_add_one, List.getElem?_eq_getElem hj1, ← hp]
        simp [List.flatMap_append, ixv]
      and_intros <;> first | exact hgoal | scalar_tac
    · apply (WP.spec_ok _).mpr
      have : j.val = params.val.length := by simp [Slice.length] at *; scalar_tac
      dsimp only
      rw [ho, this, List.take_length]; rfl
  · exact ⟨hk, hown⟩

theorem lower_ascii_with_params_spec (s : Slice U8) (semi : Usize) (params : Slice (Indexed × Indexed))
    (hsemi : semi.val ≤ s.length)
    (hvalid : ∀ p ∈ params.val.map ixv, p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ s.length ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ s.length) :
    parse.adapted.lower_ascii_with_params s semi params ⦃ r =>
      vv r = norm (bv s) (allRanges (bv s) semi.val (params.val.map ixv)) (bv s).length ⦄ := by
  unfold parse.adapted.lower_ascii_with_params
  have hbl := bv_length s
  step as ⟨o, ho⟩
  have hvo : vv o = norm (bv s) [] (bv s).length := by rw [norm_nil, ho]; rfl
  have hol : o.length = s.length := by rw [← vv_length, hvo, norm_length, hbl]
  step as ⟨x1, back, hx1, hx1l, hback⟩
  step as ⟨y1, hy1, hy1l⟩
  apply lower_ascii_with_params_loop_spec (bv s) semi.val params (back y1) 0#usize
    (by simpa [hbl] using hvalid) (by simp)
  have : bv x1 = (norm (bv s) [] (bv s).length).slice 0 semi.val := by
    rw [← hvo]; simp [bv, vv, hx1, map_slice']
  rw [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.map_nil, List.flatMap_nil]
  have hb := hback y1
  have : vv (back y1) = (vv o).setSlice! 0 (bv y1) := by simp only [vv, bv, hb, List.map_setSlice!]
  rw [this, hy1, hvo, ‹bv x1 = _›, lower_range_norm (bv s) [] 0 semi.val (by omega) (by omega)]
  rfl


/-! ## Abstraction function: observables of an adapted `Mime` -/

def srcOf (m : parse.adapted.MimeA) : List Nat :=
  match m.source with
  | .Atom _ v => vv v
  | .Dynamic v => vv v

def semiOf (m : parse.adapted.MimeA) : Option Nat :=
  match m.params with
  | .Utf8 i => some i.val
  | .Custom i _ => some i.val
  | .None => none

def paramsOf (m : parse.adapted.MimeA) : List Param :=
  match m.params with
  | .Utf8 _ => [⟨CHARSET, UTF8NAME, true⟩]
  | .Custom _ v => v.val.map (fun p => let q := ixv p; let nm := slc (srcOf m) q.1; ⟨nm, slc (srcOf m) q.2, isCharset nm⟩)
  | .None => []

/-- The observables the public accessors return for an adapted value
(`type_`, `subtype`, `suffix`, `essence_str`, `as_ref`, `params`). -/
def obsOf (m : parse.adapted.MimeA) : MimeObs :=
  let src := srcOf m
  let e := (semiOf m).getD src.length
  { type_ := src.take m.slash.val
    subtype := slc src (m.slash.val + 1, (m.plus.map (·.val)).getD e)
    suffix := (m.plus.map (·.val)).map (fun p => slc src (p + 1, e))
    essence := src.take e
    source := src
    params := paramsOf m }

def resObs : core.result.Result parse.adapted.MimeA parse.ParseError → Res ParseErr MimeObs
  | .Ok m => .ok (obsOf m)
  | .Err e => .error (errObs e)

theorem lastPlus_bound (xs : List Nat) : ∀ (i : Nat) (acc : Option Nat) (k : Nat),
    lastPlus i acc xs = some k → k < i + xs.length ∨ acc = some k := by
  induction xs with
  | nil => intro i acc k h; simp [lastPlus] at h; right; exact h
  | cons x xs ih =>
    intro i acc k h
    simp only [lastPlus] at h
    rcases ih _ _ _ h with h1 | h1
    · left; simp; omega
    · split at h1
      · left; simp at h1; simp; omega
      · right; exact h1

theorem lower_take (l : List Nat) (n : Nat) : lower (l.take n) = (lower l).take n := by simp [lower]
theorem lower_drop (l : List Nat) (n : Nat) : lower (l.drop n) = (lower l).drop n := by simp [lower]

/-- Type, subtype, suffix and essence of a value whose source agrees with the
lowercased input up to the end of the essence. -/
theorem head_obs (L src : List Nat) (sl e : Nat) (plus : Option Usize)
    (hsl : sl < e) (he : e ≤ L.length) (h47 : L[sl]? = some 47) (hse : e ≤ src.length)
    (hsrc : src.take e = lower (L.take e)) (hplus : PlusInv L (sl + 1) e plus) :
    let typ := lower (L.take sl)
    let sub := lower (slc L (sl + 1, e))
    src.take sl = typ ∧
    slc src (sl + 1, (plus.map (·.val)).getD e) = (splitSuffix sub).1 ∧
    (plus.map (·.val)).map (fun p => slc src (p + 1, e)) = (splitSuffix sub).2 ∧
    src.take e = typ ++ [47] ++ sub := by
  intro typ sub
  have htk : ∀ n, n ≤ e → src.take n = lower (L.take n) := by
    intro n hn
    have : src.take n = (src.take e).take n := by rw [List.take_take]; congr 1; omega
    rw [this, hsrc, lower_take, List.take_take, lower_take]; congr 1; omega
  have hsub : sub = (lower (L.take e)).drop (sl + 1) := by simp [sub, slc, lower_drop]
  have hslc : ∀ a b, b ≤ e → slc src (a, b) = List.drop a ((lower (L.take e)).take b) := by
    intro a b hb; simp only [slc]; rw [htk b hb, lower_take, lower_take, List.take_take, Nat.min_eq_left hb]
  refine ⟨htk sl (by omega), ?_, ?_, ?_⟩
  · unfold PlusInv at hplus
    simp only [splitSuffix]
    rw [show (L.take e).drop (sl + 1) = slc L (sl + 1, e) from rfl, ← lastPlus_lower] at hplus
    rcases hlp : lastPlus 0 none sub with _ | k
    · rw [hlp] at hplus
      have : plus = none := by cases plus <;> simp_all
      subst this
      simp only [Option.map_none, Option.getD_none]
      rw [hslc _ _ le_rfl, hsub, List.take_of_length_le (l := lower (L.take e)) (by simp [lower])]
    · rw [hlp] at hplus
      obtain ⟨p, rfl⟩ : ∃ p, plus = some p := by cases plus <;> simp_all
      simp at hplus
      have hk := lastPlus_bound sub 0 none k hlp
      simp at hk
      have hsl' : sub.length = e - (sl + 1) := by simp [sub, slc, lower]; omega
      simp only [Option.map_some, Option.getD_some]
      rw [hslc _ _ (by omega), hsub, hplus]
      rw [List.drop_take]; congr 1; omega
  · unfold PlusInv at hplus
    simp only [splitSuffix]
    rw [show (L.take e).drop (sl + 1) = slc L (sl + 1, e) from rfl, ← lastPlus_lower] at hplus
    rcases hlp : lastPlus 0 none sub with _ | k
    · rw [hlp] at hplus
      have : plus = none := by cases plus <;> simp_all
      subst this; rfl
    · rw [hlp] at hplus
      obtain ⟨p, rfl⟩ : ∃ p, plus = some p := by cases plus <;> simp_all
      simp at hplus
      simp only [Option.map_some]
      rw [hslc _ _ le_rfl, hsub, hplus, List.take_of_length_le (l := lower (L.take e)) (by simp [lower]), List.drop_drop]
      congr 2; omega
  · rw [hsrc]
    have hl : sl < L.length := by omega
    have hL : L.take e = L.take sl ++ [47] ++ (L.take e).drop (sl + 1) := by
      rw [List.getElem?_eq_getElem hl] at h47
      have := List.take_append_drop (sl + 1) (L.take e)
      rw [List.take_take, show min (sl + 1) e = sl + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem hl, h47] at this
      simp only [Option.toList_some] at this
      exact this.symm
    rw [hL]; simp [lower, sub, typ, slc]


theorem pw_tri {α : Type} {Rel : α → α → Prop} (l : List α) (h : l.Pairwise Rel) (a b : α) (ha : a ∈ l) (hb : b ∈ l) :
    a = b ∨ Rel a b ∨ Rel b a := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.pairwise_cons] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · left; rfl
    · right; left; exact h.1 _ hb
    · right; right; exact h.1 _ ha
    · exact ih h.2 ha hb

theorem value_out (L : List Nat) (semi len : Nat) (ps : List ((Nat × Nat) × (Nat × Nat)))
    (hord : Ordered semi len ps) (p : (Nat × Nat) × (Nat × Nat)) (hp : p ∈ ps)
    (hch : isCharset (lower (slc L p.1)) = false) (k : Nat) (hk1 : p.2.1 ≤ k) (hk2 : k < p.2.2) :
    inR (allRanges L semi ps) k = false := by
  obtain ⟨hpw, hbd⟩ := hord
  have hpb := hbd p hp
  simp only [allRanges, inR, List.any_cons, List.any_flatMap, Bool.or_eq_false_iff, List.any_eq_false,
    decide_eq_false_iff_not]
  refine ⟨by omega, ?_⟩
  intro q hq hcontra
  have hqb := hbd q hq
  simp only [pRanges, List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at hcontra
  rcases pw_tri ps hpw p q hp hq with rfl | h | h
  · rcases hcontra with h1 | h1
    · omega
    · simp [hch] at h1
  · rcases hcontra with h1 | h1
    · omega
    · split at h1 <;> simp at h1; omega
  · rcases hcontra with h1 | h1
    · omega
    · split at h1 <;> simp at h1; omega

theorem slc_eq_slice (l : List Nat) (a b : Nat) : slc l (a, b) = l.slice a b := by
  simp only [slc, List.slice, List.drop_take]

theorem norm_slc_in (L : List Nat) (rs : List (Nat × Nat)) (a b : Nat) (hb : b ≤ L.length)
    (hin : ∀ k, a ≤ k → k < b → inR rs k = true) :
    slc (norm L rs L.length) (a, b) = lower (slc L (a, b)) := by
  rw [slc_eq_slice]; exact norm_slice_in L rs a b hb hin

theorem norm_slc_out (L : List Nat) (rs : List (Nat × Nat)) (a b : Nat) (hb : b ≤ L.length)
    (hout : ∀ k, a ≤ k → k < b → inR rs k = false) :
    slc (norm L rs L.length) (a, b) = slc L (a, b) := by
  apply List.ext_getElem?; intro k
  simp only [slc, List.getElem?_drop, List.getElem?_take]
  by_cases h : a + k < b
  · rw [if_pos h, if_pos h, norm_getElem?, if_pos (by omega)]
    simp [normAt, hout (a + k) (by omega) h, List.getElem?_eq_getElem (show a + k < L.length by omega)]
  · rw [if_neg h, if_neg h]

/-- Parameters observed through a normalised source equal the model parameters. -/
theorem params_obs (L : List Nat) (semi : Nat) (ps : List ((Nat × Nat) × (Nat × Nat)))
    (hord : Ordered semi L.length ps) :
    ps.map (fun q => let nm := slc (norm L (allRanges L semi ps) L.length) q.1;
      (⟨nm, slc (norm L (allRanges L semi ps) L.length) q.2, isCharset nm⟩ : Param)) = ps.map (pObs L) := by
  apply List.map_congr_left
  intro p hp
  have hpb := hord.2 p hp
  have hname : slc (norm L (allRanges L semi ps) L.length) p.1 = lower (slc L p.1) := by
    obtain ⟨⟨a, b⟩, _⟩ := p
    apply norm_slc_in L _ a b (by simp at hpb; omega)
    intro k h1 h2
    simp only [allRanges, inR, List.any_cons, List.any_flatMap, Bool.or_eq_true, List.any_eq_true]
    right; exact ⟨_, hp, by simp [pRanges]; omega⟩
  simp only [pObs]
  rw [hname]
  congr 1
  by_cases hc : isCharset (lower (slc L p.1)) = true
  · rw [if_pos hc]
    obtain ⟨_, ⟨a, b⟩⟩ := p
    apply norm_slc_in L _ a b (by simp at hpb; omega)
    intro k h1 h2
    simp only [allRanges, inR, List.any_cons, List.any_flatMap, Bool.or_eq_true, List.any_eq_true]
    right; exact ⟨_, hp, by simp [pRanges, hc]; omega⟩
  · rw [if_neg hc]
    have hc' : isCharset (lower (slc L p.1)) = false := by simpa using hc
    obtain ⟨n, ⟨a, b⟩⟩ := p
    apply norm_slc_out L _ a b (by simp at hpb; omega)
    intro k h1 h2
    exact value_out L semi L.length ps hord _ hp hc' k h1 h2


theorem obs_mk (L : List Nat) (m : parse.adapted.MimeA) (sl e : Nat) (out : List Nat) (ps : List Param)
    (hslash : m.slash.val = sl) (he : (semiOf m).getD (srcOf m).length = e) (hsl : sl < e) (heL : e ≤ L.length)
    (h47 : L[sl]? = some 47) (hse : e ≤ (srcOf m).length) (hsrc : (srcOf m).take e = lower (L.take e))
    (hplus : PlusInv L (sl + 1) e m.plus) (hps : paramsOf m = ps)
    (hsrc' : ps = [] → (srcOf m).length = e) (hout : ps ≠ [] → srcOf m = out) :
    obsOf m = mkObs (lower (L.take sl)) (lower (slc L (sl + 1, e))) out ps := by
  obtain ⟨h1, h2, h3, h4⟩ := head_obs L (srcOf m) sl e m.plus hsl heL h47 hse hsrc hplus
  simp only [obsOf, mkObs, he, hslash, hps]
  rw [h1, h2, h3, h4]
  congr 1
  cases ps with
  | nil => simp only; rw [← h4, List.take_of_length_le (by rw [hsrc' rfl])]
  | cons x xs => simp only; exact hout (by simp)


theorem bv_STAR : bv parse.adapted.STAR_STAR_BYTES = [42, 47, 42] := by
  simp [bv, parse.adapted.STAR_STAR_BYTES]

theorem star_star_spec : parse.adapted.star_star ⦃ m => obsOf m = mkObs [42] [42] [42, 47, 42] [] ⦄ := by
  unfold parse.adapted.star_star parse.adapted.atom
  step as ⟨v, hv⟩
  have hsrc : vv v = [42, 47, 42] := by rw [← bv_STAR, hv]; rfl
  have := obs_mk [42, 47, 42] { source := .Atom 1#u8 v, slash := 1#usize, plus := none, params := .None }
    1 3 [42, 47, 42] [] rfl (by simp [semiOf, srcOf, hsrc]) (by omega) (by simp) (by simp)
    (by simp [srcOf, hsrc]) (by simp [srcOf, hsrc]; decide) (by simp [PlusInv]; decide) rfl
    (fun _ => by simp [srcOf, hsrc]) (fun h => absurd rfl h)
  rw [this]; decide

theorem relParse_star : relParse [42, 47, 42] = .ok (mkObs [42] [42] [42, 47, 42] []) := by decide


theorem pinv_init (L : List Nat) (sl semi : Nat) (T : Res ParseErr MimeObs) (hsl : sl < semi) (hs : semi < L.length)
    (h59 : L[semi]? = some 59) (hR : R L .pname (accP0 L sl semi) (semi + 1) = T) :
    PInv L sl semi T (semi + 1) .None := by
  have hfix59 : lowerByte (L.getD semi 0) = L.getD semi 0 := by rw [getD_of_getElem? L semi 59 h59]; decide
  refine ⟨by omega, by omega, h59, trivial, by simp [pairsOf], ⟨by simp [pairsOf], by simp [pairsOf]⟩,
    by simp [pairsOf], ?_, ?_⟩
  · intro _ k hk1 hk2 _
    have : k = semi := by omega
    subst this; exact hfix59
  · rw [← hR]; congr 1
    simp only [accTop, mkAcc, accP0, pairsOf, List.map_nil, allRanges, List.flatMap_nil]
    congr 1
    apply norm_lower_take L semi (semi + 1) (by omega)
    intro j h1 h2; have : j = semi := by omega
    subst this; exact hfix59

theorem src_utf8 (L : List Nat) (semi : Nat) (ps : List ((Nat × Nat) × (Nat × Nat))) (hsemi : semi ≤ L.length)
    (hfix : ∀ k, semi ≤ k → k < L.length → inR (allRanges L semi ps) k = false → lowerByte (L.getD k 0) = L.getD k 0) :
    lower L = norm L (allRanges L semi ps) L.length := by
  apply List.ext_getElem?; intro k
  rw [norm_getElem?]
  simp only [lower, List.getElem?_map]
  by_cases hk : k < L.length
  · rw [if_pos hk, List.getElem?_eq_getElem hk]
    simp only [Option.map_some, Option.some.injEq, normAt]
    have hg : L.getD k 0 = L[k] := by simp [List.getD, List.getElem?_eq_getElem hk]
    by_cases hr : inR (allRanges L semi ps) k = true
    · rw [if_pos hr, hg]
    · have hr' : inR (allRanges L semi ps) k = false := by simpa using hr
      rw [if_neg hr]
      have hks : semi ≤ k := by
        by_contra h
        apply hr; simp [allRanges, inR]; left; omega
      have := hfix k hks hk hr'
      rw [hg] at this ⊢; exact this
  · rw [if_neg hk, List.getElem?_eq_none (by omega)]; rfl


theorem vv_lower (v : alloc.vec.Vec U8) (x : Slice U8) (h : v.val.map (·.val) = (bv x).map lowerByte) :
    vv v = lower (bv x) := h

theorem eq_ok_of_spec' {α : Type} {m : Result α} {y : α} (h : m ⦃ r => r = y ⦄) : m = ok y := by
  cases hm : m with
  | ret out => have := (WP.spec_ok out).mp (hm ▸ h); rw [this]
  | div => exact False.elim (WP.spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((WP.spec_vis e k).mp (hm ▸ h))

/-- **A1-B (behavioural parsing contract)** for the adapted parser: on every byte
slice the parser succeeds and its observable outcome is `relParse`. -/
theorem parse_spec (s : Slice U8) : parse.adapted.parse s ⦃ r => resObs r = relParse (bv s) ⦄ := by
  have hbl := bv_length s
  unfold parse.adapted.parse
  rw [eq_ok_of_spec' (bytes_eq_spec s parse.adapted.STAR_STAR_BYTES)]
  simp only [bind_tc_ok, bind_ok]
  split
  · rename_i hbt
    have hs : bv s = [42, 47, 42] := by
      rw [← bv_STAR]; simp at hbt; simp [bv, hbt]
    apply WP.spec_bind star_star_spec
    intro m hm
    apply (WP.spec_ok _).mpr
    simp only [resObs, hm, hs, relParse_star]
  · unfold parse.adapted.parse_type
    apply WP.spec_bind (parse_type_loop_spec s 0#usize (relParse (bv s)) (by simp)
      (by simp [R, accT, lower, relParse]))
    intro r hr
    rcases r with sl | e
    · obtain ⟨hsl0, hsll, h47, hRs⟩ := hr
      step as ⟨i1, hi1⟩
      unfold parse.adapted.parse_subtype
      apply WP.spec_bind (parse_subtype_loop_spec s sl.val none i1 i1 (relParse (bv s)) hi1 le_rfl (by omega)
        (by simp [PlusInv]; rfl) (by rw [hi1]; exact hRs))
      intro r1 hr1
      rcases r1 with ⟨plus, semi⟩ | e
      · rcases semi with _ | semi
        · obtain ⟨hplus, hT⟩ := hr1
          step as ⟨v, hv⟩
          rw [hT]
          simp only [resObs, relEof, accS]
          congr 1
          apply obs_mk (bv s) _ sl.val s.length (lower (bv s)) [] rfl (by simp [semiOf, srcOf, vv, hv, bv, lower])
            (by omega) (by omega) h47 (by simp [srcOf, vv, hv, bv, lower]) ?_ (by rw [hi1] at hplus; exact hplus) rfl
            (fun _ => by simp [srcOf, vv, hv, bv, lower]) (fun h => absurd rfl h)
          simp only [srcOf]; rw [vv_lower v s hv, lower_take, ← hbl]
        · obtain ⟨hss, hsemil, h59, hplus, hRp⟩ := hr1
          unfold parse.adapted.params_from_str
          step as ⟨st0, hst0⟩
          have hslsemi : sl.val < semi.val := by omega
          apply WP.spec_bind (params_from_str_loop_spec s sl.val semi st0 .None (relParse (bv s))
            (by rw [hst0]; exact pinv_init (bv s) sl.val semi.val _ hslsemi (by rw [hbl]; exact hsemil) h59 hRp))
          intro r3 hr3
          rcases r3 with ps | e
          · obtain ⟨_, _, _, hsh, _, hord, hend, hfix, hRT⟩ := hr3
            have hT : relParse (bv s) = .ok (mkObs (lower ((bv s).take sl.val)) (lower (slc (bv s) (sl.val + 1, semi.val)))
                (norm (bv s) (allRanges (bv s) semi.val (pairsOf ps)) (bv s).length) ((pairsOf ps).map (pObs (bv s)))) := by
              rw [← hRT, R_ge _ _ _ _ (by simp [hbl])]; simp [relEof, accTop, mkAcc, slc, hbl]
            rw [hi1] at hplus
            rcases ps with i | ⟨semicolon, indices⟩ | _
            · -- compact `charset=utf-8` form: the source is the whole input lowercased
              obtain ⟨hi, hi15, hch, hutf⟩ := hsh
              step as ⟨v, hv⟩
              rw [hT]; simp only [resObs]; congr 1
              have hvv : vv v = lower (bv s) := hv
              apply obs_mk (bv s) _ sl.val semi.val _ _ rfl (by simp [semiOf, hi]) hslsemi (by rw [hbl]; omega) h47
                (by simp only [srcOf, hvv, lower, List.length_map, hbl]; omega) (by simp [srcOf, hvv, lower_take]) hplus
              · simp only [paramsOf, pairsOf, List.map_cons, List.map_nil, pObs]
                rw [hi, hch, hutf]; rfl
              · intro h; simp [pairsOf] at h
              · intro _; simp only [srcOf, hvv]
                apply src_utf8 (bv s) semi.val _ (by rw [hbl]; omega)
                intro k h1 h2 h3; exact hfix (Or.inr ⟨i, rfl⟩) k h1 (hbl ▸ h2) h3
            · -- general form
              have hsc : semicolon.val = semi.val := hsh.1
              have hvalid : ∀ p ∈ (alloc.vec.Vec.deref indices).val.map ixv,
                  p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ s.length ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ s.length := by
                intro p hp
                have := hord.2 p (by simpa [pairsOf, alloc.vec.Vec.deref] using hp)
                rw [hbl] at this; omega
              apply WP.spec_bind (lower_ascii_with_params_spec s semicolon _ (by omega) hvalid)
              intro v hv
              apply (WP.spec_ok _).mpr
              rw [hT]; simp only [resObs]; congr 1
              have hpo : (alloc.vec.Vec.deref indices).val.map ixv = pairsOf (.Custom semicolon indices) := by
                simp [pairsOf, alloc.vec.Vec.deref]
              rw [hpo, hsc] at hv
              have hne : (pairsOf (.Custom semicolon indices)) ≠ [] := by simpa [pairsOf] using hsh.2
              apply obs_mk (bv s) _ sl.val semi.val _ _ rfl (by simp [semiOf, hsc]) hslsemi (by rw [hbl]; omega) h47
                (by simp only [srcOf, hv, norm_length]; omega) ?_ hplus ?_ (fun h => by simp at h; exact absurd h hne)
                (fun _ => by simp only [srcOf, hv])
              · simp only [srcOf, hv]
                rw [← List.slice_zero_j, ← slc_eq_slice, norm_slc_in _ _ 0 semi.val (by rw [hbl]; omega)]
                · simp [slc]
                · intro k _ h2; simp [allRanges, inR, h2]
              · simp only [paramsOf, srcOf, hv]
                have h := params_obs (bv s) semi.val (pairsOf (.Custom semicolon indices)) (by simpa [hbl] using hord)
                simp only [pairsOf, List.map_map, Function.comp_def] at h ⊢
                exact h
            · -- only whitespace after `;`: the source is the essence
              step as ⟨s1, hs1, hs1l⟩
              step as ⟨v, hv⟩
              have hb1 : bv s1 = (bv s).take semi.val := by simp [bv, hs1]
              have hsL : s.val.length = s.length := by simp [Slice.length]
              have hvv : vv v = lower ((bv s).take semi.val) := by rw [← hb1]; exact hv
              rw [hT]; simp only [resObs]; congr 1
              apply obs_mk (bv s) _ sl.val semi.val _ _ rfl (by simp [semiOf, srcOf, hvv, lower]; omega) hslsemi
                (by rw [hbl]; omega) h47 (by simp [srcOf, hvv, lower]; omega) ?_ hplus (by simp [paramsOf, pairsOf])
                (fun _ => by simp [srcOf, hvv, lower]; omega) (fun h => absurd (by simp [pairsOf]) h)
              simp only [srcOf, hvv]
              rw [List.take_of_length_le (by simp [lower])]
          · simp only at hr3 ⊢; apply (WP.spec_ok _).mpr; simp only [resObs]; exact hr3.symm
      · simp only at hr1 ⊢; apply (WP.spec_ok _).mpr; simp only [resObs]; exact hr1.symm
    · simp only at hr ⊢; apply (WP.spec_ok _).mpr; simp only [resObs]; exact hr.symm


/-! ## Total success and refutations of the intended parsing contract

`parse_total` is the total-success form of A1-B. Each `refute_*` theorem runs the
adapted parser on one concrete input (any byte slice with those bytes) and shows the
release-model outcome, while the intended contract (`specParse`, A1-I) demands the
opposite kind of outcome; together they refute A1-I for the adapted body. -/

theorem ok_of_spec' {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ x, m = ok x ∧ P x := by
  cases hm : m with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp (hm ▸ h)⟩
  | div => exact False.elim (WP.spec_div.mp (hm ▸ h))
  | vis e k => exact False.elim ((WP.spec_vis e k).mp (hm ▸ h))

/-- A1-B, total-success form. -/
theorem parse_total (s : Slice U8) : ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bv s) :=
  ok_of_spec' (parse_spec s)

def fromObs : core.result.Result parse.adapted.MimeA FromStrError → Res ParseErr MimeObs
  | .Ok m => .ok (obsOf m)
  | .Err e => .error (errObs e.inner)

/-- A1-B for `Mime::from_str` (the error is wrapped in `FromStrError`). -/
theorem from_str_total (s : Slice U8) :
    ∃ r, parse.adapted.from_str s = ok r ∧ fromObs r = relParse (bv s) := by
  apply ok_of_spec'
  unfold parse.adapted.from_str
  apply WP.spec_bind (parse_spec s)
  intro r hr
  cases r with
  | Ok m => apply (WP.spec_ok _).mpr; simpa [fromObs, resObs] using hr
  | Err e => apply (WP.spec_ok _).mpr; simpa [fromObs, resObs] using hr

theorem refute_F1_empty_subtype (s : Slice U8) (h : bv s = bs "text/") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "text/") ∧
      (match relParse (bs "text/") with | .ok m => decide (m.subtype = []) | .error _ => false) = true ∧
      (match specParse (bs "text/") with | .error _ => true | .ok _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F2_empty_value_at_end (s : Slice U8) (h : bv s = bs "a/b;p=") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b;p=") ∧
      (match relParse (bs "a/b;p=") with | .ok m => decide (m.params.map (·.value) = [[]]) | .error _ => false) = true ∧
      (match specParse (bs "a/b;p=") with | .error _ => true | .ok _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F3_empty_quoted_value (s : Slice U8) (h : bv s = bs "a/b;p=\"\"") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b;p=\"\"") ∧
      (match relParse (bs "a/b;p=\"\"") with | .error e => decide (e = .missingQuote) | .ok _ => false) = true ∧
      (match specParse (bs "a/b;p=\"\"") with | .ok _ => true | .error _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F3_lone_quote_value (s : Slice U8) (h : bv s = bs "a/b;p=\"\"\"") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b;p=\"\"\"") ∧
      (match relParse (bs "a/b;p=\"\"\"") with | .ok m => decide (m.params.map (·.value) = [[34]]) | .error _ => false) = true ∧
      (match specParse (bs "a/b;p=\"\"\"") with | .error _ => true | .ok _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F4_space_before_semicolon (s : Slice U8) (h : bv s = bs "a/b ;p=x") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b ;p=x") ∧
      (match relParse (bs "a/b ;p=x") with | .error e => decide (e = .invalidToken 3 32) | .ok _ => false) = true ∧
      (match specParse (bs "a/b ;p=x") with | .ok _ => true | .error _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F4_space_after_token_value (s : Slice U8) (h : bv s = bs "a/b;p=x ;q=y") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b;p=x ;q=y") ∧
      (match relParse (bs "a/b;p=x ;q=y") with | .error e => decide (e = .invalidToken 7 32) | .ok _ => false) = true ∧
      (match specParse (bs "a/b;p=x ;q=y") with | .ok _ => true | .error _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F5_htab_ows (s : Slice U8) (h : bv s = bs "a/b;\tp=x") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b;\tp=x") ∧
      (match relParse (bs "a/b;\tp=x") with | .error e => decide (e = .invalidToken 4 9) | .ok _ => false) = true ∧
      (match specParse (bs "a/b;\tp=x") with | .ok _ => true | .error _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F6_htab_in_quoted (s : Slice U8) (h : bv s = bs "a/b;p=\"a\tb\"") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b;p=\"a\tb\"") ∧
      (match relParse (bs "a/b;p=\"a\tb\"") with | .error e => decide (e = .invalidToken 8 9) | .ok _ => false) = true ∧
      (match specParse (bs "a/b;p=\"a\tb\"") with | .ok _ => true | .error _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F7_quoted_pair (s : Slice U8) (h : bv s = bs "a/b;p=\"a\\\"b\"") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b;p=\"a\\\"b\"") ∧
      (match relParse (bs "a/b;p=\"a\\\"b\"") with | .error e => decide (e = .invalidToken 10 98) | .ok _ => false) = true ∧
      (match specParse (bs "a/b;p=\"a\\\"b\"") with | .ok _ => true | .error _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩

theorem refute_F11_trailing_space_after_quote (s : Slice U8) (h : bv s = bs "a/b;p=\"x\" ") :
    ∃ r, parse.adapted.parse s = ok r ∧ resObs r = relParse (bs "a/b;p=\"x\" ") ∧
      (match relParse (bs "a/b;p=\"x\" ") with | .ok m => decide (m.source = bs "a/b;p=\"x\" ") | .error _ => false) = true ∧
      (match specParse (bs "a/b;p=\"x\" ") with | .error _ => true | .ok _ => false) = true := by
  obtain ⟨r, h1, h2⟩ := parse_total s
  rw [h] at h2
  exact ⟨r, h1, h2, by decide, by decide⟩


/-! ## A3-N1/N2: `Name` comparisons -/

def nameObs (n : parse.adapted.NameA) : NameObs := ⟨bv n.source, n.insensitive⟩

/-- A3-N1: `Name == &str` and `&str == Name` (both call `name_eq_str`). -/
theorem name_eq_str_total (n : parse.adapted.NameA) (s : Slice U8) :
    parse.adapted.name_eq_str n s = ok (nameEqStr (nameObs n) (bv s)) := by
  apply eq_ok_of_spec'
  unfold parse.adapted.name_eq_str
  split
  · rename_i h
    apply WP.spec_mono (eq_ignore_ascii_case_spec n.source s)
    intro r hr; simp [hr, nameEqStr, nameObs, h, eqIgnoreAsciiCase, lower]
  · rename_i h
    apply WP.spec_mono (bytes_eq_spec n.source s)
    intro r hr; simp [hr, nameEqStr, nameObs, h, bv_eq_iff]

/-- A3-N2: derived `Name == Name`. -/
theorem name_eq_total (a b : parse.adapted.NameA) :
    parse.adapted.name_eq a b = ok (nameEq (nameObs a) (nameObs b)) := by
  apply eq_ok_of_spec'
  unfold parse.adapted.name_eq
  apply WP.spec_bind (bytes_eq_spec a.source b.source)
  intro r hr
  split
  · rename_i h; apply (WP.spec_ok _).mpr
    have : a.source.val = b.source.val := by simpa [hr] using h
    simp [nameEq, nameObs, bv, this]
  · rename_i h; apply (WP.spec_ok _).mpr
    have : a.source.val ≠ b.source.val := by simpa [hr] using h
    simp [nameEq, nameObs, ← bv_eq_iff] at this ⊢; intro h'; exact absurd h' this

theorem bool_cmp_eq (a b : Bool) : parse.adapted.bool_cmp a b = ok (cmpBool a b) := by
  cases a <;> cases b <;> rfl

/-- A3-N2: derived `Name::cmp`. -/
theorem name_cmp_total (a b : parse.adapted.NameA) :
    parse.adapted.name_cmp a b = ok (nameCmp (nameObs a) (nameObs b)) := by
  apply eq_ok_of_spec'
  unfold parse.adapted.name_cmp
  apply WP.spec_bind (bytes_cmp_spec a.source b.source)
  intro o ho
  cases o <;> simp [nameCmp, nameObs, thenCmp, ← ho, bool_cmp_eq]

/-- A3-N2: derived `Name::partial_cmp` is `Some (cmp)`. -/
theorem name_partial_cmp_total (a b : parse.adapted.NameA) :
    parse.adapted.name_partial_cmp a b = ok (some (nameCmp (nameObs a) (nameObs b))) := by
  apply eq_ok_of_spec'
  unfold parse.adapted.name_partial_cmp
  apply WP.spec_bind (bytes_cmp_spec a.source b.source)
  intro o ho
  cases o <;> simp [nameCmp, nameObs, thenCmp, ← ho, bool_cmp_eq]


/-! ## A2 (partial): accessors under an explicit representation premise -/

theorem source_as_ref_eq (src : parse.adapted.SourceA) :
    ∃ x, parse.adapted.source_as_ref src = ok x ∧ bv x = (match src with | .Atom _ v => vv v | .Dynamic v => vv v) := by
  cases src <;> exact ⟨_, rfl, by simp [bv, vv, alloc.vec.Vec.deref, alloc.vec.Vec.val]⟩

/-- `as_ref` returns the observable source (no premise). -/
theorem as_ref_total (m : parse.adapted.MimeA) :
    ∃ x, parse.adapted.MimeA.as_ref m = ok x ∧ bv x = (obsOf m).source := by
  obtain ⟨x, hx, hb⟩ := source_as_ref_eq m.source
  exact ⟨x, by simp [parse.adapted.MimeA.as_ref, hx], by simp [obsOf, srcOf, hb]⟩

/-- `type_` returns the observable type, provided the slash index is within the source. -/
theorem type_total (m : parse.adapted.MimeA) (h : m.slash.val ≤ (srcOf m).length) :
    ∃ n, parse.adapted.MimeA.type_ m = ok n ∧ nameObs n = ⟨(obsOf m).type_, true⟩ := by
  apply ok_of_spec'
  obtain ⟨x, hx, hb⟩ := source_as_ref_eq m.source
  unfold parse.adapted.MimeA.type_
  rw [hx]; try simp only [bind_tc_ok]
  have hxl : m.slash.val ≤ x.length := by
    have := congrArg List.length hb; simp [bv] at this; simp [srcOf] at h; split at h <;> simp_all [Slice.length]
  step as ⟨y, hy, hyl⟩
  simp [nameObs, obsOf, srcOf, bv, hy]
  rw [← hb]; simp [bv, List.map_take]

/-- `essence_str` returns the observable essence, provided the recorded semicolon is within the source. -/
theorem essence_str_total (m : parse.adapted.MimeA) (h : (semiOf m).getD (srcOf m).length ≤ (srcOf m).length) :
    ∃ x, parse.adapted.MimeA.essence_str m = ok x ∧ bv x = (obsOf m).essence := by
  apply ok_of_spec'
  obtain ⟨x, hx, hb⟩ := source_as_ref_eq m.source
  have hsrc : bv x = srcOf m := by rw [hb]; simp [srcOf]
  have hxl : (srcOf m).length = x.length := by rw [← hsrc]; simp
  unfold parse.adapted.MimeA.essence_str parse.adapted.MimeA.semicolon
  rw [hx]; try simp only [bind_tc_ok]
  rcases hp : m.params with i | ⟨i, v⟩ | _ <;> try simp only [bind_tc_ok]
  · have hi : i.val ≤ x.length := by simp [semiOf, hp] at h; omega
    step as ⟨y, hy, hyl⟩
    simp [obsOf, semiOf, hp, ← hsrc, bv, hy, List.map_take]
  · have hi : i.val ≤ x.length := by simp [semiOf, hp] at h; omega
    step as ⟨y, hy, hyl⟩
    simp [obsOf, semiOf, hp, ← hsrc, bv, hy, List.map_take]
  · step as ⟨y, hy, hyl⟩
    simp [obsOf, semiOf, hp, ← hsrc, bv, hy, List.map_take, Slice.len, Slice.length]


/-! ## Representation validity of parsed values, and accessors without premises -/

def endE (m : parse.adapted.MimeA) : Nat := (semiOf m).getD (srcOf m).length

/-- The bounds that every accessor needs: the slash precedes the end of the essence,
which lies within the source, and a recorded `+` lies strictly between them. -/
def ValidM (m : parse.adapted.MimeA) : Prop :=
  m.slash.val < endE m ∧ endE m ≤ (srcOf m).length ∧
    ∀ p, m.plus = some p → m.slash.val < p.val ∧ p.val < endE m

def ValidR : core.result.Result parse.adapted.MimeA parse.ParseError → Prop
  | .Ok m => ValidM m
  | .Err _ => True

theorem valid_of (L : List Nat) (m : parse.adapted.MimeA) (sl e : Nat)
    (hslash : m.slash.val = sl) (he : (semiOf m).getD (srcOf m).length = e) (hsl : sl < e)
    (hse : e ≤ (srcOf m).length) (heL : e ≤ L.length) (hplus : PlusInv L (sl + 1) e m.plus) : ValidM m := by
  unfold ValidM endE; rw [he, hslash]
  refine ⟨hsl, hse, ?_⟩
  intro p hp
  unfold PlusInv at hplus
  rw [hp] at hplus
  simp only [Option.map_some] at hplus
  rcases hlp : lastPlus 0 none ((L.take e).drop (sl + 1)) with _ | k
  · rw [hlp] at hplus; simp at hplus
  · rw [hlp] at hplus; simp at hplus
    have hk := lastPlus_bound _ 0 none k hlp
    simp at hk
    omega

theorem parse_valid (s : Slice U8) : parse.adapted.parse s ⦃ r => ValidR r ⦄ := by
  have hbl := bv_length s
  have hsL : s.val.length = s.length := by simp [Slice.length]
  unfold parse.adapted.parse
  rw [eq_ok_of_spec' (bytes_eq_spec s parse.adapted.STAR_STAR_BYTES)]
  simp only [bind_tc_ok, bind_ok]
  split
  · unfold parse.adapted.star_star parse.adapted.atom
    step as ⟨v, hv⟩
    have hsrc : vv v = [42, 47, 42] := by rw [← bv_STAR, hv]; rfl
    simp [ValidR, ValidM, endE, semiOf, srcOf, hsrc]
  · unfold parse.adapted.parse_type
    apply WP.spec_bind (parse_type_loop_spec s 0#usize (relParse (bv s)) (by simp)
      (by simp [R, accT, lower, relParse]))
    intro r hr
    rcases r with sl | e
    · obtain ⟨hsl0, hsll, h47, hRs⟩ := hr
      step as ⟨i1, hi1⟩
      unfold parse.adapted.parse_subtype
      apply WP.spec_bind (parse_subtype_loop_spec s sl.val none i1 i1 (relParse (bv s)) hi1 le_rfl (by omega)
        (by simp [PlusInv]; rfl) (by rw [hi1]; exact hRs))
      intro r1 hr1
      rcases r1 with ⟨plus, semi⟩ | e
      · rcases semi with _ | semi
        · obtain ⟨hplus, hT⟩ := hr1
          step as ⟨v, hv⟩
          have hvl : (vv v).length = s.length := by rw [vv_lower v s hv]; simp [lower, hbl]
          apply valid_of (bv s) _ sl.val s.length rfl (by simp [semiOf, srcOf, hvl]) (by omega)
            (by simp [srcOf, hvl]) (by rw [hbl]) (by rw [hi1] at hplus; exact hplus)
        · obtain ⟨hss, hsemil, h59, hplus, hRp⟩ := hr1
          unfold parse.adapted.params_from_str
          step as ⟨st0, hst0⟩
          have hslsemi : sl.val < semi.val := by omega
          apply WP.spec_bind (params_from_str_loop_spec s sl.val semi st0 .None (relParse (bv s))
            (by rw [hst0]; exact pinv_init (bv s) sl.val semi.val _ hslsemi (by rw [hbl]; exact hsemil) h59 hRp))
          intro r3 hr3
          rcases r3 with ps | e
          · obtain ⟨_, _, _, hsh, _, hord, hend, hfix, hRT⟩ := hr3
            rw [hi1] at hplus
            rcases ps with i | ⟨semicolon, indices⟩ | _
            · obtain ⟨hi, hi15, hch, hutf⟩ := hsh
              step as ⟨v, hv⟩
              have hvl : (vv v).length = s.length := by rw [vv_lower v s hv]; simp [lower, hbl]
              apply valid_of (bv s) _ sl.val semi.val rfl (by simp [semiOf, hi]) hslsemi
                (by simp [srcOf, hvl]; omega) (by rw [hbl]; omega) hplus
            · have hsc : semicolon.val = semi.val := hsh.1
              have hvalid : ∀ p ∈ (alloc.vec.Vec.deref indices).val.map ixv,
                  p.1.1 ≤ p.1.2 ∧ p.1.2 ≤ s.length ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ s.length := by
                intro p hp
                have := hord.2 p (by simpa [pairsOf, alloc.vec.Vec.deref] using hp)
                rw [hbl] at this; omega
              apply WP.spec_bind (lower_ascii_with_params_spec s semicolon _ (by omega) hvalid)
              intro v hv
              apply (WP.spec_ok _).mpr
              have hvl : (vv v).length = s.length := by rw [hv, norm_length, hbl]
              apply valid_of (bv s) _ sl.val semi.val rfl (by simp [semiOf, hsc]) hslsemi
                (by simp [srcOf, hvl]; omega) (by rw [hbl]; omega) hplus
            · step as ⟨s1, hs1, hs1l⟩
              step as ⟨v, hv⟩
              have hb1 : bv s1 = (bv s).take semi.val := by simp [bv, hs1]
              have hvv : vv v = lower ((bv s).take semi.val) := by rw [← hb1]; exact hv
              have hvl : (vv v).length = semi.val := by rw [hvv]; simp [lower, hbl]; omega
              apply valid_of (bv s) _ sl.val semi.val rfl (by simp [semiOf, srcOf, hvl]) hslsemi
                (by simp [srcOf, hvl]) (by rw [hbl]; omega) hplus
          · simp only at hr3 ⊢; apply (WP.spec_ok _).mpr; simp [ValidR]
      · simp only at hr1 ⊢; apply (WP.spec_ok _).mpr; simp [ValidR]
    · simp only at hr ⊢; apply (WP.spec_ok _).mpr; simp [ValidR]


theorem srcOf_len_le (m : parse.adapted.MimeA) : (srcOf m).length ≤ Usize.max := by
  unfold srcOf; split <;> simp [vv] <;> scalar_tac

theorem source_as_ref_spec (src : parse.adapted.SourceA) :
    parse.adapted.source_as_ref src ⦃ x => bv x = (match src with | .Atom _ v => vv v | .Dynamic v => vv v) ⦄ := by
  cases src <;> simp [parse.adapted.source_as_ref, bv, vv, alloc.vec.Vec.deref, alloc.vec.Vec.val]

theorem slice_tail (x : Slice U8) (a : Usize) (en : Usize) (hle : a.val + 1 ≤ en.val) (hen : en.val ≤ x.length)
    (P : Slice U8 → Prop) (hP : ∀ y : Slice U8, bv y = slc (bv x) (a.val + 1, en.val) → P y) :
    (do let i ← a + 1#usize
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) x { start := i, «end» := en })
      ⦃ y => P y ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨y, hy, hyl⟩
  apply hP; rw [← hi]; simp [bv, hy, map_slice', slc_eq_slice]

/-- A2: `subtype` returns the observable subtype of a valid value. -/
theorem subtype_total (m : parse.adapted.MimeA) (h : ValidM m) :
    ∃ n, parse.adapted.MimeA.subtype m = ok n ∧ nameObs n = ⟨(obsOf m).subtype, true⟩ := by
  apply ok_of_spec'
  obtain ⟨h1, h2, h3⟩ := h
  unfold parse.adapted.MimeA.subtype parse.adapted.MimeA.semicolon
  apply WP.spec_bind (source_as_ref_spec m.source)
  intro x hb
  have hsrc : bv x = srcOf m := by rw [hb]; simp [srcOf]
  have hxl : (srcOf m).length = x.length := by rw [← hsrc]; simp
  have tail : ∀ en : Usize, en.val = (m.plus.map (·.val)).getD (endE m) →
      (do let i ← m.slash + 1#usize
          let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) x { start := i, «end» := en }
          ok ({ source := s, insensitive := true } : parse.adapted.NameA)) ⦃ n => nameObs n = ⟨(obsOf m).subtype, true⟩ ⦄ := by
    intro en hen
    have hle : m.slash.val + 1 ≤ en.val ∧ en.val ≤ x.length := by
      rw [hen]; rcases hp : m.plus with _ | p
      · simp only [Option.map_none, Option.getD_none]; omega
      · have := h3 p hp; simp only [Option.map_some, Option.getD_some]; omega
    step as ⟨i, hi⟩
    step as ⟨y, hy0, hyl⟩
    have hy : bv y = slc (bv x) (m.slash.val + 1, en.val) := by rw [← hi]; simp [bv, hy0, map_slice', slc_eq_slice]
    show (⟨bv y, true⟩ : NameObs) = ⟨slc (srcOf m) (m.slash.val + 1, (m.plus.map (·.val)).getD (endE m)), true⟩
    rw [hy, ← hen, hsrc]
  split
  · rename_i hp
    split <;> rename_i hq <;> simp only [bind_tc_ok, bind_ok] <;> apply tail <;>
      simp [endE, semiOf, hq, hp, Slice.len, hxl, Slice.length]
  · rename_i p hp
    simp only [bind_tc_ok, bind_ok]; apply tail; simp [hp]

/-- A2: `suffix` returns the observable suffix of a valid value. -/
theorem suffix_total (m : parse.adapted.MimeA) (h : ValidM m) :
    ∃ o, parse.adapted.MimeA.suffix m = ok o ∧ o.map nameObs = (obsOf m).suffix.map (fun t => ⟨t, true⟩) := by
  apply ok_of_spec'
  obtain ⟨h1, h2, h3⟩ := h
  unfold parse.adapted.MimeA.suffix parse.adapted.MimeA.semicolon
  apply WP.spec_bind (source_as_ref_spec m.source)
  intro x hb
  have hsrc : bv x = srcOf m := by rw [hb]; simp [srcOf]
  have hxl : (srcOf m).length = x.length := by rw [← hsrc]; simp
  have tail : ∀ en : Usize, en.val = endE m →
      (match m.plus with
        | none => ok none
        | some idx => do
          let i ← idx + 1#usize
          let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) x { start := i, «end» := en }
          ok (some ({ source := s, insensitive := true } : parse.adapted.NameA)))
        ⦃ o => o.map nameObs = (obsOf m).suffix.map (fun t => ⟨t, true⟩) ⦄ := by
    intro en hen
    rcases hp : m.plus with _ | p
    · simp [obsOf, hp]
    · have hpb := h3 p hp
      simp only
      step as ⟨i, hi⟩
      step as ⟨y, hy0, hyl⟩
      have hy : bv y = slc (bv x) (p.val + 1, en.val) := by rw [← hi]; simp [bv, hy0, map_slice', slc_eq_slice]
      rw [show (obsOf m).suffix = some (slc (srcOf m) (p.val + 1, endE m)) by simp [obsOf, hp, endE]]
      simp only [Option.map_some, nameObs]
      rw [hy, hen, hsrc]
  split <;> rename_i hq <;> simp only [bind_tc_ok, bind_ok] <;> apply tail <;>
    simp [endE, semiOf, hq, Slice.len, hxl, Slice.length]

/-- A2 for parsed values: no premise beyond the value coming from `parse`. -/
theorem parsed_accessors (s : Slice U8) (m : parse.adapted.MimeA)
    (h : parse.adapted.parse s = ok (.Ok m)) :
    (∃ n, parse.adapted.MimeA.type_ m = ok n ∧ nameObs n = ⟨(obsOf m).type_, true⟩) ∧
    (∃ n, parse.adapted.MimeA.subtype m = ok n ∧ nameObs n = ⟨(obsOf m).subtype, true⟩) ∧
    (∃ o, parse.adapted.MimeA.suffix m = ok o ∧ o.map nameObs = (obsOf m).suffix.map (fun t => ⟨t, true⟩)) ∧
    (∃ x, parse.adapted.MimeA.essence_str m = ok x ∧ bv x = (obsOf m).essence) ∧
    (∃ x, parse.adapted.MimeA.as_ref m = ok x ∧ bv x = (obsOf m).source) := by
  have hv : ValidM m := by
    have := parse_valid s
    rw [h] at this
    simpa [ValidR] using (WP.spec_ok _).mp this
  obtain ⟨h1, h2, h3⟩ := hv
  exact ⟨type_total m (by unfold endE at h1 h2; omega), subtype_total m ⟨h1, h2, h3⟩,
    suffix_total m ⟨h1, h2, h3⟩, essence_str_total m (by unfold endE at h2; exact h2), as_ref_total m⟩

end MimeProofs
