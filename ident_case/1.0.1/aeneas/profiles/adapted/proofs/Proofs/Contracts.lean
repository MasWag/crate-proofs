import Proofs.Funs

/-!
# API contracts of the adapted profile (proof implementation)

Each theorem states a contract of `specification.md` for the generated adapted
function, in the frozen `IdentCaseSpec` vocabulary. Every success contract is a
total-success statement `∃ out, f … = ok out ∧ vbytes out = expected`. None of
them assumes UTF-8 validity. Only the three snake-based variant rules assume
`2 * s.length ≤ Usize.max` (specification, "Allocation premise"). The snake-based
variant rules, and the combined `variant_exact`, assume that the classifier instance
answers the pure classifier `U` at the offsets the release consults
(`ClassifierModels`, local form; see `classifierModels_of_global`).

These are theorems about the add-only byte-level adaptation in
`aeneas/profiles/adapted/patches/`, not about the unchanged release bodies.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP
open IdentCaseSpec

namespace IdentCaseProofs

/-- The generated `RenameRule` mapped to the specification's `Rule`. -/
def toRule : ident_case.RenameRule → Rule
  | .None => .None
  | .LowerCase => .LowerCase
  | .PascalCase => .PascalCase
  | .CamelCase => .CamelCase
  | .SnakeCase => .SnakeCase
  | .ScreamingSnakeCase => .ScreamingSnakeCase
  | .KebabCase => .KebabCase

theorem toRule_injective : Function.Injective toRule := by
  intro a b h; cases a <;> cases b <;> simp_all [toRule]

abbrev variantFn {C : Type} (inst : ident_case.adapted.UppercaseAt C) (r : ident_case.RenameRule)
    (c : C) (s : Slice U8) := ident_case.adapted.apply_to_variant_adapted inst r c s

/-! ## `apply_to_variant` -/

/-- V-None. -/
theorem variant_none {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C) (s : Slice U8) :
    ∃ out, variantFn inst .None c s = .ok out ∧ vbytes out = bytes s :=
  ok_of_spec (by unfold variantFn ident_case.adapted.apply_to_variant_adapted; exact copy_bytes_spec s)

/-- V-Lower. -/
theorem variant_lower {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C) (s : Slice U8) :
    ∃ out, variantFn inst .LowerCase c s = .ok out ∧ vbytes out = (bytes s).map asciiLower := by
  apply ok_of_spec
  unfold variantFn ident_case.adapted.apply_to_variant_adapted
  apply spec_mono (to_ascii_lowercase_spec s); intro w hw; rw [hw, map_lowerB]

/-- V-Pascal. -/
theorem variant_pascal {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C) (s : Slice U8) :
    ∃ out, variantFn inst .PascalCase c s = .ok out ∧ vbytes out = bytes s :=
  ok_of_spec (by unfold variantFn ident_case.adapted.apply_to_variant_adapted; exact copy_bytes_spec s)

/-- A-V-Camel, success part: when byte offset 1 is a char boundary. -/
theorem variant_camel_ok {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C) (s : Slice U8)
    (h : charBoundary1 (bytes s) = true) :
    ∃ out, variantFn inst .CamelCase c s = .ok out ∧ vbytes out = lowerHead (bytes s) :=
  ok_of_spec (by unfold variantFn ident_case.adapted.apply_to_variant_adapted; exact lower_first_ok s h)

/-- A-V-Camel, failure part: the release `variant[..1]` panics exactly otherwise. -/
theorem variant_camel_fail {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C) (s : Slice U8)
    (h : charBoundary1 (bytes s) = false) :
    variantFn inst .CamelCase c s = .fail .assertionFailure := by
  unfold variantFn ident_case.adapted.apply_to_variant_adapted; exact lower_first_fail s h

/-- V-Snake. -/
theorem variant_snake {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C)
    (U : List Nat → Nat → Bool) (s : Slice U8) (hU : ClassifierModels inst c U s)
    (hlen : 2 * s.length ≤ Usize.max) :
    ∃ out, variantFn inst .SnakeCase c s = .ok out ∧ vbytes out = snakeBytes U (bytes s) :=
  ok_of_spec (by unfold variantFn ident_case.adapted.apply_to_variant_adapted
                 exact snake_variant_spec inst c U s hU hlen)

/-- V-Scream. -/
theorem variant_screaming_snake {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C)
    (U : List Nat → Nat → Bool) (s : Slice U8) (hU : ClassifierModels inst c U s)
    (hlen : 2 * s.length ≤ Usize.max) :
    ∃ out, variantFn inst .ScreamingSnakeCase c s = .ok out ∧
      vbytes out = (snakeBytes U (bytes s)).map asciiUpper := by
  apply ok_of_spec
  unfold variantFn ident_case.adapted.apply_to_variant_adapted
  apply spec_bind (snake_variant_spec inst c U s hU hlen); intro w hw
  apply spec_mono (to_ascii_uppercase_spec _); intro w2 hw2
  rw [hw2, vbytes_deref, hw, map_upperB]

/-- V-Kebab. -/
theorem variant_kebab {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C)
    (U : List Nat → Nat → Bool) (s : Slice U8) (hU : ClassifierModels inst c U s)
    (hlen : 2 * s.length ≤ Usize.max) :
    ∃ out, variantFn inst .KebabCase c s = .ok out ∧
      vbytes out = replaceByte underscore hyphen (snakeBytes U (bytes s)) := by
  apply ok_of_spec
  unfold variantFn ident_case.adapted.apply_to_variant_adapted
  apply spec_bind (snake_variant_spec inst c U s hU hlen); intro w hw
  apply spec_mono (replace_underscore_spec _); intro w2 hw2
  rw [hw2, vbytes_deref, hw, dashB_eq]

/-- The snake-based variant rules (the only ones whose output can grow). -/
def growing (r : Rule) : Bool := r == .SnakeCase || r == .ScreamingSnakeCase || r == .KebabCase

/-- Combined exact theorem for `apply_to_variant`, all seven rules: the outcome follows
`variantSpec` (`some o` ↦ success with bytes `o`, `none` ↦ failure). -/
theorem variant_exact {C : Type} (inst : ident_case.adapted.UppercaseAt C) (c : C)
    (U : List Nat → Nat → Bool) (r : ident_case.RenameRule) (s : Slice U8)
    (hU : ClassifierModels inst c U s)
    (hlen : growing (toRule r) = true → 2 * s.length ≤ Usize.max) :
    match variantSpec U (toRule r) (bytes s) with
    | some o => ∃ out, variantFn inst r c s = .ok out ∧ vbytes out = o
    | none => ∃ e, variantFn inst r c s = .fail e := by
  cases r
  · exact variant_none inst c s
  · exact variant_lower inst c s
  · exact variant_pascal inst c s
  · simp only [toRule, variantSpec]
    cases h : charBoundary1 (bytes s)
    · exact ⟨_, variant_camel_fail inst c s h⟩
    · exact variant_camel_ok inst c s h
  · exact variant_snake inst c U s hU (hlen (by decide))
  · exact variant_screaming_snake inst c U s hU (hlen (by decide))
  · exact variant_kebab inst c U s hU (hlen (by decide))

/-- The intended (documentation-derived) total CamelCase contract I-V-Camel. -/
def IntendedVariantCamel : Prop :=
  ∀ (C : Type) (inst : ident_case.adapted.UppercaseAt C) (c : C) (s : Slice U8),
    utf8Valid (bytes s) = true →
    ∃ out, variantFn inst .CamelCase c s = .ok out ∧ vbytes out = variantIntended (fun _ _ => false) .CamelCase (bytes s)

/-- A trivial classifier instance used in the refutations. -/
def noUpper : ident_case.adapted.UppercaseAt Unit := { is_uppercase_at := fun _ _ _ => .ok false }

/-- The empty string. -/
def emptySlice : Slice U8 := Slice.from [] (by simp)
/-- `"É"` (U+00C9), bytes `C3 89`: a one-character Rust identifier. -/
def eAcuteSlice : Slice U8 := Slice.from [195#u8, 137#u8] (by simp; scalar_tac)

theorem bytes_from (l : List U8) (h : l.length ≤ Usize.max) :
    bytes (Slice.from l h) = l.map (·.val) := by simp [bytes]

theorem bytes_emptySlice : bytes emptySlice = [] := by simp [emptySlice, bytes_from]
theorem bytes_eAcuteSlice : bytes eAcuteSlice = [195, 137] := by simp [eAcuteSlice, bytes_from]

/-- I-V-Camel is refuted: `CamelCase.apply_to_variant("")` fails. -/
theorem variant_camel_empty_fails :
    variantFn noUpper .CamelCase () emptySlice = .fail .assertionFailure :=
  variant_camel_fail noUpper () emptySlice (by rw [bytes_emptySlice]; decide +kernel)

/-- I-V-Camel is refuted on a legal identifier: `CamelCase.apply_to_variant("É")` fails. -/
theorem variant_camel_non_ascii_fails :
    variantFn noUpper .CamelCase () eAcuteSlice = .fail .assertionFailure :=
  variant_camel_fail noUpper () eAcuteSlice (by rw [bytes_eAcuteSlice]; decide +kernel)

theorem not_intendedVariantCamel : ¬ IntendedVariantCamel := by
  intro h
  obtain ⟨out, hout, -⟩ := h Unit noUpper () emptySlice (by rw [bytes_emptySlice]; decide +kernel)
  rw [variant_camel_empty_fails] at hout
  exact fail_not_ok hout

/-! ## `apply_to_field` -/

abbrev fieldFn (r : ident_case.RenameRule) (s : Slice U8) := ident_case.adapted.apply_to_field_adapted r s

/-- F-None. -/
theorem field_none (s : Slice U8) : ∃ out, fieldFn .None s = .ok out ∧ vbytes out = bytes s :=
  ok_of_spec (by unfold fieldFn ident_case.adapted.apply_to_field_adapted; exact copy_bytes_spec s)

/-- F-Lower (identity, as in the release). -/
theorem field_lower (s : Slice U8) : ∃ out, fieldFn .LowerCase s = .ok out ∧ vbytes out = bytes s :=
  ok_of_spec (by unfold fieldFn ident_case.adapted.apply_to_field_adapted; exact copy_bytes_spec s)

/-- F-Snake (identity). -/
theorem field_snake (s : Slice U8) : ∃ out, fieldFn .SnakeCase s = .ok out ∧ vbytes out = bytes s :=
  ok_of_spec (by unfold fieldFn ident_case.adapted.apply_to_field_adapted; exact copy_bytes_spec s)

/-- F-Pascal. -/
theorem field_pascal (s : Slice U8) :
    ∃ out, fieldFn .PascalCase s = .ok out ∧ vbytes out = pascalField (bytes s) :=
  ok_of_spec (by unfold fieldFn ident_case.adapted.apply_to_field_adapted; exact pascal_field_spec s)

/-- A-F-Camel, success part. -/
theorem field_camel_ok (s : Slice U8) (h : charBoundary1 (pascalField (bytes s)) = true) :
    ∃ out, fieldFn .CamelCase s = .ok out ∧ vbytes out = lowerHead (pascalField (bytes s)) := by
  apply ok_of_spec
  unfold fieldFn ident_case.adapted.apply_to_field_adapted
  apply spec_bind (pascal_field_spec s); intro w hw
  apply spec_mono (lower_first_ok _ (by rw [vbytes_deref, hw]; exact h)); intro w2 hw2
  rw [hw2, vbytes_deref, hw]

/-- A-F-Camel, failure part. -/
theorem field_camel_fail (s : Slice U8) (h : charBoundary1 (pascalField (bytes s)) = false) :
    fieldFn .CamelCase s = .fail .assertionFailure := by
  unfold fieldFn ident_case.adapted.apply_to_field_adapted
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (pascal_field_spec s)
  rw [hw, bind_ok]
  exact lower_first_fail _ (by rw [vbytes_deref, hwv]; exact h)

/-- F-Scream. -/
theorem field_screaming_snake (s : Slice U8) :
    ∃ out, fieldFn .ScreamingSnakeCase s = .ok out ∧ vbytes out = (bytes s).map asciiUpper := by
  apply ok_of_spec
  unfold fieldFn ident_case.adapted.apply_to_field_adapted
  apply spec_mono (to_ascii_uppercase_spec s); intro w hw; rw [hw, map_upperB]

/-- F-Kebab. -/
theorem field_kebab (s : Slice U8) :
    ∃ out, fieldFn .KebabCase s = .ok out ∧ vbytes out = replaceByte underscore hyphen (bytes s) := by
  apply ok_of_spec
  unfold fieldFn ident_case.adapted.apply_to_field_adapted
  apply spec_mono (replace_underscore_spec s); intro w hw; rw [hw, dashB_eq]

/-- Combined exact theorem for `apply_to_field`, all seven rules; no premise. -/
theorem field_exact (r : ident_case.RenameRule) (s : Slice U8) :
    match fieldSpec (toRule r) (bytes s) with
    | some o => ∃ out, fieldFn r s = .ok out ∧ vbytes out = o
    | none => ∃ e, fieldFn r s = .fail e := by
  cases r
  · exact field_none s
  · exact field_lower s
  · exact field_pascal s
  · simp only [toRule, fieldSpec]
    cases h : charBoundary1 (pascalField (bytes s))
    · exact ⟨_, field_camel_fail s h⟩
    · exact field_camel_ok s h
  · exact field_snake s
  · exact field_screaming_snake s
  · exact field_kebab s

/-- The intended total CamelCase field contract I-F-Camel. -/
def IntendedFieldCamel : Prop :=
  ∀ (s : Slice U8), utf8Valid (bytes s) = true →
    ∃ out, fieldFn .CamelCase s = .ok out ∧ vbytes out = fieldIntended .CamelCase (bytes s)

/-- `"__"`, a legal Rust identifier made only of underscores. -/
def underscoresSlice : Slice U8 := Slice.from [95#u8, 95#u8] (by simp; scalar_tac)

theorem pascalField_underscores : pascalField [95, 95] = [] := by
  simp [pascalField, List.splitOn_cons_eq_ite_modifyHead, underscore]

/-- I-F-Camel is refuted: `CamelCase.apply_to_field("")` fails. -/
theorem field_camel_empty_fails : fieldFn .CamelCase emptySlice = .fail .assertionFailure :=
  field_camel_fail emptySlice (by
    rw [bytes_emptySlice]; simp [pascalField, List.splitOn_nil]; decide +kernel)

/-- I-F-Camel is refuted on a legal identifier: `CamelCase.apply_to_field("__")` fails. -/
theorem field_camel_underscores_fails : fieldFn .CamelCase underscoresSlice = .fail .assertionFailure :=
  field_camel_fail underscoresSlice (by
    have : bytes underscoresSlice = [95, 95] := by simp [underscoresSlice, bytes_from]
    rw [this, pascalField_underscores]; decide +kernel)

/-- `"é"` (U+00E9), bytes `C3 A9`. -/
def eAcuteLowerSlice : Slice U8 := Slice.from [195#u8, 169#u8] (by simp; scalar_tac)

/-- I-F-Camel is refuted on a non-ASCII first character: `CamelCase.apply_to_field("é")` fails. -/
theorem field_camel_non_ascii_fails : fieldFn .CamelCase eAcuteLowerSlice = .fail .assertionFailure :=
  field_camel_fail eAcuteLowerSlice (by
    have : bytes eAcuteLowerSlice = [195, 169] := by simp [eAcuteLowerSlice, bytes_from]
    have hp : pascalField [195, 169] = [195, 169] := by
      simp [pascalField, List.splitOn_cons_eq_ite_modifyHead, underscore, asciiUpper, isAsciiLower,
        inRange]
    rw [this, hp]; decide +kernel)

theorem not_intendedFieldCamel : ¬ IntendedFieldCamel := by
  intro h
  obtain ⟨out, hout, -⟩ := h underscoresSlice (by
    have : bytes underscoresSlice = [95, 95] := by simp [underscoresSlice, bytes_from]
    rw [this]; decide +kernel)
  rw [field_camel_underscores_fails] at hout
  exact fail_not_ok hout

/-! ## `FromStr::from_str` -/

def L_lower : List Nat := [108, 111, 119, 101, 114, 99, 97, 115, 101]
def L_pascal : List Nat := [80, 97, 115, 99, 97, 108, 67, 97, 115, 101]
def L_camel : List Nat := [99, 97, 109, 101, 108, 67, 97, 115, 101]
def L_snake : List Nat := [115, 110, 97, 107, 101, 95, 99, 97, 115, 101]
def L_scream : List Nat := [83, 67, 82, 69, 65, 77, 73, 78, 71, 95, 83, 78, 65, 75, 69, 95, 67, 65, 83, 69]
def L_kebab : List Nat := [107, 101, 98, 97, 98, 45, 99, 97, 115, 101]

theorem ruleName_eq :
    ruleName .LowerCase = some L_lower ∧ ruleName .PascalCase = some L_pascal ∧
    ruleName .CamelCase = some L_camel ∧ ruleName .SnakeCase = some L_snake ∧
    ruleName .ScreamingSnakeCase = some L_scream ∧ ruleName .KebabCase = some L_kebab := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ruleName, Option.some.injEq] <;> decide +kernel

theorem fromStrSpec_eq (l : List Nat) :
    fromStrSpec l =
      if L_lower = l then some .LowerCase else if L_pascal = l then some .PascalCase
      else if L_camel = l then some .CamelCase else if L_snake = l then some .SnakeCase
      else if L_scream = l then some .ScreamingSnakeCase else if L_kebab = l then some .KebabCase
      else none := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ruleName_eq
  have h0 : ruleName .None = none := rfl
  simp only [fromStrSpec, allRules, List.find?_cons, List.find?_nil, h0, h1, h2, h3, h4, h5, h6]
  by_cases e1 : l = L_lower
  · subst e1; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
  by_cases e2 : l = L_pascal
  · subst e2; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
  by_cases e3 : l = L_camel
  · subst e3; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
  by_cases e4 : l = L_snake
  · subst e4; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
  by_cases e5 : l = L_scream
  · subst e5; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
  by_cases e6 : l = L_kebab
  · subst e6; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
  have n1 := Ne.symm e1; have n2 := Ne.symm e2; have n3 := Ne.symm e3
  have n4 := Ne.symm e4; have n5 := Ne.symm e5; have n6 := Ne.symm e6
  rw [if_neg n1, if_neg n2, if_neg n3, if_neg n4, if_neg n5, if_neg n6]
  iterate 7 (split; · rename_i h; simp at h <;> contradiction)
  rfl

/-- P1: `from_str` is total on every byte slice and follows `fromStrSpec` exactly. -/
theorem from_str_exact (s : Slice U8) :
    match fromStrSpec (bytes s) with
    | some r => ∃ r', ident_case.adapted.from_str_adapted s = .ok (.Ok r') ∧ toRule r' = r
    | none => ident_case.adapted.from_str_adapted s = .ok (.Err ()) := by
  rw [fromStrSpec_eq]
  have lit : ∀ (n : Usize) (l : List U8) (h : l.length = n.val),
      bytes (Array.to_slice (Array.make n l h)) = l.map (·.val) := by
    intro n l h; simp [bytes, Array.to_slice, Array.make]
  unfold ident_case.adapted.from_str_adapted
  simp only [lift, bind_ok, bytes_eq_spec, lit]
  simp only [List.map_cons, List.map_nil]
  generalize bytes s = l
  by_cases e1 : l = L_lower
  · subst e1; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab, toRule]
  by_cases e2 : l = L_pascal
  · subst e2; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab, toRule]
  by_cases e3 : l = L_camel
  · subst e3; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab, toRule]
  by_cases e4 : l = L_snake
  · subst e4; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab, toRule]
  by_cases e5 : l = L_scream
  · subst e5; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab, toRule]
  by_cases e6 : l = L_kebab
  · subst e6; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab, toRule]
  have n1 := Ne.symm e1; have n2 := Ne.symm e2; have n3 := Ne.symm e3
  have n4 := Ne.symm e4; have n5 := Ne.symm e5; have n6 := Ne.symm e6
  simp only [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab] at n1 n2 n3 n4 n5 n6 e1 e2 e3 e4 e5 e6 ⊢
  simp [n1, n2, n3, n4, n5, n6, e1, e2, e3, e4, e5, e6]

/-- Model fact S2 (`FromStrNeverNone`). -/
theorem fromStrNeverNone : FromStrNeverNone := by
  intro l; rw [fromStrSpec_eq]; split_ifs <;> simp

/-- P2: no input parses to `RenameRule::None`. -/
theorem from_str_never_none (s : Slice U8) (r : ident_case.RenameRule)
    (h : ident_case.adapted.from_str_adapted s = .ok (.Ok r)) : r ≠ .None := by
  have hx := from_str_exact s
  intro hr; subst hr
  cases hs : fromStrSpec (bytes s) with
  | none => rw [hs] at hx; simp only at hx; rw [hx] at h; simp at h
  | some r0 =>
    rw [hs] at hx; obtain ⟨r', hr', hto⟩ := hx
    rw [hr'] at h; simp at h; subst h
    exact fromStrNeverNone (bytes s) (by rw [hs, ← hto]; rfl)

/-- Model fact S1 (`FromStrExact`): `fromStrSpec` accepts exactly the spelling of each rule. -/
theorem fromStrExact : FromStrExact := by
  intro l r
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ruleName_eq
  have h0 : ruleName .None = none := rfl
  rw [fromStrSpec_eq]
  cases r <;> simp only [h0, h1, h2, h3, h4, h5, h6] <;>
  (by_cases e1 : l = L_lower
   · subst e1; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
   by_cases e2 : l = L_pascal
   · subst e2; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
   by_cases e3 : l = L_camel
   · subst e3; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
   by_cases e4 : l = L_snake
   · subst e4; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
   by_cases e5 : l = L_scream
   · subst e5; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
   by_cases e6 : l = L_kebab
   · subst e6; simp [L_lower, L_pascal, L_camel, L_snake, L_scream, L_kebab]
   have n1 := Ne.symm e1; have n2 := Ne.symm e2; have n3 := Ne.symm e3
   have n4 := Ne.symm e4; have n5 := Ne.symm e5; have n6 := Ne.symm e6
   simp [n1, n2, n3, n4, n5, n6, e1, e2, e3, e4, e5, e6])

end IdentCaseProofs
