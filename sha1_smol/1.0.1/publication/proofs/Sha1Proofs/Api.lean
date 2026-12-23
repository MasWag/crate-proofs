/-
  Contracts for the release-body constructors, accessors and derived traits of
  sha1_smol 1.0.1 that the pinned tools translate unchanged (specification
  C-LEN, C-NEW, C-DEFAULT, C-RESET, C-CLONE-SHA1, C-BYTES, C-DEQ, C-DDEFAULT,
  C-DCOPY and the DigestParseError traits). This file refers only to
  definitions that also occur in the release-body (default) model.
-/
import Sha1Proofs.Defs

namespace Sha1Proofs
open Aeneas Aeneas.Std Result
open sha1_smol Sha1Spec

namespace Api

theorem H0_toList :
    H0.toList = [0x67452301#32, 0xefcdab89#32, 0x98badcfe#32, 0x10325476#32, 0xc3d2e1f0#32] := rfl

theorem stateWords_DEFAULT_STATE : stateWords DEFAULT_STATE = H0.toList := by
  simp [stateWords, DEFAULT_STATE, H0_toList, Array.make]

theorem absorbed_empty (buf : List Sha1Spec.Byte) (hbuf : buf.length = 64) :
    Absorbed H0.toList 0 0 buf [] := by
  refine ⟨hbuf, by decide, by decide, by simp, by simp, ?_⟩
  simp [blocksOf, hashBlocks]

/-- Byte `k` (from the least significant end) of a word, as produced by
    `(x >> k) as u8`. -/
theorem setWidth_ushiftRight_eq_extractLsb' (x : BitVec 32) (k : Nat) :
    (x >>> k).setWidth 8 = x.extractLsb' k 8 := by
  ext i hi
  simp [BitVec.getLsbD_ushiftRight]

theorem stateWords_eq_iff (s : Sha1State) (H : HashValue) :
    stateWords s = H.toList ↔ ∃ x0 x1 x2 x3 x4 : Std.U32, s.state.val = [x0, x1, x2, x3, x4] ∧
      x0.bv = H.h0 ∧ x1.bv = H.h1 ∧ x2.bv = H.h2 ∧ x3.bv = H.h3 ∧ x4.bv = H.h4 := by
  simp only [stateWords, HashValue.toList, List.map_eq_cons_iff, List.map_eq_nil_iff]
  constructor
  · rintro ⟨x0, l0, h0, e0, x1, l1, rfl, e1, x2, l2, rfl, e2, x3, l3, rfl, e3, x4, l4, rfl, e4, rfl⟩
    exact ⟨x0, x1, x2, x3, x4, h0, e0, e1, e2, e3, e4⟩
  · rintro ⟨x0, x1, x2, x3, x4, h, e0, e1, e2, e3, e4⟩
    exact ⟨_, _, h, e0, _, _, rfl, e1, _, _, rfl, e2, _, _, rfl, e3, _, _, rfl, e4, rfl⟩

theorem map_bv_inj (l₁ l₂ : List Std.U32) : l₁.map (·.bv) = l₂.map (·.bv) ↔ l₁ = l₂ :=
  (List.map_injective_iff.mpr (fun x y hxy => (UScalar.eq_equiv_bv_eq x y).mpr hxy)).eq_iff

theorem stateWords_inj (a b : Sha1State) : stateWords a = stateWords b ↔ a = b := by
  rcases a with ⟨a⟩; rcases b with ⟨b⟩
  simp only [stateWords, map_bv_inj, Sha1State.mk.injEq, Array.eq_iff]

theorem allM_ne_u32 (l₁ l₂ : List Std.U32) (h : l₁.length = l₂.length) :
    List.allM (fun (xy : Std.U32 × Std.U32) => do
        let b ← liftFun2 core.cmp.impls.PartialEqU32.ne xy.1 xy.2; ok (decide ¬ b = true))
        (List.zip l₁ l₂) =
      ok (decide (l₁ = l₂)) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all <;> rfl
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih' := ih ys h
      simp only [liftFun2] at ih' ⊢
      by_cases hxy : x = y
      · subst hxy
        simp [List.allM] at ih' ⊢
        exact ih'
      · have hv : ¬ (x.val = y.val) := by intro e; exact hxy (by scalar_tac)
        simp [List.allM, hv, hxy]; rfl

end Api

open Api

/-- C-LEN: `DIGEST_LENGTH` is 20, the length of every serialized digest. -/
theorem digest_length_spec :
    DIGEST_LENGTH.val = 20 ∧ ∀ H : HashValue, (digestBytes H).length = DIGEST_LENGTH.val := by
  unfold DIGEST_LENGTH
  refine ⟨rfl, fun H => ?_⟩
  simp [digestBytes, HashValue.toList, wordToBytesBE]

/-- C-NEW: `Sha1::new()` returns a hasher that has absorbed the empty message. -/
theorem new_spec : ∃ s, Sha1.new = ok s ∧ Rep s [] := by
  refine ⟨_, rfl, ?_⟩
  simp only [Rep, stateWords_DEFAULT_STATE]
  exact absorbed_empty _ (by simp)

/-- C-DEFAULT: `<Sha1 as Default>::default()` is `Sha1::new()`, hence absorbed `[]`. -/
theorem default_spec :
    Sha1.Insts.CoreDefaultDefault.default = Sha1.new ∧
    ∃ s, Sha1.Insts.CoreDefaultDefault.default = ok s ∧ Rep s [] :=
  ⟨rfl, new_spec⟩

/-- C-RESET: for every raw hasher, `reset` succeeds and the result has absorbed
    `[]`; the stale buffer bytes are kept. -/
theorem reset_spec (s : Sha1) :
    ∃ s', Sha1.reset s = ok s' ∧ Rep s' [] ∧ s'.blocks.block = s.blocks.block := by
  refine ⟨_, rfl, ?_, rfl⟩
  simp only [Rep, stateWords_DEFAULT_STATE]
  exact absorbed_empty _ (by simp)

/-- C-CLONE-SHA1: `clone` copies every field, so it preserves `Rep`. -/
theorem clone_sha1_spec (s : Sha1) :
    ∃ s', Sha1.Insts.CoreCloneClone.clone s = ok s' ∧ s' = s ∧
      ∀ m, Rep s m → Rep s' m := by
  refine ⟨s, ?_, rfl, fun _ h => h⟩
  simp [Sha1.Insts.CoreCloneClone.clone, Sha1State.Insts.CoreCloneClone.clone,
    Blocks.Insts.CoreCloneClone.clone, core.clone.impls.CloneU64.clone, lift]

/-- C-BYTES: `Digest::bytes` is the big-endian serialization of the five words. -/
theorem bytes_spec (d : Digest) (H : HashValue) (h : stateWords d.data = H.toList) :
    ∃ a, Digest.bytes d = ok a ∧ a.val.map (·.bv) = digestBytes H := by
  have hs : Digest.bytes d ⦃ a => a.val.map (·.bv) = digestBytes H ⦄ := by
    obtain ⟨x0, x1, x2, x3, x4, hv, e0, e1, e2, e3, e4⟩ := (stateWords_eq_iff _ _).mp h
    obtain ⟨h0, h1, h2, h3, h4⟩ := H
    simp only at e0 e1 e2 e3 e4
    subst e0 e1 e2 e3 e4
    unfold Digest.bytes
    step*
    simp_all [Array.make, digestBytes, HashValue.toList, wordToBytesBE, UScalar.cast_bv_eq,
      setWidth_ushiftRight_eq_extractLsb']
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (ext i hi; simp)
  cases hb : Digest.bytes d using Result.cases <;> simp_all

/-- C-BYTES without premise: every digest's five words form some hash value
    `H`, and `Digest::bytes` returns its big-endian serialization. -/
theorem bytes_spec_total (d : Digest) :
    ∃ H a, stateWords d.data = H.toList ∧ Digest.bytes d = ok a ∧
      a.val.map (·.bv) = digestBytes H := by
  have hl : d.data.state.val.length = 5 := by simp
  obtain ⟨x0, x1, x2, x3, x4, hx⟩ : ∃ x0 x1 x2 x3 x4, d.data.state.val = [x0, x1, x2, x3, x4] := by
    match h : d.data.state.val, hl with
    | [x0, x1, x2, x3, x4], _ => exact ⟨x0, x1, x2, x3, x4, rfl⟩
  let H : HashValue := ⟨x0.bv, x1.bv, x2.bv, x3.bv, x4.bv⟩
  have hw : stateWords d.data = H.toList :=
    (stateWords_eq_iff _ _).mpr ⟨x0, x1, x2, x3, x4, hx, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨a, ha, hb⟩ := bytes_spec d H hw
  exact ⟨H, a, hw, ha, hb⟩

/-- C-DEQ: derived `PartialEq` on `Digest` is equality of the five words. -/
theorem digest_eq_spec (d₁ d₂ : Digest) :
    Digest.Insts.CoreCmpPartialEqDigest.eq d₁ d₂ =
      ok (decide (stateWords d₁.data = stateWords d₂.data)) := by
  have hl : d₁.data.state.val.length = d₂.data.state.val.length := by simp
  simp only [Digest.Insts.CoreCmpPartialEqDigest.eq, Sha1State.Insts.CoreCmpPartialEqSha1State.eq,
    core.array.equality.PartialEqArray.eq, Array.length, hl, ↓reduceIte]
  refine (allM_ne_u32 _ _ hl).trans ?_
  simp [stateWords, map_bv_inj]

/-- C-DDEFAULT: `Digest::default()` has five zero words. -/
theorem digest_default_spec :
    ∃ d, Digest.Insts.CoreDefaultDefault.default = ok d ∧ stateWords d.data = [0, 0, 0, 0, 0] := by
  simp [Digest.Insts.CoreDefaultDefault.default, Sha1State.Insts.CoreDefaultDefault.default,
    core.default.DefaultArray.default, stateWords, Array.repeat]

/-- C-DCOPY: derived `Clone` on `Digest` is the identity. -/
theorem digest_clone_spec (d : Digest) : Digest.Insts.CoreCloneClone.clone d = ok d := rfl

/-- DigestParseError (a single value): `eq` is always true. -/
theorem parse_error_eq_spec (a b : DigestParseError) :
    DigestParseError.Insts.CoreCmpPartialEqDigestParseError.eq a b = ok true := rfl

/-- DigestParseError: `cmp` is always `Equal`. -/
theorem parse_error_cmp_spec (a b : DigestParseError) :
    DigestParseError.Insts.CoreCmpOrd.cmp a b = ok Ordering.eq := rfl

/-- DigestParseError: `partial_cmp` is always `Some Equal`. -/
theorem parse_error_partial_cmp_spec (a b : DigestParseError) :
    DigestParseError.Insts.CoreCmpPartialOrdDigestParseError.partial_cmp a b =
      ok (some Ordering.eq) := by
  simp [DigestParseError.Insts.CoreCmpPartialOrdDigestParseError.partial_cmp, parse_error_cmp_spec]

/-- DigestParseError: `clone` is the identity. -/
theorem parse_error_clone_spec (a : DigestParseError) :
    DigestParseError.Insts.CoreCloneClone.clone a = ok a := rfl

end Sha1Proofs
