/-
  Round 2 contracts on the adapted bodies (specification "Round 2 additions"):
  C-SHA1-ORD (`Ord::cmp` / `PartialOrd::partial_cmp` for `Sha1`),
  C-DORD / C-DORD-PARTIAL for `Digest` stated with the specification's
  `Sha1Spec.digestCmp`, and C-FROM-SLICE (the `&[u8]` instance of `from`).
-/
import Sha1Proofs.Contracts
import Sha1SpecOrd

namespace Sha1Proofs
open Aeneas Aeneas.Std Result
open sha1_smol Sha1Spec

namespace Ord

/-- The proof-side `Compare.lexCmp` is the specification's `lexCmpNat`. -/
theorem lexCmp_eq (xs ys : List Nat) : Compare.lexCmp xs ys = lexCmpNat xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [Compare.lexCmp, lexCmpNat, ih]
      rcases Nat.lt_trichotomy x y with h | h | h
      · simp [h, compare_lt_iff_lt.mpr h]
      · subst h; simp
      · simp [h, Nat.not_lt.mpr (Nat.le_of_lt h), compare_gt_iff_gt.mpr h]

/-- The raw fields of a hasher, observed as naturals (spec `Sha1Fields`). -/
def fields (s : Sha1) : Sha1Fields :=
  { state := s.state.state.val.map (·.val), bufLen := s.blocks.len.val,
    block := s.blocks.block.val.map (·.val), len := s.len.val }

def byteVals (b : Std.Array Std.U8 64#usize) : List Nat := b.val.map (·.val)

theorem blocks_loop_wp (a b : Std.Array Std.U8 64#usize) :
    adapted.blocks_cmp_adapted_loop a b 0#usize ⦃ r => r = Compare.lexCmp (byteVals a) (byteVals b) ⦄ := by
  unfold adapted.blocks_cmp_adapted_loop
  apply loop.spec_decr_nat (fun i => 64 - i.val)
    (fun i => i.val ≤ 64 ∧ Compare.lexCmp (byteVals a) (byteVals b) =
      Compare.lexCmp ((byteVals a).drop i.val) ((byteVals b).drop i.val))
  · rintro i ⟨hi, hinv⟩
    unfold adapted.blocks_cmp_adapted_loop.body
    have hd : ∀ d : Std.Array Std.U8 64#usize, ∀ hlt : i.val < 64, (byteVals d).drop i.val =
        (d.val[i.val]'(by simpa using hlt)).val :: (byteVals d).drop (i.val + 1) := by
      intro d hlt
      simp only [byteVals]
      rw [List.drop_eq_getElem_cons (i := i.val) (by simp; omega)]
      simp
    step*
    all_goals
      by_cases hlt : i.val < 64
      · rw [hd a hlt, hd b hlt] at hinv
        rw [hinv]
        subst_vars
        simp only [Compare.lexCmp]
        split_ifs <;> simp_all <;> scalar_tac
      · have : i.val = 64 := by scalar_tac
        first | (exfalso; scalar_tac) | simp_all [byteVals, Compare.lexCmp]
  · simp

end Ord
open Ord

/-- C-DORD stated with the specification's `digestCmp`. -/
theorem digest_cmp_exact (a b : Digest) :
    adapted.digest_cmp_adapted a b =
      ok (digestCmp (a.data.state.val.map (·.val)) (b.data.state.val.map (·.val))) := by
  obtain ⟨r, hr, he⟩ := digest_cmp_spec a b
  rw [hr, he, lexCmp_eq]; rfl

/-- C-DORD-PARTIAL: adapted `PartialOrd::partial_cmp` for `Digest` is `Some ∘ cmp`. -/
theorem digest_partial_cmp_spec (a b : Digest) :
    adapted.digest_partial_cmp_adapted a b =
      ok (partialOfCmp (digestCmp (a.data.state.val.map (·.val)) (b.data.state.val.map (·.val)))) := by
  simp [adapted.digest_partial_cmp_adapted, digest_cmp_exact, partialOfCmp]

theorem blocks_cmp_spec (a b : Blocks) :
    adapted.blocks_cmp_adapted a b =
      ok (blocksCmp a.len.val (byteVals a.block) b.len.val (byteVals b.block)) := by
  have h := blocks_loop_wp a.block b.block
  rw [lexCmp_eq] at h
  unfold adapted.blocks_cmp_adapted
  simp only [blocksCmp, thenCmp]
  rcases Nat.lt_trichotomy a.len.val b.len.val with hl | hl | hl
  · have : a.len < b.len := by scalar_tac
    simp [this, compare_lt_iff_lt.mpr hl]
  · have h1 : ¬ a.len < b.len := by scalar_tac
    have h2 : ¬ a.len > b.len := by scalar_tac
    simp only [h1, h2, ↓reduceIte, hl, compare_eq_iff_eq.mpr rfl]
    cases hr : adapted.blocks_cmp_adapted_loop a.block b.block 0#usize using Result.cases <;>
      simp_all
  · have h1 : ¬ a.len < b.len := by scalar_tac
    have h2 : a.len > b.len := by scalar_tac
    simp [h1, h2, compare_gt_iff_gt.mpr hl]

/-- C-SHA1-ORD: adapted derived `Ord::cmp` for `Sha1` is the specification's
    `sha1Cmp` on the raw fields (stale buffer bytes included). -/
theorem sha1_cmp_spec (a b : Sha1) :
    adapted.sha1_cmp_adapted a b = ok (sha1Cmp (fields a) (fields b)) := by
  unfold adapted.sha1_cmp_adapted
  rw [digest_cmp_exact, blocks_cmp_spec]
  simp only [sha1Cmp, fields, digestCmp, byteVals]
  cases h1 : lexCmpNat (a.state.state.val.map (·.val)) (b.state.state.val.map (·.val)) <;>
    cases h2 : blocksCmp a.blocks.len.val (a.blocks.block.val.map (·.val)) b.blocks.len.val
      (b.blocks.block.val.map (·.val)) <;> simp [thenCmp]
  all_goals
    rcases Nat.lt_trichotomy a.len.val b.len.val with hl | hl | hl
    · simp [compare_lt_iff_lt.mpr hl]; intro h; omega
    · simp [hl]
    · simp [compare_gt_iff_gt.mpr hl, Nat.not_lt.mpr (Nat.le_of_lt hl), hl]

/-- C-SHA1-ORD (`partial_cmp`): `Some ∘ cmp`. -/
theorem sha1_partial_cmp_spec (a b : Sha1) :
    adapted.sha1_partial_cmp_adapted a b = ok (partialOfCmp (sha1Cmp (fields a) (fields b))) := by
  simp [adapted.sha1_partial_cmp_adapted, sha1_cmp_spec, partialOfCmp]

/-- C-FROM-SLICE: `Sha1::from` at `D = &[u8]` (adapted) represents the slice. -/
theorem from_slice_spec (x : Slice Std.U8) (hdom : inDomain (bytesOf x)) :
    ∃ s, adapted.Sha1.from_slice_adapted x = ok s ∧ Rep s (bytesOf x) := by
  obtain ⟨s0, h0, hrep0⟩ := new_spec
  obtain ⟨s, hs, hrep⟩ := update_spec s0 [] x hrep0 (by simpa using hdom)
  refine ⟨s, ?_, by simpa using hrep⟩
  simp [adapted.Sha1.from_slice_adapted, h0, hs]

end Sha1Proofs
