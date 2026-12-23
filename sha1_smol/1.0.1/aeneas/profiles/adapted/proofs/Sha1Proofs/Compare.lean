/-
  Comparisons on the adapted bodies: derived `PartialEq` for `Sha1` (through
  `sha1_eq_adapted`) and derived `Ord` for `Digest` (through
  `digest_cmp_adapted`). Specification E-SHA1-OBS / E-SHA1-RESET (inferred
  expectations, refuted here) and C-DORD.
-/
import Sha1Proofs.Api

namespace Sha1Proofs
open Aeneas Aeneas.Std Result
open sha1_smol Sha1Spec

namespace Compare
open Api

theorem state_eq_spec (a b : Sha1State) :
    Sha1State.Insts.CoreCmpPartialEqSha1State.eq a b = ok (decide (a.state.val = b.state.val)) := by
  have hl : a.state.val.length = b.state.val.length := by simp
  simp only [Sha1State.Insts.CoreCmpPartialEqSha1State.eq,
    core.array.equality.PartialEqArray.eq, Array.length, hl, ↓reduceIte]
  exact allM_ne_u32 _ _ hl

theorem allM_ne_u8 (l₁ l₂ : List Std.U8) (h : l₁.length = l₂.length) :
    List.allM (fun (xy : Std.U8 × Std.U8) => do
        let b ← liftFun2 core.cmp.impls.PartialEqU8.ne xy.1 xy.2; ok (decide ¬ b = true))
        (List.zip l₁ l₂) =
      ok (decide (l₁ = l₂)) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all; rfl
  | cons x xs ih =>
    cases l₂ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih' := ih ys h
      simp only [liftFun2] at ih' ⊢
      by_cases hxy : x = y
      · subst hxy
        simp at ih' ⊢
        exact ih'
      · have hv : ¬ (x.val = y.val) := by intro e; exact hxy (by scalar_tac)
        simp [hv, hxy]; rfl

theorem index_full (blk : Std.Array Std.U8 64#usize) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice Std.U8)) blk () =
      ok blk.to_slice := by
  simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice.index]

theorem slice_eq_u8 (s₁ s₂ : Slice Std.U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s₁ s₂ = ok (decide (s₁.val = s₂.val)) := by
  unfold core.slice.cmp.PartialEqSlice.eq
  by_cases hl : s₁.length = s₂.length
  · simp only [hl, ↓reduceIte]
    exact allM_ne_u8 _ _ (by simpa [Slice.length] using hl)
  · have : s₁.val ≠ s₂.val := fun h => hl (by simp [Slice.length, h])
    simp [hl, this]

/-- Derived `PartialEq` for `Sha1` (adapted): structural equality of every
    field, including all 64 buffer bytes (stale ones too). -/
theorem sha1_eq_spec (a b : Sha1) :
    ∃ r, adapted.sha1_eq_adapted a b = ok r ∧ (r = true ↔ a = b) := by
  rcases a with ⟨⟨sa⟩, ⟨la, ba⟩, na⟩; rcases b with ⟨⟨sb⟩, ⟨lb, bb⟩, nb⟩
  simp only [adapted.sha1_eq_adapted, adapted.blocks_eq_adapted, state_eq_spec, index_full,
    slice_eq_u8, Array.val_to_slice, bind_tc_ok]
  by_cases h1 : sa.val = sb.val <;> by_cases h2 : la = lb <;> by_cases h3 : ba.val = bb.val <;>
    by_cases h4 : na = nb <;> simp_all [Array.eq_iff]

/-- Lexicographic comparison of two lists of naturals (unsigned order of
    `[u32; 5]`). -/
def lexCmp : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => if x < y then .lt else if y < x then .gt else lexCmp xs ys

/-- The five words of a digest as unsigned integers. -/
def wordVals (d : Digest) : List Nat := d.data.state.val.map (·.val)

theorem digest_cmp_wp (a b : Digest) :
    adapted.digest_cmp_adapted a b ⦃ r => r = lexCmp (wordVals a) (wordVals b) ⦄ := by
  unfold adapted.digest_cmp_adapted adapted.digest_cmp_adapted_loop
  apply loop.spec_decr_nat (fun i => 5 - i.val)
    (fun i => i.val ≤ 5 ∧ lexCmp (wordVals a) (wordVals b) =
      lexCmp ((wordVals a).drop i.val) ((wordVals b).drop i.val))
  · rintro i ⟨hi, hinv⟩
    unfold adapted.digest_cmp_adapted_loop.body
    have hd : ∀ d : Digest, ∀ hlt : i.val < 5, (wordVals d).drop i.val =
        (d.data.state.val[i.val]'(by simpa using hlt)).val :: (wordVals d).drop (i.val + 1) := by
      intro d hlt
      simp only [wordVals]
      rw [List.drop_eq_getElem_cons (i := i.val) (by simp; omega)]
      simp
    step*
    all_goals
      by_cases hlt : i.val < 5
      · rw [hd a hlt, hd b hlt] at hinv
        rw [hinv]
        subst_vars
        simp only [lexCmp]
        split_ifs <;> simp_all <;> scalar_tac
      · have : i.val = 5 := by scalar_tac
        first | (exfalso; scalar_tac) | simp_all [wordVals, lexCmp]
  · simp

end Compare
open Compare

/-- C-DORD (adapted `Ord::cmp` for `Digest`): lexicographic order of the five
    words read as unsigned integers. -/
theorem digest_cmp_spec (a b : Digest) :
    ∃ r, adapted.digest_cmp_adapted a b = ok r ∧ r = lexCmp (wordVals a) (wordVals b) := by
  have h := digest_cmp_wp a b
  cases hr : adapted.digest_cmp_adapted a b using Result.cases <;> simp_all

/-- Refutation of the inferred expectations E-SHA1-OBS and E-SHA1-RESET:
    two hashers that both represent the empty message (a fresh one, and the
    reset of a raw hasher whose 64 buffer bytes are `1`) compare unequal.
    For a reset hasher reached through `new`/`update_adapted`, see
    `Sha1Proofs.reset_not_eq_new`. -/
theorem sha1_eq_not_observational :
    ∃ s₁ s₂ s₀, Sha1.new = ok s₁ ∧ Sha1.reset s₀ = ok s₂ ∧ Rep s₁ [] ∧ Rep s₂ [] ∧
      adapted.sha1_eq_adapted s₂ s₁ = ok false := by
  obtain ⟨s₁, h₁, r₁⟩ := new_spec
  let s₀ : Sha1 := { s₁ with blocks := { s₁.blocks with block := Array.repeat 64#usize 1#u8 } }
  obtain ⟨s₂, h₂, r₂, hb⟩ := reset_spec s₀
  refine ⟨s₁, s₂, s₀, h₁, h₂, r₁, r₂, ?_⟩
  obtain ⟨r, hr, hiff⟩ := sha1_eq_spec s₂ s₁
  rw [hr]
  have hne : s₂ ≠ s₁ := by
    intro e
    have : s₂.blocks.block = s₁.blocks.block := by rw [e]
    rw [hb] at this
    simp only [Sha1.new, ok.injEq] at h₁
    subst h₁
    simp [s₀, Array.eq_iff] at this
  cases r <;> simp_all

end Sha1Proofs
