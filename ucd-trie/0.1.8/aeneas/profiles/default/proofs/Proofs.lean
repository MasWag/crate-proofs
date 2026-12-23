import Core

open Aeneas Aeneas.Std
open ucd_trie

namespace TrieProofs

def chosenWord (t : TrieSetSlice) (cp : Nat) : Option U64 :=
  if cp < 2048 then t.tree1_level1.val[cp / 64]?
  else if cp < 65536 then
    t.tree2_level1.val[cp / 64 - 32]?.bind fun leaf =>
      t.tree2_level2.val[leaf.val]?
  else
    t.tree3_level1.val[cp / 4096 - 16]?.bind fun page =>
      t.tree3_level2.val[64 * page.val + (cp / 64) % 64]?.bind fun leaf =>
        t.tree3_level3.val[leaf.val]?

def valid (t : TrieSetSlice) : Prop :=
  32 ≤ t.tree1_level1.val.length ∧
  (∀ leaf ∈ t.tree2_level1.val, leaf.val < t.tree2_level2.val.length) ∧
  (∀ page ∈ t.tree3_level1.val,
    ∀ offset < 64, ∃ leaf,
      t.tree3_level2.val[64 * page.val + offset]? = some leaf ∧
      leaf.val < t.tree3_level3.val.length)

def member (t : TrieSetSlice) (cp : Nat) : Bool :=
  cp ≤ 0x10FFFF && (chosenWord t cp).any (fun word => word.val.testBit (cp % 64))

private theorem get_spec (s : Slice α) (i : Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = .ok s.val[i.val]? := rfl

private theorem mask63 (n : Usize) : (n &&& 63#usize).val = n.val % 64 := by
  rw [UScalar.val_and]
  change n.val &&& 63 = _
  exact Nat.and_two_pow_sub_one_eq_mod n.val 6

private theorem chunk_spec (t : TrieSetSlice) (cp : Usize) (word : U64) :
    TrieSetSlice.chunk_contains t cp word ⦃ b => b = word.val.testBit (cp.val % 64) ⦄ := by
  unfold TrieSetSlice.chunk_contains
  step*
  · rw [i_post, mask63]
    omega
  · simp only [UScalar.eq_equiv, i2_post]
    rw [UScalar.val_and]
    change decide (i1.val &&& 1 = 1) = _
    rw [Nat.and_one_is_mod, i1_post, i_post, mask63]
    simp [Nat.testBit]

private theorem cast32 (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have h := UScalar.cast_inBounds_spec .Usize x (by scalar_tac)
  simpa only [lift, WP.spec_ok] using h

private theorem cast8 (x : U8) : (UScalar.cast .Usize x).val = x.val := by
  have h := UScalar.cast_inBounds_spec .Usize x (by scalar_tac)
  simpa only [lift, WP.spec_ok] using h

attribute [local step] chunk_spec

theorem contains_u32_spec (t : TrieSetSlice) (cp : U32) (validTable : valid t) :
    TrieSetSlice.contains_u32 t cp ⦃ b => b = member t cp.val ⦄ := by
  obtain ⟨htree1, htree2, htree3⟩ := validTable
  have w6 : (6 : Int) < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have w12 : (12 : Int) < System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  unfold TrieSetSlice.contains_u32 TrieSetSlice.contains
  split
  · simp [member]
    scalar_tac
  · rename_i hrange
    have hr : cp.val ≤ 1114111 := by scalar_tac
    simp only [lift, bind_ok]
    split
    · rename_i hsmall
      have hsmall' : cp.val < 2048 := by
        simpa [UScalar.lt_equiv, cast32] using hsmall
      step*
      have hpos : cp.val / 64 < t.tree1_level1.val.length := by omega
      simp [member, chosenWord, hr, hsmall', List.getElem?_eq_getElem hpos,
        b_post, i1_post, i_post, Nat.shiftRight_eq_div_pow]
    · rename_i hsmall
      have hsmall' : ¬cp.val < 2048 := by
        simpa [UScalar.lt_equiv, cast32] using hsmall
      split
      · rename_i hmedium
        have hmed : cp.val < 65536 := by
          simpa [UScalar.lt_equiv, cast32] using hmedium
        step*
        rw [get_spec]
        simp only [bind_ok]
        have hindex : i1.val = cp.val / 64 - 32 := by
          rw [i1_post, i_post, cast32, Nat.shiftRight_eq_div_pow]
        rw [hindex]
        cases hleaf : t.tree2_level1.val[cp.val / 64 - 32]? with
        | none => simp [member, chosenWord, hr, hsmall', hmed, hleaf]
        | some leaf =>
          have hm := List.mem_of_getElem? hleaf
          have hleafBound := htree2 leaf hm
          step*
          simp [member, chosenWord, *]
      · rename_i hmedium
        have hmed : ¬ cp.val < 65536 := by
          simpa [UScalar.lt_equiv, cast32] using hmedium
        step*
        rw [get_spec]
        simp only [bind_ok]
        have hindex : i1.val = cp.val / 4096 - 16 := by
          rw [i1_post, i_post, cast32, Nat.shiftRight_eq_div_pow]
        rw [hindex]
        cases hpage : t.tree3_level1.val[cp.val / 4096 - 16]? with
        | none => simp [member, chosenWord, hr, hsmall', hmed, hpage]
        | some page =>
          have hm := List.mem_of_getElem? hpage
          obtain ⟨leafModel, hleaf, hleafBound⟩ := htree3 page hm ((cp.val / 64) % 64) (by omega)
          step*
          · rw [cast8, CHUNK_SIZE]
            scalar_tac
          · rw [i3_post, mask63, cast8, CHUNK_SIZE]
            scalar_tac
          · have hpos := (List.getElem?_eq_some_iff.mp hleaf).1
            simp only [i6_post, i3_post, mask63, i4_post, cast8, cast32,
              CHUNK_SIZE, Nat.shiftRight_eq_div_pow, Slice.length]
            scalar_tac
          · have hpos : i6.val = 64 * page.val + (cp.val / 64) % 64 := by
              rw [i6_post, i3_post, mask63, i4_post, cast8, cast32, CHUNK_SIZE,
                Nat.shiftRight_eq_div_pow]
              scalar_tac
            have hlookup : t.tree3_level2.val[i6.val]? = some leafModel := by
              simpa only [hpos] using hleaf
            have he : leaf = leafModel := leaf_post.trans (List.getElem?_eq_some_iff.mp hlookup).2
            simpa [cast8, he, Slice.length] using hleafBound
          · have hpos : i6.val = 64 * page.val + (cp.val / 64) % 64 := by
              rw [i6_post, i3_post, mask63, i4_post, cast8, cast32, CHUNK_SIZE,
                Nat.shiftRight_eq_div_pow]
              scalar_tac
            have hlookup : t.tree3_level2.val[i6.val]? = some leafModel := by
              simpa only [hpos] using hleaf
            have he : leaf = leafModel := leaf_post.trans (List.getElem?_eq_some_iff.mp hlookup).2
            simp [member, chosenWord, hr, hsmall', hmed, hpage, hleaf,
              List.getElem?_eq_getElem hleafBound, b_post, i1_post, he]

theorem contains_out_of_range (t : TrieSetSlice) (cp : U32) (h : 0x10FFFF < cp.val) :
    TrieSetSlice.contains_u32 t cp = .ok false := by
  unfold TrieSetSlice.contains_u32
  have hr : cp > 1114111#u32 := by scalar_tac
  simp only [hr, ↓reduceIte]

/-- The six tables in the owned representation, in their original order. -/
def view (t : owned.TrieSetOwned) : TrieSetSlice where
  tree1_level1 := t.tree1_level1.slice
  tree2_level1 := t.tree2_level1.slice
  tree2_level2 := t.tree2_level2.slice
  tree3_level1 := t.tree3_level1.slice
  tree3_level2 := t.tree3_level2.slice
  tree3_level3 := t.tree3_level3.slice

theorem owned_as_slice (t : owned.TrieSetOwned) :
    owned.TrieSetOwned.as_slice t = .ok (view t) := by
  have borrow {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := by
    apply Slice.ext
    simp only [alloc.vec.Vec.deref, Slice.from_val, alloc.vec.Vec.val]
  simp only [owned.TrieSetOwned.as_slice, view, borrow]

theorem owned_contains_u32 (t : owned.TrieSetOwned) (cp : U32)
    (validTable : valid (view t)) :
    owned.TrieSetOwned.contains_u32 t cp ⦃ b => b = member (view t) cp.val ⦄ := by
  unfold owned.TrieSetOwned.contains_u32
  simp only [owned_as_slice, bind_ok]
  exact contains_u32_spec (view t) cp validTable

end TrieProofs
