/-
  Streaming contracts of sha1_smol (adapted profile): `Sha1::new` (C-NEW),
  `update_adapted` (C-UPDATE), `from_adapted` (C-FROM), repeated updates
  (C-UPDATE-SEQ), and the helper obligation for `Blocks::input`
  (`input_adapted`).  The compression step `process_adapted` is used only
  through the hypothesis `ProcessCorrect`.
-/
import Sha1Proofs.Defs

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open sha1_smol Sha1Spec

namespace Sha1Proofs.Update

theorem spec_ok_exists {α : Type _} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ out, m = .ok out ∧ p out := by
  cases m using Result.cases with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp h⟩
  | vis effect k => exact False.elim ((WP.spec_vis effect k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

/-! ## Pure facts about `blocksOf` and `hashBlocks` -/

theorem blocksOf_of_lt {l : List Sha1Spec.Byte} (h : l.length < 64) : blocksOf l = [] := by
  unfold blocksOf
  rw [Nat.div_eq_of_lt h]; rfl

theorem blocksOf_of_ge {l : List Sha1Spec.Byte} (h : 64 ≤ l.length) :
    blocksOf l = l.take 64 :: blocksOf (l.drop 64) := by
  unfold blocksOf
  have hd : l.length / 64 = (l.drop 64).length / 64 + 1 := by
    rw [List.length_drop]; omega
  rw [hd, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.mul_zero, List.drop_zero, List.cons.injEq, true_and]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, List.drop_drop]
  congr 2
  omega

theorem blocksOf_nil : blocksOf ([] : List Sha1Spec.Byte) = [] := blocksOf_of_lt (by simp)

theorem blocksOf_append_aux (k : Nat) : ∀ (A B : List Sha1Spec.Byte), A.length = 64 * k →
    blocksOf (A ++ B) = blocksOf A ++ blocksOf B := by
  induction k with
  | zero =>
    intro A B h
    have : A = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [blocksOf_nil]
  | succ k ih =>
    intro A B h
    rw [blocksOf_of_ge (l := A ++ B) (by simp; omega), blocksOf_of_ge (l := A) (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ih (A.drop 64) B (by simp; omega)]
    rfl

theorem blocksOf_append {A B : List Sha1Spec.Byte} (h : A.length % 64 = 0) :
    blocksOf (A ++ B) = blocksOf A ++ blocksOf B :=
  blocksOf_append_aux (A.length / 64) A B (by omega)

theorem blocksOf_take_full (l : List Sha1Spec.Byte) :
    blocksOf (l.take (64 * (l.length / 64))) = blocksOf l := by
  conv_rhs => rw [← List.take_append_drop (64 * (l.length / 64)) l]
  rw [blocksOf_append (by rw [List.length_take]; omega),
    blocksOf_of_lt (l := List.drop _ l) (by rw [List.length_drop]; omega), List.append_nil]

theorem blocksOf_single {l : List Sha1Spec.Byte} (h : l.length = 64) : blocksOf l = [l] := by
  rw [blocksOf_of_ge (by omega), blocksOf_of_lt (l := l.drop 64) (by rw [List.length_drop]; omega),
    List.take_of_length_le (by omega)]

theorem hashBlocks_append (H : HashValue) (A B : List (List Sha1Spec.Byte)) :
    hashBlocks H (A ++ B) = hashBlocks (hashBlocks H A) B := by
  simp [hashBlocks, List.foldl_append]

theorem hashBlocks_nil (H : HashValue) : hashBlocks H [] = H := rfl

theorem hashBlocks_single (H : HashValue) (b : List Sha1Spec.Byte) : hashBlocks H [b] = compress H b := rfl

/-! ## Small facts about the generated operations -/

theorem bytesOf_length (x : Slice Std.U8) : (bytesOf x).length = x.val.length := by
  simp [bytesOf]

theorem min_usize_spec (x y : Std.Usize) :
    core.cmp.min core.cmp.OrdUsize x y ⦃ z => z.val = Min.min x.val y.val ⦄ := by
  simp only [core.cmp.min, liftFun2, WP.spec_ok]
  simp

theorem as_block_ok (c : Slice Std.U8) (h : c.val.length = 64) :
    ∃ arr : Array Std.U8 64#usize, adapted.as_block_adapted c = ok arr ∧ arr.val = c.val := by
  have h1 : Slice.len c = 64#usize := by scalar_tac
  unfold adapted.as_block_adapted core.array.TryFromSharedArraySlice.try_from
  simp [h1, massert]

/-! ## The block loop of `input_adapted` -/

abbrev LoopSt := Std.U32 × (Array Std.U8 64#usize) × Std.U64 × Sha1State × Std.Usize

def loopInv (x : Slice Std.U8) (H : HashValue) (L : Nat) : LoopSt → Prop
  | (i, a, len, st, off) =>
    off.val ≤ x.val.length ∧ (off.val % 64 ≠ 0 → off.val = x.val.length) ∧
    i.val = off.val % 64 ∧ len.val = L + 64 * (off.val / 64) ∧
    (a.val.map (·.bv)).take (off.val % 64) = ((bytesOf x).take off.val).drop (64 * (off.val / 64)) ∧
    stateWords st = (hashBlocks H (blocksOf ((bytesOf x).take off.val))).toList

def loopPost (x : Slice Std.U8) (H : HashValue) (L : Nat) :
    (Std.U32 × (Array Std.U8 64#usize) × Std.U64 × Sha1State) → Prop
  | (i, a, len, st) =>
    i.val = x.val.length % 64 ∧ len.val = L + 64 * (x.val.length / 64) ∧
    (a.val.map (·.bv)).take (x.val.length % 64) = (bytesOf x).drop (64 * (x.val.length / 64)) ∧
    stateWords st = (hashBlocks H (blocksOf (bytesOf x))).toList

theorem loop_body_spec (hp : ProcessCorrect) (x : Slice Std.U8) (H : HashValue) (L : Nat)
    (hL : L + x.val.length ≤ Std.U64.max)
    (i : Std.U32) (a : Array Std.U8 64#usize) (len : Std.U64) (st : Sha1State) (off : Std.Usize)
    (hinv : loopInv x H L (i, a, len, st, off)) :
    adapted.input_adapted_loop0.body x i a len st off ⦃ r =>
      match r with
      | .done y => loopPost x H L y
      | .cont p' => loopInv x H L p' ∧ x.val.length - p'.2.2.2.2.val < x.val.length - off.val ⦄ := by
  obtain ⟨hoff, hpart, hi, hlen, hbuf, hst⟩ := hinv
  simp only [adapted.input_adapted_loop0.body]
  split
  next hlt =>
    have hlt' : off.val < x.val.length := by scalar_tac
    have h0 : off.val % 64 = 0 := by
      by_contra h; have := hpart h; omega
    step as ⟨i3, hi3⟩
    step with min_usize_spec as ⟨n, hn⟩
    step as ⟨i4, hi4⟩
    step as ⟨chunk, hchunk, hchunklen⟩
    have hxl : x.len.val = x.val.length := Slice.len_val x
    have hcl : chunk.len.val = chunk.val.length := Slice.len_val chunk
    have hcl' : chunk.length = chunk.val.length := rfl
    have hbxl := bytesOf_length x
    by_cases hc : chunk.len = 64#usize
    · simp only [hc, ↓reduceIte]
      have hc' : chunk.val.length = 64 := by scalar_tac
      obtain ⟨blk, hblk, hblkv⟩ := as_block_ok chunk hc'
      have hn64 : n.val = 64 := by omega
      have hi4' : i4.val = off.val + 64 := by omega
      have hi4le : i4.val ≤ x.val.length := by omega
      have hcast : (UScalar.cast UScalarTy.U64 blk.to_slice.len).val = 64 := by
        rw [UScalar.cast_val_eq, Slice.len_val]; simp
      simp only [hblk, bind_ok, lift]
      step as ⟨len2, hlen2⟩
      obtain ⟨st2, hst2, hw⟩ := hp st _ blk hst
      simp only [hst2, bind_ok, WP.spec_ok]
      refine ⟨?_, by omega⟩
      unfold loopInv
      have hblkv' : blk.val.map (·.bv) = ((bytesOf x).drop off.val).take 64 := by
        rw [hblkv, hchunk, List.slice, show i4.val - off.val = 64 by omega]
        simp [bytesOf]
      have htk : (bytesOf x).take i4.val
          = (bytesOf x).take off.val ++ ((bytesOf x).drop off.val).take 64 := by
        rw [hi4', List.take_add]
      refine ⟨hi4le, by omega, by omega, by omega, ?_, ?_⟩
      · rw [show i4.val % 64 = 0 by omega, show 64 * (i4.val / 64) = i4.val by omega]
        simp
      · rw [hw, htk, blocksOf_append (by rw [List.length_take]; omega),
          blocksOf_single (l := ((bytesOf x).drop off.val).take 64)
            (by rw [List.length_take, List.length_drop]; omega),
          hashBlocks_append, hashBlocks_single, ← hblkv']
    · simp only [hc, ↓reduceIte]
      have hcne : chunk.val.length ≠ 64 := by
        intro h; apply hc; scalar_tac
      have hnlt : n.val < 64 := by omega
      have hnx : n.val = x.val.length - off.val := by omega
      have hi4' : i4.val = x.val.length := by omega
      step as ⟨sp, hs, hslen, hback⟩
      rcases sp with ⟨s, back⟩
      dsimp only at hs hslen hback ⊢
      have hsl : s.length = chunk.length := by omega
      step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s chunk hsl as ⟨s1, hs1⟩
      simp only [lift, bind_ok, WP.spec_ok]
      refine ⟨?_, by omega⟩
      unfold loopInv
      have hcast : (UScalar.cast UScalarTy.U32 chunk.len).val = n.val := by
        rw [UScalar.cast_val_eq, hcl]
        have h2 : (2:Nat) ^ UScalarTy.U32.numBits = 4294967296 := by
          simp [UScalarTy.numBits]
        rw [h2]; omega
      have hchunkv : chunk.val.map (·.bv) = (bytesOf x).drop off.val := by
        rw [hchunk, List.slice, hi4', List.take_of_length_le (by simp)]
        simp [bytesOf]
      have hal : a.val.length = 64 := by simp
      have hset : (back s1).val.map (·.bv) = chunk.val.map (·.bv) ++ (a.val.drop chunk.val.length).map (·.bv) := by
        rw [hback, hs1]
        simp only [List.setSlice!, List.take_zero, List.nil_append, Nat.zero_add, Nat.sub_zero,
          List.map_append]
        rw [Nat.min_eq_left (by omega), List.take_of_length_le (by omega)]
      refine ⟨?_, fun _ => hi4', ?_, ?_, ?_, ?_⟩
      · show i4.val ≤ x.val.length; omega
      · show (UScalar.cast UScalarTy.U32 chunk.len).val = i4.val % 64; omega
      · show len.val = L + 64 * (i4.val / 64); omega
      · rw [show i4.val % 64 = chunk.val.length by omega, show 64 * (i4.val / 64) = off.val by omega,
          hset, hi4', List.take_of_length_le (l := bytesOf x) (by omega),
          List.take_append_of_le_length (by simp),
          List.take_of_length_le (l := chunk.val.map (·.bv)) (by simp), hchunkv]
      · have hsplit : blocksOf (bytesOf x) = blocksOf ((bytesOf x).take off.val) := by
          conv_lhs => rw [← List.take_append_drop off.val (bytesOf x)]
          rw [blocksOf_append (by rw [List.length_take]; omega),
            blocksOf_of_lt (l := (bytesOf x).drop off.val) (by rw [List.length_drop]; omega),
            List.append_nil]
        rw [hst, hi4', List.take_of_length_le (i := x.val.length) (l := bytesOf x) (by omega),
          hsplit]
  next hge =>
    have hoffx : off.val = x.val.length := by scalar_tac
    have hbxl := bytesOf_length x
    simp only [WP.spec_ok]
    unfold loopPost
    rw [hoffx] at hbuf hst
    rw [List.take_of_length_le (l := bytesOf x) (by omega)] at hbuf hst
    rw [hoffx] at hi hlen
    exact ⟨hi, hlen, hbuf, hst⟩

theorem loop0_spec (hp : ProcessCorrect) (x : Slice Std.U8) (H : HashValue) (L : Nat)
    (hL : L + x.val.length ≤ Std.U64.max)
    (i : Std.U32) (a : Array Std.U8 64#usize) (len : Std.U64) (st : Sha1State) (off : Std.Usize)
    (hinv : loopInv x H L (i, a, len, st, off)) :
    adapted.input_adapted_loop0 i a x len st off ⦃ loopPost x H L ⦄ := by
  unfold adapted.input_adapted_loop0
  apply loop.spec_decr_nat (measure := fun p : LoopSt => x.val.length - p.2.2.2.2.val)
    (inv := loopInv x H L)
  · rintro ⟨i, a, len, st, off⟩ hinv
    try dsimp only
    apply WP.spec_mono (loop_body_spec hp x H L hL i a len st off hinv)
    intro r hr
    cases r with
    | done y => exact hr
    | cont p' => exact hr
  · exact hinv

theorem loop1_eq : adapted.input_adapted_loop1 = adapted.input_adapted_loop0 := by
  funext i a x len st off
  rfl

/-! ## `input_adapted`: the helper obligation for `Blocks::input` -/

/-- Buffered bytes of a `Blocks` value: the first `len` bytes of the buffer. -/
def pending (b : Blocks) : List Sha1Spec.Byte := (b.block.val.map (·.bv)).take b.len.val

theorem setSlice_eq {α : Type _} (bb c : List α) (l : Nat) (h : l + c.length ≤ bb.length) :
    bb.setSlice! l c = bb.take l ++ c ++ bb.drop (l + c.length) := by
  simp only [List.setSlice!]
  rw [Nat.min_eq_left (by omega), List.take_of_length_le (Nat.le_refl _)]

theorem fill_eq (bb xv : List Std.U8) (l k : Nat) (hbb : bb.length = 64) (hk : k ≤ xv.length)
    (hlk : l + k ≤ 64) :
    (bb.setSlice! l (xv.take k)).map (·.bv)
      = (bb.map (·.bv)).take l ++ (xv.map (·.bv)).take k ++ (bb.map (·.bv)).drop (l + k) := by
  rw [setSlice_eq _ _ _ (by rw [List.length_take]; omega)]
  simp only [List.map_append, List.map_take, List.map_drop, List.length_take, Nat.min_eq_left hk]

theorem take_append_len {β : Type _} (A B : List β) (l n : Nat) (hA : A.length = l) (hl : l ≤ n) :
    (A ++ B).take n = A ++ B.take (n - l) := by
  rw [List.take_append, List.take_of_length_le (by omega), hA]

theorem drop_append_len {β : Type _} (A B : List β) (l n : Nat) (hA : A.length = l) (hl : l ≤ n) :
    (A ++ B).drop n = B.drop (n - l) := by
  rw [List.drop_append, List.drop_of_length_le (by omega), hA, List.nil_append]

/-- Postcondition of `input_adapted`, with `p = pending blocks ++ data`:
    the compression function has been applied to exactly `blocksOf p` (in
    order, starting from `H`), `len` grew by `64` per block, and the buffer
    holds the trailing partial block of `p`. -/
def inputPost (blocks : Blocks) (x : Slice Std.U8) (len : Std.U64) (H : HashValue) :
    Blocks × Std.U64 × Sha1State → Prop
  | (b', len', st') =>
    b'.len.val = (pending blocks ++ bytesOf x).length % 64 ∧
    pending b' = (pending blocks ++ bytesOf x).drop
      (64 * ((pending blocks ++ bytesOf x).length / 64)) ∧
    len'.val = len.val + 64 * ((pending blocks ++ bytesOf x).length / 64) ∧
    stateWords st' = (hashBlocks H (blocksOf (pending blocks ++ bytesOf x))).toList

theorem massert_or (b : Std.U32) : massert ((b > 0#u32) || (b = 0#u32)) = ok () := by
  rw [massert_ok]
  by_cases h : b.val = 0
  · have : b = 0#u32 := by scalar_tac
    simp [this]
  · have : b > 0#u32 := by scalar_tac
    simp [this]

/-- Helper obligation for `Blocks::input` (specification.md, "Helper
    obligations"), for the adapted `input_adapted` whose closure body
    (`*len += 64; state.process(block)`) is inlined: with premise
    `blocks.len < 64` and `p = block.take len ++ data`, the closure runs exactly
    on `blocksOf p` in order (observed as the fold of `compress` from `H` and as
    `len` growing by `64` per block); afterwards `blocks.len = |p| % 64` and
    `block.take blocks.len = p.drop (64 * (|p| / 64))`. -/
theorem input_spec (hp : ProcessCorrect) (blocks : Blocks) (x : Slice Std.U8) (len : Std.U64)
    (st : Sha1State) (H : HashValue)
    (hbl : blocks.len.val < 64) (hst : stateWords st = H.toList)
    (hov : len.val + blocks.len.val + x.val.length ≤ Std.U64.max) :
    adapted.input_adapted blocks x len st ⦃ inputPost blocks x len H ⦄ := by
  have hbxl := bytesOf_length x
  have hbbl : blocks.block.val.length = 64 := by simp
  have hpl : (pending blocks).length = blocks.len.val := by
    simp only [pending, List.length_take, List.length_map]; omega
  have hPl : (pending blocks ++ bytesOf x).length = blocks.len.val + x.val.length := by
    rw [List.length_append, hpl, hbxl]
  unfold adapted.input_adapted
  simp only [massert_or, bind_ok]
  by_cases hz : blocks.len.val = 0
  · have hgt : ¬ (blocks.len > 0#u32) := by scalar_tac
    have hpend : pending blocks = [] := by simp [pending, hz]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hgt), loop1_eq]
    have hinv : loopInv x H len.val (blocks.len, blocks.block, len, st, 0#usize) := by
      unfold loopInv
      simp [hz, blocksOf_nil, hashBlocks_nil, hst]
    apply WP.spec_bind (loop0_spec hp x H len.val (by omega) _ _ _ _ _ hinv)
    rintro ⟨i', a', len', st'⟩ hpost
    show WP.spec (ok (({ len := i', block := a' } : Blocks), len', st')) _
    rw [WP.spec_ok]
    unfold loopPost at hpost
    obtain ⟨h1, h2, h3, h4⟩ := hpost
    unfold inputPost
    simp only [hpend, List.nil_append, hbxl]
    refine ⟨h1, ?_, h2, h4⟩
    simp only [pending]
    rw [h1, h3]
  · have hgt : blocks.len > 0#u32 := by scalar_tac
    simp only [hgt, ↓reduceIte, lift, bind_ok]
    have hl : (UScalar.cast UScalarTy.Usize blocks.len).val = blocks.len.val :=
      U32.cast_Usize_val_eq _
    have hbsl : blocks.block.to_slice.len.val = 64 := by simp
    have hxl : x.len.val = x.val.length := Slice.len_val x
    step as ⟨i2, hi2⟩
    step with min_usize_spec as ⟨amt, hamt⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, back, hs1, hs1len, hback⟩
    step as ⟨s2, hs2, hs2len⟩
    have hs12 : s1.length = s2.length := by simp only [Slice.length] at hs1len hs2len ⊢; omega
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s1 s2 hs12 as ⟨s3, hs3⟩
    have hbl3 : (back s3).to_slice.len.val = 64 := by simp
    have hA : (back s3).val.map (·.bv)
        = (blocks.block.val.map (·.bv)).take blocks.len.val ++ (bytesOf x).take amt.val
          ++ (blocks.block.val.map (·.bv)).drop (blocks.len.val + amt.val) := by
      rw [hback, hs3, hs2, List.slice_zero_j, hl]
      exact fill_eq blocks.block.val x.val blocks.len.val amt.val hbbl (by omega) (by omega)
    by_cases hfull : i3.val = 64
    · have heq : i3 = (back s3).to_slice.len := by scalar_tac
      rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
      have hamt64 : amt.val = 64 - blocks.len.val := by omega
      have hcast64 : (UScalar.cast UScalarTy.U64 (back s3).to_slice.len).val = 64 := by
        rw [UScalar.cast_val_eq, Slice.len_val]; simp
      step as ⟨len1, hlen1⟩
      obtain ⟨st1, hst1, hw1⟩ := hp st H (back s3) hst
      simp only [hst1, bind_ok]
      step as ⟨input1, hin1, hin1len⟩
      simp only [massert_True, bind_ok]
      have hin1l : input1.val.length = x.val.length - amt.val := hin1len
      have hinv : loopInv input1 (compress H ((back s3).val.map (·.bv))) len1.val
          (0#u32, back s3, len1, st1, 0#usize) := by
        unfold loopInv
        simp [blocksOf_nil, hashBlocks_nil, hw1]
      apply WP.spec_bind (loop0_spec hp input1 _ len1.val (by omega) _ _ _ _ _ hinv)
      rintro ⟨i', a', len', st'⟩ hpost
      show WP.spec (ok (({ len := i', block := a' } : Blocks), len', st')) _
      rw [WP.spec_ok]
      unfold loopPost at hpost
      obtain ⟨h1, h2, h3, h4⟩ := hpost
      have hA' : (back s3).val.map (·.bv) = (pending blocks ++ bytesOf x).take 64 := by
        rw [hA, take_append_len _ _ _ _ hpl (by omega), List.drop_of_length_le (by simp; omega),
          List.append_nil, hamt64]
        rfl
      have hin : bytesOf input1 = (pending blocks ++ bytesOf x).drop 64 := by
        rw [drop_append_len _ _ _ _ hpl (by omega), ← hamt64]
        simp [bytesOf, hin1, List.map_drop]
      have hP64 : 64 ≤ (pending blocks ++ bytesOf x).length := by omega
      unfold inputPost
      refine ⟨?_, ?_, ?_, ?_⟩
      · show i'.val = _; omega
      · show List.take i'.val (a'.val.map (·.bv)) = _
        rw [h1, h3, hin, List.drop_drop]
        congr 1
        rw [hPl]; omega
      · rw [hPl]; omega
      · rw [h4, hin, hA', blocksOf_of_ge hP64]
        rfl
    · have hne : ¬ i3 = (back s3).to_slice.len := by
        intro h; apply hfull; rw [h]; exact hbl3
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
      have hamtx : amt.val = x.val.length := by omega
      have hcast32 : (UScalar.cast UScalarTy.U32 amt).val = amt.val := by
        rw [UScalar.cast_val_eq]
        have h2 : (2:Nat) ^ UScalarTy.U32.numBits = 4294967296 := by
          simp [UScalarTy.numBits]
        rw [h2]; omega
      step as ⟨i6, hi6⟩
      unfold inputPost
      have hPlt : (pending blocks ++ bytesOf x).length < 64 := by omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · show i6.val = _; omega
      · show List.take i6.val ((back s3).val.map (·.bv)) = _
        rw [hA, hamtx, List.take_of_length_le (l := bytesOf x) (by omega),
          List.take_append_of_le_length (by simp; omega),
          List.take_of_length_le (by simp; omega),
          Nat.div_eq_of_lt hPlt, Nat.mul_zero, List.drop_zero]
        rfl
      · rw [Nat.div_eq_of_lt hPlt]; simp
      · rw [blocksOf_of_lt hPlt, hashBlocks_nil, hst]

end Sha1Proofs.Update

namespace Sha1Proofs

open Sha1Proofs.Update

/-- C-NEW: a fresh hasher represents the empty message. -/
theorem new_rep : ∃ s, Sha1.new = ok s ∧ Rep s [] := by
  refine ⟨_, rfl, ?_⟩
  unfold Rep Absorbed
  refine ⟨by simp, by simp, by simp, by simp, by simp, ?_⟩
  simp only [List.take_nil, blocksOf_nil, hashBlocks_nil]
  unfold stateWords DEFAULT_STATE
  simp only [Array.make, H0, HashValue.toList]
  decide

theorem inDomain_bound {m : List Sha1Spec.Byte} (h : Sha1Spec.inDomain m) :
    m.length < 2305843009213693952 := by
  unfold Sha1Spec.inDomain at h
  have : (2:Nat) ^ 64 = 18446744073709551616 := by norm_num
  omega

/-- C-UPDATE. -/
theorem update_spec_of (hp : ProcessCorrect) (s : Sha1) (m : List Sha1Spec.Byte)
    (data : Slice Std.U8) (hrep : Rep s m) (hdom : Sha1Spec.inDomain (m ++ bytesOf data)) :
    ∃ s', adapted.Sha1.update_adapted s data = ok s' ∧ Rep s' (m ++ bytesOf data) := by
  obtain ⟨hbuf, hbl, hmod, hmlen, hdrop, hh⟩ := hrep
  have hbxl := bytesOf_length data
  have hdom' := inDomain_bound hdom
  rw [List.length_append, hbxl] at hdom'
  have hov : s.len.val + s.blocks.len.val + data.val.length ≤ Std.U64.max := by
    rw [Std.U64.max_eq]; omega
  obtain ⟨⟨b', len', st'⟩, hin, hpost⟩ := spec_ok_exists
    (input_spec hp s.blocks data s.len s.state (hashBlocks H0 (blocksOf (m.take s.len.val)))
      hbl hh hov)
  refine ⟨{ state := st', blocks := b', len := len' }, ?_, ?_⟩
  · unfold adapted.Sha1.update_adapted
    rw [hin, bind_ok]
    rfl
  · unfold inputPost at hpost
    obtain ⟨h1, h2, h3, h4⟩ := hpost
    have hpend : pending s.blocks = m.drop s.len.val := hdrop.symm
    rw [hpend] at h1 h2 h3 h4
    have hAl : (m.take s.len.val).length = s.len.val := by rw [List.length_take]; omega
    have hPl : (m.drop s.len.val ++ bytesOf data).length = s.blocks.len.val + data.val.length := by
      rw [List.length_append, List.length_drop, hbxl]; omega
    have hm : m ++ bytesOf data = m.take s.len.val ++ (m.drop s.len.val ++ bytesOf data) := by
      rw [← List.append_assoc, List.take_append_drop]
    rw [hPl] at h1 h2 h3
    unfold Rep Absorbed
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_⟩
    · show b'.len.val < 64; omega
    · show len'.val % 64 = 0; omega
    · show (m ++ bytesOf data).length = len'.val + b'.len.val
      rw [List.length_append, hbxl]; omega
    · show (m ++ bytesOf data).drop len'.val = (b'.block.val.map (·.bv)).take b'.len.val
      change _ = pending b'
      rw [h2, hm, h3, drop_append_len _ _ s.len.val
        (s.len.val + 64 * ((s.blocks.len.val + data.val.length) / 64)) hAl (by omega)]
      congr 1; omega
    · show stateWords st' = (hashBlocks H0 (blocksOf ((m ++ bytesOf data).take len'.val))).toList
      rw [h4, hm, h3, take_append_len _ _ s.len.val
          (s.len.val + 64 * ((s.blocks.len.val + data.val.length) / 64)) hAl (by omega),
        Nat.add_sub_cancel_left, blocksOf_append (A := m.take s.len.val) (by omega),
        hashBlocks_append, ← hPl, blocksOf_take_full]

/-- C-FROM: `from(data)` is `new()` followed by one `update` with `data.as_ref()`. -/
theorem from_spec_of (hp : ProcessCorrect) {D : Type _} (inst : core.convert.AsRef D (Slice Std.U8))
    (data : D) (x : Slice Std.U8)
    (has : inst.as_ref data = ok x) (hdom : Sha1Spec.inDomain (bytesOf x)) :
    ∃ s, adapted.Sha1.from_adapted inst data = ok s ∧ Rep s (bytesOf x) := by
  obtain ⟨s0, hs0, hr0⟩ := new_rep
  obtain ⟨s, hs, hr⟩ := update_spec_of hp s0 [] x hr0 (by simpa using hdom)
  refine ⟨s, ?_, by simpa using hr⟩
  unfold adapted.Sha1.from_adapted
  rw [hs0, bind_ok, has, bind_ok, hs]

theorem Update.update_seq_aux (hp : ProcessCorrect) :
    ∀ (xs : List (Slice Std.U8)) (s : Sha1) (m : List Sha1Spec.Byte), Rep s m →
      Sha1Spec.inDomain (m ++ xs.flatMap bytesOf) →
      ∃ s', xs.foldlM (fun st x => adapted.Sha1.update_adapted st x) s = ok s' ∧
        Rep s' (m ++ xs.flatMap bytesOf)
  | [], s, m, hr, _ => ⟨s, rfl, by simpa using hr⟩
  | x :: xs, s, m, hr, hd => by
    have hd1 : Sha1Spec.inDomain (m ++ bytesOf x) := by
      unfold Sha1Spec.inDomain at hd ⊢
      simp only [List.length_append, List.flatMap_cons] at hd ⊢
      omega
    obtain ⟨s1, hs1, hr1⟩ := update_spec_of hp s m x hr hd1
    obtain ⟨s2, hs2, hr2⟩ := Update.update_seq_aux hp xs s1 (m ++ bytesOf x) hr1
      (by simpa [List.append_assoc] using hd)
    refine ⟨s2, ?_, by simpa [List.append_assoc] using hr2⟩
    rw [List.foldlM_cons, hs1, bind_tc_ok]
    exact hs2

/-- C-UPDATE-SEQ: updating a fresh hasher with `x₁ … xₙ` in order represents
    `x₁ ++ … ++ xₙ`. -/
theorem update_seq_spec_of (hp : ProcessCorrect) (xs : List (Slice Std.U8))
    (hdom : Sha1Spec.inDomain (xs.flatMap bytesOf)) :
    ∃ s0 s, Sha1.new = ok s0 ∧
      xs.foldlM (fun st x => adapted.Sha1.update_adapted st x) s0 = ok s ∧
      Rep s (xs.flatMap bytesOf) := by
  obtain ⟨s0, hs0, hr0⟩ := new_rep
  obtain ⟨s, hs, hr⟩ := Update.update_seq_aux hp xs s0 [] hr0 (by simpa using hdom)
  exact ⟨s0, s, hs0, hs, by simpa using hr⟩

end Sha1Proofs
