/-
  Finalization contract (C-DIGEST) for the adapted `Sha1::digest`
  (`adapted.Sha1.digest_adapted`): message padding and the final one or two
  block compressions, against the frozen FIPS 180-4 specification `Sha1Spec`.

  The compression obligation `ProcessCorrect` is taken as a hypothesis.
-/
import Sha1Proofs.Defs

open Aeneas Aeneas.Std Result
open sha1_smol Sha1Spec

namespace Sha1Proofs
namespace Digest

/-! ## Pure part: padding decomposition -/

/-- Number of zero bytes the code leaves between `0x80` and the length field
    for `bl` buffered bytes (`bl < 64`). -/
def zeroFill (bl : Nat) : Nat := if bl < 56 then 55 - bl else 119 - bl

/-- The 128-byte `last` buffer the code builds from the buffered tail and the
    64-bit length field `bits`: tail, `0x80`, zeros, length (at 56..64 if the
    tail is shorter than 56 bytes, else at 120..128), then zeros. -/
def codeLast (tail : List Sha1Spec.Byte) (bits : BitVec 64) : List Sha1Spec.Byte :=
  tail ++ [0x80#8] ++ List.replicate (zeroFill tail.length) 0#8 ++ u64ToBytesBE bits
    ++ List.replicate (if tail.length < 56 then 64 else 0) 0#8

/-- The final block(s) the code compresses: the first half of `codeLast`, and
    also the second half when the tail has at least 56 bytes. -/
def finalBlocks (tail : List Sha1Spec.Byte) (bits : BitVec 64) : List (List Sha1Spec.Byte) :=
  if tail.length < 56 then [(codeLast tail bits).take 64]
  else [(codeLast tail bits).take 64, (codeLast tail bits).drop 64]

theorem blocksOf_append (a b : List Sha1Spec.Byte) (ha : a.length % 64 = 0) :
    blocksOf (a ++ b) = blocksOf a ++ blocksOf b := by
  unfold blocksOf
  obtain ⟨q, hq⟩ : ∃ q, a.length = 64 * q := ⟨a.length / 64, by omega⟩
  have h1 : (a ++ b).length / 64 = q + b.length / 64 := by
    simp only [List.length_append, hq]; omega
  have h2 : a.length / 64 = q := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    simp only [List.mem_range] at hi
    rw [List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp only [List.length_drop]; omega)]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [show 64 * (q + i) = a.length + 64 * i by omega, List.drop_append]
    simp

theorem blocksOf_of_length_64 (T : List Sha1Spec.Byte) (h : T.length = 64) : blocksOf T = [T] := by
  unfold blocksOf
  rw [h]
  simp [List.take_of_length_le, h]

theorem blocksOf_of_length_128 (T : List Sha1Spec.Byte) (h : T.length = 128) :
    blocksOf T = [T.take 64, T.drop 64] := by
  unfold blocksOf
  rw [h]
  simp [List.range_succ, List.take_of_length_le, h]

/-- Padding decomposition: the padded message's blocks are the already
    compressed blocks followed by the one or two blocks built in `last`. -/
theorem blocksOf_pad {h : List Word} {len bufLen : Nat} {buf m : List Sha1Spec.Byte}
    (hA : Absorbed h len bufLen buf m) :
    blocksOf (pad m) = blocksOf (m.take len) ++
      finalBlocks (buf.take bufLen) (BitVec.ofNat 64 (8 * m.length)) := by
  obtain ⟨hbuf, hbl, hlen, hm, hdrop, -⟩ := hA
  have ht : (buf.take bufLen).length = bufLen := by simp [hbuf]; omega
  have hk : padZeroCount m.length = zeroFill bufLen := by
    unfold padZeroCount zeroFill; split <;> omega
  have hp : pad m = m.take len ++ (buf.take bufLen ++ [0x80#8] ++
      List.replicate (zeroFill bufLen) 0#8 ++ u64ToBytesBE (BitVec.ofNat 64 (8 * m.length))) := by
    unfold pad
    rw [hk, ← hdrop]
    simp only [List.append_assoc]
    rw [← List.append_assoc (List.take len m), List.take_append_drop]
  have htl : (m.take len).length = len := by simp; omega
  rw [hp, blocksOf_append _ _ (by omega)]
  congr 1
  unfold finalBlocks codeLast
  rw [ht]
  by_cases hb : bufLen < 56
  · simp only [hb, ↓reduceIte]
    rw [blocksOf_of_length_64]
    · congr 1
      exact (List.take_left' (by simp [ht, zeroFill, hb, u64ToBytesBE]; omega)).symm
    · simp [ht, zeroFill, hb, u64ToBytesBE]; omega
  · simp only [hb, ↓reduceIte, List.replicate_zero, List.append_nil]
    rw [blocksOf_of_length_128]
    simp [ht, zeroFill, hb, u64ToBytesBE]; omega

/-! ## Code part: the `last` buffer -/

theorem setSlice_mid {α : Type} (a b c b' : List α) (n : Nat) (hn : n = a.length)
    (h : b'.length = b.length) :
    (a ++ b ++ c).setSlice! n b' = a ++ b' ++ c := by
  subst hn
  simp only [List.setSlice!, List.append_assoc, List.length_append, h]
  have h1 : min b.length (a.length + (b.length + c.length) - a.length) = b.length := by omega
  rw [h1]
  simp [List.take_of_length_le, h, List.drop_append]

theorem set_mid {α : Type} (a c : List α) (y x : α) (n : Nat) (hn : n = a.length) :
    (a ++ y :: c).set n x = a ++ x :: c := by
  subst hn
  simp [List.set_append_right]

theorem byte_of_shift (x y : U64) (k : Nat) (hy : y.bv = x.bv >>> k) (n : Nat)
    (hx : x.val = n) (hn : n < 2^64) :
    (UScalar.cast .U8 y).bv = (BitVec.ofNat 64 n).extractLsb' k 8 := by
  have hxb : x.bv = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp [hx]; omega
  simp only [UScalar.cast_bv_eq, hy, hxb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]

theorem codeLast_length (tail : List Sha1Spec.Byte) (bits : BitVec 64) (h : tail.length < 64) :
    (codeLast tail bits).length = 128 := by
  unfold codeLast zeroFill
  by_cases hb : tail.length < 56 <;> simp [hb, u64ToBytesBE] <;> omega

/-- The code's `last` buffer (after the prefix copy, the `0x80` store and the
    length store at `p`), observed as bytes, is `codeLast`. -/
theorem last_buffer (blk E : List Std.U8) (n bl p : Nat) (bits : BitVec 64)
    (hn : n = 128) (hbl : bl < 64) (hblk : blk.length = 64)
    (hEl : E.length = 8) (hE : E.map (·.bv) = u64ToBytesBE bits)
    (hp : p = if bl < 56 then 56 else 120) :
    ((((List.replicate n (0#u8)).setSlice! 0 (List.slice 0 bl blk)).set bl 128#u8).setSlice! p E).map (·.bv)
      = codeLast ((blk.map (·.bv)).take bl) bits := by
  subst hn
  have hsl : List.slice 0 bl blk = blk.take bl := by simp [List.slice]
  rw [hsl]
  have htl : (blk.take bl).length = bl := by simp; omega
  have htl' : ((blk.map (·.bv)).take bl).length = bl := by simp; omega
  have r1 : List.replicate 128 (0#u8) =
      [] ++ List.replicate bl 0#u8 ++ (0#u8 :: List.replicate (127 - bl) 0#u8) := by
    rw [List.nil_append, ← List.replicate_succ, ← List.replicate_add]; congr 1; omega
  rw [r1, setSlice_mid _ _ _ _ 0 rfl (by simp [htl]), List.nil_append,
    set_mid _ _ _ _ bl htl.symm]
  unfold codeLast zeroFill
  rw [htl']
  by_cases hb : bl < 56
  · have r2 : List.replicate (127 - bl) (0#u8) =
        List.replicate (55 - bl) 0#u8 ++ List.replicate 8 0#u8 ++ List.replicate 64 0#u8 := by
      rw [← List.replicate_add, ← List.replicate_add]; congr 1; omega
    rw [r2, show blk.take bl ++ 128#u8 :: (List.replicate (55 - bl) 0#u8 ++ List.replicate 8 0#u8
        ++ List.replicate 64 0#u8) = (blk.take bl ++ 128#u8 :: List.replicate (55 - bl) 0#u8)
        ++ List.replicate 8 0#u8 ++ List.replicate 64 0#u8 by simp]
    rw [setSlice_mid _ _ _ _ p (by simp [htl, hp, hb]; omega) (by simp [hEl])]
    simp only [hb, ↓reduceIte, List.map_append, List.map_cons, List.map_replicate, hE, List.map_take,
      List.append_assoc, List.cons_append, List.nil_append]
    rfl
  · have r2 : List.replicate (127 - bl) (0#u8) =
        List.replicate (119 - bl) 0#u8 ++ List.replicate 8 0#u8 ++ [] := by
      rw [List.append_nil, ← List.replicate_add]; congr 1; omega
    rw [r2, show blk.take bl ++ 128#u8 :: (List.replicate (119 - bl) 0#u8 ++ List.replicate 8 0#u8
        ++ []) = (blk.take bl ++ 128#u8 :: List.replicate (119 - bl) 0#u8)
        ++ List.replicate 8 0#u8 ++ [] by simp]
    rw [setSlice_mid _ _ _ _ p (by simp [htl, hp, hb]; omega) (by simp [hEl])]
    simp only [hb, ↓reduceIte, List.map_append, List.map_cons, List.map_replicate, hE, List.map_take,
      List.append_assoc, List.cons_append, List.nil_append, List.replicate_zero,
      List.append_nil]
    rfl

/-! ## Helper specifications -/

theorem as_block_wp (input : Slice Std.U8) (h : input.length = 64) :
    adapted.as_block_adapted input ⦃ a => a.val = input.val ⦄ := by
  unfold adapted.as_block_adapted
  have hl : Slice.len input = 64#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, h]
  simp [massert, hl, core.array.TryFromSharedArraySlice.try_from, WP.spec_ok]

theorem process_wp (hp : ProcessCorrect) (st : Sha1State) (H : HashValue)
    (blk : Array Std.U8 64#usize) (h : stateWords st = H.toList) :
    adapted.Sha1State.process_adapted st blk
      ⦃ st' => stateWords st' = (compress H (blk.val.map (·.bv))).toList ⦄ := by
  obtain ⟨s', he, hs'⟩ := hp st H blk h
  rw [he]
  simpa [WP.spec_ok] using hs'

unseal Result in
theorem result_success {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ out => p out ⦄) : ∃ out, m = .ok out ∧ p out := by
  unfold Aeneas.Std.WP.spec at h
  exact h.induction (P := fun t _ => ∃ out, t = Result.ok out ∧ p out)
    (fun v _ hp => ⟨v, rfl, hp⟩)
    (fun _ _ _ hfalse => False.elim hfalse)

theorem digest_wp (hp : ProcessCorrect) (sh : Sha1) (m : List Sha1Spec.Byte)
    (hrep : Rep sh m) (hdom : Sha1Spec.inDomain m) :
    adapted.Sha1.digest_adapted sh ⦃ d => stateWords d.data = (Sha1Spec.sha1Words m).toList ⦄ := by
  have hpad := blocksOf_pad hrep
  obtain ⟨hbuf, hbl, hlen, hm, hdrop, hh⟩ := hrep
  unfold inDomain at hdom
  have hblk : sh.blocks.block.val.length = 64 := by simp
  have htail : ((sh.blocks.block.val.map (·.bv)).take sh.blocks.len.val).length
      = sh.blocks.len.val := by simp; omega
  unfold adapted.Sha1.digest_adapted
  step*
  all_goals try (simp only [Array.length_to_slice]; scalar_tac)
  all_goals
    have hblv : blocklen.val = sh.blocks.len.val := by rw [blocklen_post]; scalar_tac
    have hiv : i.val = sh.blocks.len.val := by rw [i_post]; scalar_tac
    have hbits : bits.val = 8 * m.length := by rw [bits_post, i1_post, hiv, hm]; ring
    have hE : [i3, i5, i7, i9, i11, i13, i15, i17].map (·.bv)
        = u64ToBytesBE (BitVec.ofNat 64 (8 * m.length)) := by
      simp only [List.map_cons, List.map_nil, u64ToBytesBE, i3_post, i5_post, i7_post, i9_post,
        i11_post, i13_post, i15_post, i17_post,
        byte_of_shift bits i2 56 i2_post1 _ hbits hdom,
        byte_of_shift bits i4 48 i4_post1 _ hbits hdom,
        byte_of_shift bits i6 40 i6_post1 _ hbits hdom,
        byte_of_shift bits i8 32 i8_post1 _ hbits hdom,
        byte_of_shift bits i10 24 i10_post1 _ hbits hdom,
        byte_of_shift bits i12 16 i12_post1 _ hbits hdom,
        byte_of_shift bits i14 8 i14_post1 _ hbits hdom,
        byte_of_shift bits i16 0 i16_post1 _ hbits hdom]
    have hL3 : (index_mut_back2 s5).val.map (·.bv) = codeLast
        ((sh.blocks.block.val.map (·.bv)).take sh.blocks.len.val)
        (BitVec.ofNat 64 (8 * m.length)) := by
      simp only [s3_post2, index_mut_back1_post, Array.set_val_eq, s_post2, s2_post, s1_post,
        Array.repeat_val, s5_post, s4_post, Array.val_to_slice, Array.make_val, hblv]
      exact last_buffer _ _ _ _ _ _ (by simp) hbl hblk (by simp) hE
        (by first | (simp [show sh.blocks.len.val < 56 by scalar_tac]) |
                    (simp [show ¬ sh.blocks.len.val < 56 by scalar_tac]))
    have hlen128 := codeLast_length ((sh.blocks.block.val.map (·.bv)).take sh.blocks.len.val)
      (BitVec.ofNat 64 (8 * m.length)) (by omega)
    have hA : s6.val.map (·.bv) = (codeLast
        ((sh.blocks.block.val.map (·.bv)).take sh.blocks.len.val)
        (BitVec.ofNat 64 (8 * m.length))).take 64 := by
      rw [s6_post, Array.val_to_slice, ← hL3]
      simp [List.slice, List.map_take]
    step with as_block_wp as ⟨a, ha⟩
    step with process_wp hp _ _ _ hh as ⟨st, hst⟩
  · -- one final block (`blocklen < 56`)
    have hb : sh.blocks.len.val < 56 := by scalar_tac
    rw [hst, sha1Words, hpad]
    simp only [finalBlocks, htail, hb, ↓reduceIte, hashBlocks, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ha, hA]
  · -- two final blocks (`blocklen ≥ 56`)
    have hb : ¬ sh.blocks.len.val < 56 := by scalar_tac
    step as ⟨s7, s7_post, s7_post1⟩
    step with as_block_wp as ⟨a1, ha1⟩
    step with process_wp hp _ _ _ hst as ⟨st2, hst2⟩
    have hB : s7.val.map (·.bv) = (codeLast
        ((sh.blocks.block.val.map (·.bv)).take sh.blocks.len.val)
        (BitVec.ofNat 64 (8 * m.length))).drop 64 := by
      simp only [s7_post, Array.val_to_slice, List.slice, List.map_take, List.map_drop, hL3]
      apply List.take_of_length_le
      rw [List.length_drop, hlen128]
    rw [hst2, sha1Words, hpad]
    simp only [finalBlocks, htail, hb, ↓reduceIte, hashBlocks, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ha, hA, ha1, hB]

end Digest

open Digest in
theorem digest_spec_of (hp : ProcessCorrect) (s : Sha1) (m : List Sha1Spec.Byte)
    (hrep : Rep s m) (hdom : Sha1Spec.inDomain m) :
    ∃ d, adapted.Sha1.digest_adapted s = ok d ∧ stateWords d.data = (Sha1Spec.sha1Words m).toList :=
  result_success (digest_wp hp s m hrep hdom)

end Sha1Proofs
