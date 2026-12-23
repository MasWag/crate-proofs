import Proofs.ArrayBridge

open Aeneas Aeneas.Std Result
open unicode_ident

namespace UnicodeIdentModel

private theorem mask_bit (mask : U128) (i : Nat) :
    ((mask.val &&& (1 <<< i)) != 0) = mask.val.testBit i := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq]
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  constructor
  · intro h
    by_contra hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hj : i = j <;> simp_all
  · intro h hn
    have := congrArg (fun n => n.testBit i) hn
    simp [Nat.testBit_and, h] at this

private theorem byte_bit (byte : Nat) (i : Nat) :
    (((byte >>> i) &&& 1) != 0) = byte.testBit i := by
  have h : ((byte >>> i) &&& 1) ≠ 0 ↔ (byte >>> i).testBit 0 = true := by
    rw [Nat.and_one_is_mod, ← Nat.mod_two_eq_one_iff_testBit_zero]
    have := Nat.mod_lt (byte >>> i) (by decide : 0 < 2)
    omega
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne, h, Nat.testBit_shiftRight, Nat.add_zero]

private theorem pure_spec {α : Type} (x : α) : (lift x) ⦃ y => y = x ⦄ :=
  (WP.spec_ok x).mpr rfl

private theorem scalar_bne {ty : UScalarTy} (x y : UScalar ty) :
    (x != y) = (x.val != y.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  constructor
  · intro h hval
    exact h (UScalar.val_eq_imp _ _ hval)
  · intro h heq
    exact h (congrArg UScalar.val heq)

private theorem ascii (mask : U128) (ch : U32) (h : ch.val < 128) :
    (do
      let i ← lift (UScalar.cast .U128 ch)
      let j ← 1#u128 <<< i
      let k ← lift (mask &&& j)
      ok (k != 0#u128)) ⦃ out => out = mask.val.testBit ch.val ⦄ := by
  step with UScalar.cast_inBounds_spec as ⟨i, hi⟩
  step as ⟨j, hj, _⟩
  have hs : (1 : Nat) <<< ch.val < U128.size := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    rw [U128.size, U128.numBits]
    exact Nat.pow_lt_pow_right (by decide) h
  have hv : j.val = 1 <<< ch.val := by
    simpa [hi, Nat.mod_eq_of_lt hs] using hj
  step with pure_spec as ⟨k, hk⟩
  rw [hk, scalar_bne, UScalar.val_and, hv]
  change ((mask.val &&& ((1 : Nat) <<< ch.val)) != 0) = _
  exact mask_bit mask ch.val

private def getByte {n : Usize}
    (a : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n) (index : Usize) : Result U8 := do
  let row ← index / 64#usize
  let col ← index % 64#usize
  let _ ← a.index_usize row
  let b ← a.index_usize row
  b.index_usize col

private theorem getByte_steps {n : Usize}
    (a : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n) (index : Usize)
    (h : index.val < n.val * 64) :
    getByte a index ⦃ value => value.val =
      ((a.val[index.val / 64]'(by rw [Aeneas.Std.Array.property]; omega)).val[index.val % 64]'(by
        rw [Aeneas.Std.Array.property]; scalar_tac)).val ⦄ := by
  unfold getByte
  step as ⟨row, hr⟩
  step as ⟨col, hc⟩
  step as ⟨_, _⟩
  step as ⟨b, hb⟩
  step as ⟨v, hv⟩
  simp only [hv, hb, hr, hc]

private theorem getByte_spec {n : Usize}
    (a : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n) (size : Nat) (index : Usize)
    (hsize : size ≤ n.val * 64) (hindex : index.val < size) :
    getByte a index ⦃ value => value.val = (bytes a size)[index.val]! ⦄ := by
  rw [bytes_get a size index.val hsize hindex]
  exact getByte_steps a index (Nat.lt_of_lt_of_le hindex hsize)

private def lookupBody {n : Usize}
    (mask : U128) (trie : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n)
    (size fallback base : Usize) (ch : U32) : Result Bool := do
  if ch < 128#u32 then
    let i ← lift (UScalar.cast .U128 ch)
    let j ← 1#u128 <<< i
    let k ← lift (mask &&& j)
    ok (k != 0#u128)
  else
    let i ← lift (UScalar.cast .Usize ch)
    let byteIndex ← i / 8#usize
    let index ← byteIndex / tables.CHUNK
    let chunk ← if index < size then getByte trie index else getByte trie fallback
    let chunkUsize ← lift (UScalar.cast .Usize chunk)
    let chunkFull ← chunkUsize * tables.CHUNK
    let chunkHalf ← chunkFull / 2#usize
    let chunkBase ← base + chunkHalf
    let iAgain ← lift (UScalar.cast .Usize ch)
    let byteAgain ← iAgain / 8#usize
    let byteInChunk ← byteAgain % tables.CHUNK
    let offset ← chunkBase + byteInChunk
    let byte ← getByte tables.LEAF offset
    let rotate ← ch % 8#u32
    let bit ← byte >>> rotate
    let answer ← lift (bit &&& 1#u8)
    ok (answer != 0#u8)

private theorem lookupBody_spec {n : Usize}
    (mask : U128) (trie : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n)
    (size fallback base : Usize) (ch : U32) (hch : ch.val < 1114112)
    (hlayout : size.val ≤ n.val * 64) (hf : fallback.val = 17) (hfsize : 17 < size.val)
    (maxChunk : Nat)
    (htrie : ∀ j, j < size.val → (bytes trie size.val)[j]! ≤ maxChunk)
    (hbase : base.val + maxChunk * 32 + 63 < 8064) :
    lookupBody mask trie size fallback base ch ⦃ out =>
      out = lookup mask.val (bytes trie size.val) base.val ch.val  ⦄ := by
  have hchunk : tables.CHUNK.val = 64 := by unfold tables.CHUNK; rfl
  unfold lookupBody lookup
  split <;> rename_i ha
  · have h : ch.val < 128 := by scalar_tac
    rw [ite_eq_left h]
    exact ascii mask ch h
  · have h : ¬ ch.val < 128 := by scalar_tac
    rw [ite_eq_right h, bytes_size trie size.val hlayout]
    step with UScalar.cast_inBounds_spec as ⟨i, hi⟩
    step as ⟨byteIndex, hbyteIndex⟩
    step as ⟨index, hindex⟩
    have hindexValue : index.val = ch.val / 512 := by
      rw [hindex, hchunk, hbyteIndex, hi]
      omega
    let modelIndex := if ch.val / 512 < size.val then ch.val / 512 else 17
    have hmodelIndex : modelIndex < size.val := by
      unfold modelIndex
      split <;> omega
    have hselect :
        (if index < size then getByte trie index else getByte trie fallback) ⦃ chunk =>
          chunk.val = (bytes trie size.val)[modelIndex]! ⦄ := by
      unfold modelIndex
      split <;> rename_i hs
      · have hs' : ch.val / 512 < size.val := by scalar_tac
        rw [ite_eq_left hs', ← hindexValue]
        exact getByte_spec trie size.val index hlayout (by scalar_tac)
      · have hs' : ¬ ch.val / 512 < size.val := by scalar_tac
        rw [ite_eq_right hs', ← hf]
        exact getByte_spec trie size.val fallback hlayout (by omega)
    step with hselect as ⟨chunk, hc⟩
    have hbound := htrie modelIndex hmodelIndex
    rw [← hc] at hbound
    step with UScalar.cast_inBounds_spec as ⟨chunkUsize, hcu⟩
    step as ⟨chunkFull, hcf⟩
    step as ⟨chunkHalf, hchalf⟩
    step as ⟨chunkBase, hcb⟩
    step with UScalar.cast_inBounds_spec as ⟨iAgain, hiAgain⟩
    step as ⟨byteAgain, hbyteAgain⟩
    step as ⟨byteInChunk, hbic⟩
    step as ⟨offset, hoffset⟩
    have hoffsetExpr : offset.val = base.val + chunk.val * 32 + ch.val / 8 % 64 := by
      rw [hoffset, hcb, hchalf, hcf, hcu, hbic, hbyteAgain, hiAgain, hchunk]
      omega
    have hoffsetBound : offset.val < 8064 := by
      rw [hoffsetExpr]
      have := Nat.mod_lt (ch.val / 8) (by decide : 0 < 64)
      omega
    have hread := getByte_spec tables.LEAF 8064 offset (by decide) hoffsetBound
    step with hread as ⟨byte, hbyte⟩
    step as ⟨rotate, hrotate⟩
    step as ⟨bit, hbit, _⟩
    step with pure_spec as ⟨answer, hanswer⟩
    rw [hanswer, scalar_bne, UScalar.val_and, hbit, hrotate]
    change (((byte.val >>> (ch.val % 8)) &&& 1) != 0) = _
    rw [byte_bit, hbyte, hoffsetExpr, hc, leaf]

private theorem eq_ok_of_spec {α : Type} (r : Result α) (b : α)
    (h : r ⦃ v => v = b ⦄) : r = ok b := by
  cases r using Result.cases with
  | ret v => exact congrArg ok (WP.spec_ok v |>.mp h)
  | vis e k => exact (WP.spec_vis e k |>.mp h).elim
  | div => exact (WP.spec_div.mp h).elim

private theorem start_body (ch : U32) :
    is_xid_start_codepoint ch =
      lookupBody tables.ASCII_START tables.TRIE_START 511#usize tables.ZERO_START
        tables.LEAF_START ch := by
  simp only [is_xid_start_codepoint, lookupBody, getByte, Aeneas.Std.bind_assoc]

theorem start_lookup (ch : U32) (hch : ch.val < 1114112) :
    is_xid_start_codepoint ch = ok (xidStart ch.val) := by
  rw [start_body]
  apply eq_ok_of_spec
  have hbase : tables.LEAF_START.val = 0 := by unfold tables.LEAF_START; rfl
  have h := lookupBody_spec tables.ASCII_START tables.TRIE_START 511#usize tables.ZERO_START
    tables.LEAF_START ch hch (by decide) (by unfold tables.ZERO_START; rfl) (by decide)
    161 start_chunk_bound (by rw [hbase]; decide)
  have hsize : (511#usize).val = 511 := by decide
  simpa only [xidStart, startTrie, hbase, hsize] using h

private theorem continue_body (ch : U32) :
    is_xid_continue_codepoint ch =
      lookupBody tables.ASCII_CONTINUE tables.TRIE_CONTINUE 1793#usize tables.ZERO_CONTINUE
        tables.LEAF_CONTINUE ch := by
  simp only [is_xid_continue_codepoint, lookupBody, getByte, Aeneas.Std.bind_assoc]

theorem continue_lookup (ch : U32) (hch : ch.val < 1114112) :
    is_xid_continue_codepoint ch = ok (xidContinue ch.val) := by
  rw [continue_body]
  apply eq_ok_of_spec
  have hbase : tables.LEAF_CONTINUE.val = 3072 := by unfold tables.LEAF_CONTINUE; rfl
  have h := lookupBody_spec tables.ASCII_CONTINUE tables.TRIE_CONTINUE 1793#usize tables.ZERO_CONTINUE
    tables.LEAF_CONTINUE ch hch (by decide) (by unfold tables.ZERO_CONTINUE; rfl) (by decide)
    154 continue_chunk_bound (by rw [hbase]; decide)
  have hsize : (1793#usize).val = 1793 := by decide
  simpa only [xidContinue, continueTrie, hbase, hsize] using h

end UnicodeIdentModel
