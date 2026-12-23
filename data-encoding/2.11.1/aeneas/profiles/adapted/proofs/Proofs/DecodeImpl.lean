/-
  Adapted profile: the decoder inverts the encoder (round trip), for any table pair
  `(symbols, values)` whose values table inverts the alphabet.
-/
import Proofs.EncodeImpl
import Proofs.DecodeMath
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- The writing loop of `decode_block_a`: output byte `j` is byte `ordN msb enc j` of `x`. -/
theorem decode_block_write_loop (bit : Std.Usize) (msb : Bool) (x : Std.U64)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (out0 : Slice Std.U8)
    (henc : out0.length ≤ encLen bit.val) :
    ∀ (r : core.ops.range.Range Std.Usize) (out : Slice Std.U8),
    r.end.val = out0.length → r.start.val ≤ r.end.val → out.length = out0.length →
    (∀ j < r.start.val, (out.val[j]!).val = x.val / 2 ^ (8 * ordN msb (encLen bit.val) j) % 256) →
    adapted.decode_block_a_loop0_loop0 r bit msb out x ⦃ res =>
      res.length = out0.length ∧
      ∀ j < out0.length, (res.val[j]!).val = x.val / 2 ^ (8 * ordN msb (encLen bit.val) j) % 256 ⦄ := by
  intro r out he hs hl hw
  have hsz := block_sizes bit.val hb1 hb2
  unfold adapted.decode_block_a_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Slice Std.U8) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end.val = out0.length ∧ p.1.start.val ≤ p.1.end.val ∧
      p.2.length = out0.length ∧
      ∀ j < p.1.start.val, (p.2.val[j]!).val = x.val / 2 ^ (8 * ordN msb (encLen bit.val) j) % 256)
  · rintro ⟨r', out'⟩ ⟨he', hs', hl', hw'⟩
    simp only at he' hs' hl' hw'
    unfold adapted.decode_block_a_loop0_loop0.body
    by_cases hlt : r'.start.val < r'.end.val
    · have hmax : r'.start.val < Usize.max := by scalar_tac
      step as ⟨o, r1, ho⟩
      simp only [hlt, ite_true] at ho
      obtain ⟨rfl, hr1⟩ := ho
      have hre : r1.end = r'.end := by assumption
      have hre' : r1.end.val = r'.end.val := by rw [hre]
      simp only
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have h3 : i3.val < 5 := by
        rw [hi3, hi2]; have := ordN_le msb (encLen bit.val) r'.start.val (by omega); omega
      have hmx : 40 ≤ Usize.max := by scalar_tac
      step as ⟨i4, hi4⟩
      have h4 : i4.val < 64 := by omega
      step as ⟨i5, hi5, _⟩
      have hval : (UScalar.cast UScalarTy.U8 (i5 &&& 255#u64)).val =
          x.val / 2 ^ (8 * ordN msb (encLen bit.val) r'.start.val) % 256 := by
        rw [UScalar.cast_val_eq, UScalar.val_and, hi5, hi4, hi3, hi2]
        have h255 : (255#u64 : Std.U64).val = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        simp only [UScalarTy.U8_numBits_eq]
        rw [Nat.mod_mod_of_dvd _ (by decide)]
        rfl
      simp only [lift, bind_ok]
      have hil : r'.start.val < out'.length := by omega
      step as ⟨s2, hs2⟩
      refine ⟨by omega, by omega, by rw [hs2]; simp [Slice.length] at hl' ⊢; exact hl', ?_, by omega⟩
      intro j hj
      rw [hs2]
      have hlt' : r'.start.val < out'.val.length := by simp only [Slice.length] at hil; omega
      by_cases hjr : j = r'.start.val
      · subst hjr
        rw [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlt']
        simp only [Option.getD_some]; exact hval
      · rw [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
          ← List.getElem!_eq_getElem?_getD]
        exact hw' j (by omega)
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho⟩
      simp only [hlt, ite_false] at ho
      obtain ⟨rfl, hr1⟩ := ho
      simp only [WP.spec_ok]
      exact ⟨hl', fun j hj => hw' j (by omega)⟩
  · exact ⟨he, hs, hl, hw⟩

/-- The digit-accumulation loop of `decode_block_a`, on digits that are all valid. -/
theorem decode_block_acc_loop (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (input output : Slice Std.U8) (ds : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hdl : ds.length = input.length) (hdd : input.length ≤ decLen bit.val)
    (hlt : ∀ x ∈ ds, x < 2 ^ bit.val)
    (hds : ∀ j (hj : j < input.val.length), (vt.val[(input.val[j]).val]!).val = ds[j]!)
    (henc : output.length ≤ encLen bit.val) :
    ∀ (r : core.ops.range.Range Std.Usize) (acc : Std.U64),
    r.end.val = input.length → r.start.val ≤ r.end.val →
    acc.val = accW msb bit.val (decLen bit.val) (ds.take r.start.val) →
    adapted.decode_block_a_loop0 r bit msb vt input output acc ⦃ res =>
      res.1 = core.result.Result.Ok () ∧ res.2.length = output.length ∧
      ∀ j < output.length, (res.2.val[j]!).val =
        accW msb bit.val (decLen bit.val) ds / 2 ^ (8 * ordN msb (encLen bit.val) j) % 256 ⦄ := by
  intro r acc he hs ha
  have hsz := block_sizes bit.val hb1 hb2
  have hdec8 : decLen bit.val ≤ 8 := by
    have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h, decLen_1, decLen_2, decLen_3, decLen_4,
      decLen_5, decLen_6]
  unfold adapted.decode_block_a_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Std.U64) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end.val = input.length ∧ p.1.start.val ≤ p.1.end.val ∧
      p.2.val = accW msb bit.val (decLen bit.val) (ds.take p.1.start.val))
  · rintro ⟨r', acc'⟩ ⟨he', hs', ha'⟩
    simp only at he' hs' ha'
    unfold adapted.decode_block_a_loop0.body
    by_cases hlt' : r'.start.val < r'.end.val
    · have hmax : r'.start.val < Usize.max := by scalar_tac
      step as ⟨o, r1, ho⟩
      simp only [hlt', ite_true] at ho
      obtain ⟨rfl, hr1⟩ := ho
      have hre : r1.end = r'.end := by assumption
      have hre' : r1.end.val = r'.end.val := by rw [hre]
      simp only
      have hil : r'.start.val < input.val.length := by simp only [Slice.length] at he'; omega
      step as ⟨y, hy⟩
      have hyb : y.val < 256 := by have := y.hBounds; simpa using this
      simp only [lift, bind_ok]
      have hcast : (UScalar.cast UScalarTy.Usize y).val = y.val := by
        simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by omega : y.val < 2 ^ 32))]
      have hidx : (UScalar.cast UScalarTy.Usize y).val < vt.length := by
        rw [hcast]; simp [Std.Array.length]; omega
      step as ⟨v, hv⟩
      have hdsl : r'.start.val < ds.length := by rw [hdl]; simp only [Slice.length] at hil ⊢; omega
      have hvv : v.val = ds[r'.start.val] := by
        have h0 := hds r'.start.val hil
        have e1 : ds[r'.start.val]! = ds[r'.start.val] := by
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hdsl]
        have hvl : y.val < vt.val.length := by
          have := hidx; rw [hcast] at this; simpa [Std.Array.length] using this
        have e2 : v = vt.val[y.val]! := by
          rw [hv]; simp [hcast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl]
        rw [← e1, ← h0, e2, hy]
      have hvlt : v.val < 2 ^ bit.val := by rw [hvv]; exact hlt _ (List.getElem_mem hdsl)
      step as ⟨t1, ht1, _⟩
      have ht1v : t1.val = 2 ^ bit.val := by
        have h64 : 2 ^ bit.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hb2
        have hu8 : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; simp
        rw [ht1, Nat.shiftLeft_eq, hu8]
        rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by simp at h64; omega)
      have hcmp : v < t1 := by
        have : v.val < t1.val := by rw [ht1v]; exact hvlt
        scalar_tac
      rw [if_pos hcmp]
      step as ⟨e, hen⟩
      step as ⟨o8, ho8⟩
      have ho8' : o8.val < 8 := by
        rw [ho8, hen]; have := ordN_le msb (decLen bit.val) r'.start.val (by omega); omega
      have hmx : 48 ≤ Usize.max := by scalar_tac
      have hm : bit.val * o8.val ≤ 48 := by
        have := Nat.mul_le_mul hb2 (show o8.val ≤ 8 by omega); omega
      step as ⟨s9, hs9⟩
      have hs9' : s9.val < 64 := by omega
      step as ⟨t, ht, _⟩
      refine ⟨by rw [hre']; exact he', by omega, ?_, by omega⟩
      have hob : ordN msb (decLen bit.val) r'.start.val < 8 := by rw [← hen, ← ho8]; omega
      have hbound : v.val * 2 ^ (bit.val * ordN msb (decLen bit.val) r'.start.val) < U64.size := by
        have h1 : 2 ^ (bit.val * ordN msb (decLen bit.val) r'.start.val) ≤ 2 ^ 48 :=
          Nat.pow_le_pow_right (by decide) (by have := hm; rw [ho8, hen] at this; exact this)
        have h2 : v.val * 2 ^ (bit.val * ordN msb (decLen bit.val) r'.start.val) ≤ 64 * 2 ^ 48 := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2
          exact Nat.mul_le_mul (by simp at this; omega) h1
        have : U64.size = 2 ^ 64 := by rw [U64.size_def, U64.numBits_def]; simp
        rw [this]; omega
      rw [UScalar.val_or, ha', ht, core.convert.num.FromU64U8.from_val_eq, hs9, ho8, hen, hr1,
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt hbound, hvv]
      exact accW_step msb bit.val (decLen bit.val) ds hlt r'.start.val hdsl (by omega)
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho⟩
      simp only [hlt', ite_false] at ho
      obtain ⟨rfl, hr1⟩ := ho
      simp only
      have hfin : r'.start.val = ds.length := by rw [hdl]; omega
      rw [hfin, List.take_length] at ha'
      apply WP.spec_bind (decode_block_write_loop bit msb acc' hb1 hb2 output henc
        { start := 0#usize, «end» := Slice.len output } output (by simp [Slice.len, Slice.length])
        (by simp) rfl (by simp))
      intro res hres
      obtain ⟨h1, h2⟩ := hres
      rw [ha'] at h2
      simp only [WP.spec_ok]
      exact ⟨trivial, h1, h2⟩
  · exact ⟨he, hs, ha⟩

/-- Block decoder inverts the block encoder. -/
theorem decode_block_spec (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (blk : List Nat) (hx : ∀ x ∈ blk, x < 256) (hk : blk.length ≤ encLen bit.val)
    (input output : Slice Std.U8) (hin : vals input = encodeBlock bit.val msb alpha blk)
    (ho : output.length = blk.length) :
    adapted.decode_block_a bit msb vt input output ⦃ res =>
      res.1 = core.result.Result.Ok () ∧ vals res.2 = blk ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hn := nsym_facts bit.val blk.length hb1 hb2 hk
  have hdA := decodeBlock_arith bit.val hb1 hb2 msb blk hx hk
  have hin' := hin
  rw [encodeBlock_arith bit.val hb1 hb2 msb alpha blk hx hk] at hin'
  have hil : input.length = ceilDiv (8 * blk.length) bit.val := by
    rw [← vals_length, hin']; simp
  have hmx : 64 ≤ Usize.max := by scalar_tac
  have holv : output.len.val = blk.length := by simp [Slice.len, Slice.length] at ho ⊢; exact ho
  unfold adapted.decode_block_a
  step*
  set A := accVal msb (encLen bit.val) blk
  set m := ceilDiv (8 * blk.length) bit.val
  have hdsl : (blockDigits bit.val msb A m).length = input.length := by
    simp [blockDigits, hil, m]
  apply WP.spec_mono (decode_block_acc_loop bit msb vt input output (blockDigits bit.val msb A m)
    hb1 hb2 hdsl (by rw [hil]; exact hn.2.1)
    (by intro x hx'; simp only [blockDigits, List.mem_map] at hx'; obtain ⟨j, _, rfl⟩ := hx'
        exact Nat.mod_lt _ (Nat.two_pow_pos _))
    (by
      intro j hj
      have hjm : j < m := by rw [← hil]; simpa [Slice.length] using hj
      have e1 : (input.val[j]).val = (vals input)[j]'(by rw [vals_length]; simpa [Slice.length] using hj) := by
        simp [vals]
      rw [e1]
      simp only [hin', List.getElem_map, List.getElem_range]
      have e2 : (blockDigits bit.val msb A m)[j]! = A / 2 ^ (bit.val * ordN msb (decLen bit.val) j) % 2 ^ bit.val := by
        simp [blockDigits, List.getElem!_eq_getElem?_getD, hjm]
      rw [e2]; exact hval _ (Nat.mod_lt _ (Nat.two_pow_pos _)))
    (by rw [ho]; exact hk)
    { start := 0#usize, «end» := Slice.len input } 0#u64 (by simp [Slice.len, Slice.length]) (by simp)
    (by simp [accW_nil]))
  intro res hres
  obtain ⟨h0, h1, h2⟩ := hres
  refine ⟨h0, ?_⟩
  rw [hdA.1] at h2
  apply List.ext_getElem
  · rw [vals_length, h1, ho]
  · intro j hj1 hj2
    have hj : j < output.length := by rw [vals_length] at hj1; omega
    have := h2 j hj
    have hjv : j < res.2.val.length := by rw [vals_length] at hj1; simpa [Slice.length] using hj1
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjv] at this
    simp only [Option.getD_some] at this
    simp only [vals, List.getElem_map]
    rw [this]; exact hdA.2 j (by omega)

theorem vals_chunk (x s : Slice Std.U8) (n i : Nat) (h : s.val = (x.val.drop (n * i)).take n) :
    vals s = ((vals x).drop (n * i)).take n := by
  unfold vals; rw [h]; simp [List.map_take, List.map_drop]

theorem map_err_ok_eq {T E F O : Type} (inst : core.ops.function.FnOnce O E F) (v : T) (c : O) :
    core.result.Result.map_err inst (core.result.Result.Ok v : core.result.Result T E) c =
      ok (core.result.Result.Ok v) := rfl

theorem branch_ok_eq {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok v : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Continue v) := rfl

/-- The block loop of `decode_mut_a` (including its final partial block) on unpadded
encoder output. -/
theorem decode_mut_loop (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none x)
    (e d n2 : Std.Usize) (he : e.val = encLen bit.val) (hd : d.val = decLen bit.val)
    (hn2 : n2.val = x.length / encLen bit.val) (ho : output.length = x.length) :
    ∀ (r : core.ops.range.Range Std.Usize) (out : Slice Std.U8),
    r.end = n2 → r.start.val ≤ r.end.val → out.length = output.length →
    (vals out).take (encLen bit.val * r.start.val) = x.take (encLen bit.val * r.start.val) →
    adapted.decode_mut_a_loop r bit msb vt input out e d n2 ⦃ res =>
      res.1 = core.result.Result.Ok () ∧ vals res.2 = x ⦄ := by
  intro r out hre hrs hol hpre
  have hsz := block_sizes bit.val hb1 hb2
  set n := n2.val with hn
  have hen : encLen bit.val * n ≤ x.length := by rw [hn2]; exact Nat.mul_div_le _ _
  have hr : x.length - encLen bit.val * n < encLen bit.val := by
    have := Nat.mod_lt x.length (show encLen bit.val > 0 by omega)
    rw [Nat.mod_eq_sub_mul_div] at this; rw [hn2]; exact this
  have hinl : input.length = encodedLenBase bit.val x.length := by
    rw [← vals_length, hin, encode_none_length bit.val hb1 hb2 msb alpha x hx]
  have hdn : decLen bit.val * n ≤ input.length := by
    have hsplit : 8 * x.length = 8 * (x.length - encLen bit.val * n) + bit.val * (decLen bit.val * n) := by
      rw [← Nat.mul_assoc, ← hsz.1, Nat.mul_assoc]; omega
    rw [hinl, encodedLenBase, hsplit, ceilDiv_add_mul _ _ _ hb1]; omega
  unfold adapted.decode_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Slice Std.U8) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end = n2 ∧ p.1.start.val ≤ p.1.end.val ∧ p.2.length = output.length ∧
      (vals p.2).take (encLen bit.val * p.1.start.val) = x.take (encLen bit.val * p.1.start.val))
  · rintro ⟨r', out'⟩ ⟨he', hs', hl', hp'⟩
    simp only at he' hs' hl' hp'
    unfold adapted.decode_mut_a_loop.body
    by_cases hlt : r'.start.val < r'.end.val
    · have hmax : r'.start.val < Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_true] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      have hre1 : r1.end = r'.end := by assumption
      simp only
      have hsn : r'.start.val + 1 ≤ n := by rw [he'] at hlt; omega
      have hxi : encLen bit.val * (r'.start.val + 1) ≤ x.length :=
        le_trans (Nat.mul_le_mul_left _ hsn) hen
      have hdi : decLen bit.val * (r'.start.val + 1) ≤ input.length :=
        le_trans (Nat.mul_le_mul_left _ hsn) hdn
      rw [Nat.mul_add, Nat.mul_one] at hxi hdi
      apply WP.spec_bind (chunk_a_spec input d r'.start (by rw [hd]; exact hdi)); intro sIn hsIn
      step with (chunk_mut_a_spec out' e r'.start (by rw [he, hl', ho]; exact hxi)) as ⟨sOut, back, hsl, hback⟩
      set blk := (x.drop (encLen bit.val * r'.start.val)).take (encLen bit.val) with hblk
      have hblkl : blk.length = encLen bit.val := by rw [hblk]; simp; omega
      have hvIn : vals sIn = encodeBlock bit.val msb alpha blk := by
        rw [vals_chunk input sIn _ _ hsIn, hin, hd, encode_none_drop bit.val hb1 hb2 msb alpha x hx _
          (by omega), encode_none_take_block bit.val hb1 hb2 msb alpha _
          (fun z hz => hx z (List.mem_of_mem_drop hz)) (by simp; omega)]
      have hdb := decode_block_spec bit msb vt alpha hb1 hb2 hval blk
        (fun z hz => hx z (List.mem_of_mem_drop (List.mem_of_mem_take hz))) (by omega) sIn sOut hvIn
        (by rw [hsl, he, hblkl])
      step with hdb as ⟨r2, s2, h2ok, hs2⟩
      rw [h2ok]
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      simp only [WP.spec_ok]
      have hs2l : (vals s2).length = encLen bit.val := by rw [hs2, hblkl]
      refine ⟨by rw [hre1]; exact he', by rw [hre1]; omega, ?_, ?_, by rw [hre1]; omega⟩
      · rw [hback]; simp [Slice.setSlice!, Slice.length]; simpa [Slice.length] using hl'
      · rw [hback, vals_setSlice, hr1, he]
        have key := take_setSlice (vals out') (vals s2) (encLen bit.val * r'.start.val)
          (by rw [hs2l, vals_length, hl', ho]; omega)
        rw [hs2l] at key
        rw [Nat.mul_add, Nat.mul_one, key, hp', hs2, ← List.take_add]
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_false] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      simp only
      have hsn : r'.start.val = n := by rw [he'] at hs' hlt; omega
      rw [hsn] at hp'
      have hmx : x.length ≤ Usize.max := by
        have : output.length ≤ Usize.max := by scalar_tac
        omega
      have hmx2 : input.length ≤ Usize.max := by scalar_tac
      step as ⟨i3, hi3⟩
      step as ⟨sIn, hsIn, hsInl⟩
      step as ⟨i4, hi4⟩
      step as ⟨sOut, back, hsOut, hsOutl, hback⟩
      set blk := x.drop (encLen bit.val * n) with hblk
      have hblkl : blk.length = x.length - encLen bit.val * n := by rw [hblk]; simp
      have hvIn : vals sIn = encodeBlock bit.val msb alpha blk := by
        unfold vals; rw [hsIn, hi3, hd, ← hn]
        have := encode_none_drop bit.val hb1 hb2 msb alpha x hx n hen
        rw [← encode_none_short bit.val hb1 hb2 msb alpha blk (by omega), hblk, ← this, ← hin]
        simp [vals, List.map_drop]
      have hdb := decode_block_spec bit msb vt alpha hb1 hb2 hval blk
        (fun z hz => hx z (List.mem_of_mem_drop hz)) (by omega) sIn sOut hvIn
        (by rw [hsOutl, hi4, he, ← hn, hl', ho, hblkl])
      step with hdb as ⟨r2, s2, h2ok, hs2⟩
      rw [h2ok]
      erw [map_err_ok_eq]
      rw [bind_ok]
      simp only [WP.spec_ok]
      refine ⟨trivial, ?_⟩
      have hs2l : (vals s2).length = x.length - encLen bit.val * n := by rw [hs2, hblkl]
      have hvb : vals (back s2) = (vals out').setSlice! (encLen bit.val * n) (vals s2) := by
        unfold vals; rw [hback]; simp [List.map_setSlice!]; rw [hi4, he, ← hn]
      rw [hvb, setSlice_full _ _ _ (by rw [hs2l, vals_length, hl', ho]; omega), hp', hs2]
      simp only [← hn, List.take_append_drop]
  · exact ⟨hre, hrs, hol, hpre⟩

theorem tail_ceil_lt (b r : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (hr : r < encLen b) :
    ceilDiv (8 * r) b < decLen b := by
  have hsz := block_sizes b hb1 hb2
  interval_cases b
  all_goals
    simp only [encLen_1, encLen_2, encLen_3, encLen_4, encLen_5, encLen_6] at hr
    interval_cases r <;> decide

/-- Unpadded decoding inverts unpadded encoding (`decode_mut_a`). -/
theorem decode_mut_a_spec (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256) (hxl : 8 * x.length + 8 ≤ Usize.max)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none x)
    (ho : output.length = x.length) :
    adapted.decode_mut_a bit msb vt input output ⦃ res =>
      res.1 = core.result.Result.Ok () ∧ vals res.2 = x ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hinl : input.length = encodedLenBase bit.val x.length := by
    rw [← vals_length, hin, encode_none_length bit.val hb1 hb2 msb alpha x hx]
  have holv : output.len.val = x.length := by simp [Slice.len, Slice.length] at ho ⊢; exact ho
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hl8 : 8 * output.len.val + 8 ≤ Usize.max := by rw [holv]; exact hxl
  unfold adapted.decode_mut_a
  step as ⟨i2, hi2⟩
  have hieq : input.len = i2 := by
    apply UScalar.eq_of_val_eq; rw [hi2, hilv, holv, hinl]; rfl
  simp only [hieq, massert, decide_true, ite_true, bind_ok]
  step as ⟨i3, i3_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨i6, i6_post⟩
  -- n2 = |input| / dec = |x| / enc
  set n := x.length / encLen bit.val
  have hr : x.length - encLen bit.val * n < encLen bit.val := by
    have := Nat.mod_lt x.length (show encLen bit.val > 0 by omega)
    rw [Nat.mod_eq_sub_mul_div] at this; exact this
  have hen : encLen bit.val * n ≤ x.length := Nat.mul_div_le _ _
  have hsplit : 8 * x.length = 8 * (x.length - encLen bit.val * n) + bit.val * (decLen bit.val * n) := by
    rw [← Nat.mul_assoc, ← hsz.1, Nat.mul_assoc]; omega
  have hil2 : input.length = ceilDiv (8 * (x.length - encLen bit.val * n)) bit.val + decLen bit.val * n := by
    rw [hinl, encodedLenBase, hsplit, ceilDiv_add_mul _ _ _ hb1]
  have htl := tail_ceil_lt bit.val _ hb1 hb2 hr
  have hdpos : 0 < decLen bit.val := by have := hsz.1; omega
  have hn2 : i6.val = x.length / encLen bit.val := by
    rw [i6_post, show i2.val = input.length by rw [← hieq, hilv], i4_post, hil2]
    rw [Nat.add_comm, Nat.mul_add_div hdpos, Nat.div_eq_of_lt htl, Nat.add_zero]
  apply WP.spec_mono (decode_mut_loop bit msb vt alpha hb1 hb2 hval x hx input output hin i3 i4 i6
    i3_post i4_post hn2 ho { start := 0#usize, «end» := i6 } output rfl (by simp) rfl (by simp))
  intro res hres; exact hres

set_option maxHeartbeats 400000 in
/-- The trailing-bit check accepts every unpadded encoder output. -/
theorem check_trail_a_spec (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256) (hxl : 8 * x.length + 8 ≤ Usize.max)
    (input : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none x) :
    adapted.check_trail_a bit msb ctb vt input ⦃ r => r = core.result.Result.Ok () ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  obtain ⟨hbits, hzb, hL, hr, hen⟩ := unpadded_bits bit.val hb1 hb2 x.length
  have hinl : input.length = encodedLenBase bit.val x.length := by
    rw [← vals_length, hin, encode_none_length bit.val hb1 hb2 msb alpha x hx]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hmx : bit.val * input.length ≤ Usize.max := by
    rw [hinl, hbits]; omega
  unfold adapted.check_trail_a
  step as ⟨q, hq⟩
  by_cases h8 : q = 0#usize
  · simp only [h8, ite_true, WP.spec_ok]
  · simp only [h8, ite_false]
    cases ctb
    · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    · simp only [ite_true]
      step as ⟨t1, ht1⟩
      step as ⟨tr, htr⟩
      set n := x.length / encLen bit.val
      set r := x.length - encLen bit.val * n
      set m := ceilDiv (8 * r) bit.val
      have htrv : tr.val = m * bit.val - 8 * r := by
        rw [htr, ht1, hilv, hinl, hbits]
        rw [show 8 * x.length + (m * bit.val - 8 * r) = (m * bit.val - 8 * r) + 8 * x.length by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      by_cases h0 : tr = 0#usize
      · simp only [h0, ite_true, WP.spec_ok]
      · simp only [h0, ite_false]
        have htr0 : 0 < tr.val := by
          rcases Nat.eq_zero_or_pos tr.val with h | h
          · exfalso; apply h0; apply UScalar.eq_of_val_eq; rw [h]; rfl
          · exact h
        have hr0 : 0 < r := by
          rcases Nat.eq_zero_or_pos r with h | h
          · exfalso
            have : m = 0 := by
              show ceilDiv (8 * r) bit.val = 0
              rw [h]; unfold ceilDiv; exact Nat.div_eq_of_lt (by omega)
            rw [htrv, this, h] at htr0; simp at htr0
          · exact h
        -- the last symbol and its value
        have hlast := encode_none_last bit.val hb1 hb2 msb alpha x hx hr0
        have hxb : ∀ y ∈ x.drop (encLen bit.val * n), y < 256 :=
          fun y hy => hx y (List.mem_of_mem_drop hy)
        have hbl : (x.drop (encLen bit.val * n)).length = r := by rw [List.length_drop]
        obtain ⟨hzb', hm1, hd⟩ := trail_digit bit.val hb1 hb2 msb _ hxb (by omega) (by omega)
        rw [hbl] at hzb' hm1 hd hlast
        set blk := x.drop (encLen bit.val * n) with hblk
        set d := accVal msb (encLen bit.val) blk / 2 ^ (bit.val * ordN msb (decLen bit.val) (m - 1)) %
          2 ^ bit.val with hdd
        have hdlt : d < 2 ^ bit.val := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hL1 : input.length - 1 < input.val.length := by
          have : 0 < input.length := by rw [hinl, hL]; omega
          simp only [Slice.length] at this ⊢; omega
        have hinv : (input.val[input.length - 1]).val = alpha.getD d 0 := by
          have h1 := hlast
          rw [← hinl, ← hin] at h1
          rw [List.getElem?_eq_getElem (by rw [vals_length]; simpa [Slice.length] using hL1)] at h1
          simpa [vals] using h1
        have hvd : (vt.val[(input.val[input.length - 1]).val]!).val = d := by
          rw [hinv]; exact hval d hdlt
        have htr8 : tr.val < 8 := by omega
        have hu8 : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; simp
        step as ⟨i4, hi4, _⟩
        have hi4v : i4.val = 2 ^ tr.val := by
          rw [hi4, hu8, Nat.shiftLeft_eq]
          rw [Nat.one_mul]
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) htr8) (by decide))
        have hi4p : 1 ≤ i4.val := by rw [hi4v]; exact Nat.one_le_two_pow
        step as ⟨i5, hi5⟩
        have hi5v : i5.val = 2 ^ tr.val - 1 := by rw [hi5, hi4v]
        have hilen : input.len.val = input.length := hilv
        -- mask value and the final test, by bit order
        have key : ∀ (mask : Std.U8), d &&& mask.val = 0 →
            (do
              let i7 := Slice.len input
              let i8 ← i7 - 1#usize
              let i9 ← Slice.index_usize input i8
              let i10 ← lift (UScalar.cast .Usize i9)
              let i11 ← Array.index_usize vt i10
              let i12 ← lift (i11 &&& mask)
              if i12 = 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err ()) :
              Result (core.result.Result Unit Unit)) ⦃ r => r = core.result.Result.Ok () ⦄ := by
          intro mask hmask
          have hlp : 1 ≤ (Slice.len input).val := by
            have : 0 < input.length := by rw [hinl, hL]; omega
            rw [hilen]; omega
          step as ⟨i8, hi8⟩
          have hi8' : i8.val = input.length - 1 := by rw [hi8, hilen]
          step as ⟨i9, hi9⟩
          have hi9v : i9.val = alpha.getD d 0 := by
            rw [hi9]; simp only [hi8']; exact hinv
          simp only [lift, bind_ok]
          have hcast : (UScalar.cast UScalarTy.Usize i9).val = i9.val := by
            have := i9.hBounds
            simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by simp at this; omega : i9.val < 2 ^ 32))]
          have hidx : (UScalar.cast UScalarTy.Usize i9).val < vt.length := by
            rw [hcast]; have := i9.hBounds; simp [Std.Array.length] at this ⊢; omega
          step as ⟨i11, hi11⟩
          have hi11v : i11.val = d := by
            have hvl : i9.val < vt.val.length := by
              have := hidx; rw [hcast] at this; simpa [Std.Array.length] using this
            have e : i11 = vt.val[i9.val]! := by
              rw [hi11]; simp [hcast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl]
            rw [e, hi9v]; exact hval d hdlt
          have hz : i11 &&& mask = 0#u8 := by
            apply UScalar.eq_of_val_eq; rw [UScalar.val_and, hi11v, hmask]; rfl
          simp only [hz, ite_true, WP.spec_ok]
        cases msb with
        | true =>
          simp only [ite_true, bind_ok]
          apply key i5
          rw [hi5v, htrv]
          exact and_mask_low d _ (by simpa using hd)
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          step as ⟨i7, hi7⟩
          have hi7' : i7.val = bit.val - tr.val := hi7
          have hi7l : i7.val < 8 := by omega
          step as ⟨i6, hi6, _⟩
          apply key i6
          have hm64 : (2 ^ tr.val - 1) <<< (bit.val - tr.val) < 256 := by
            rw [Nat.shiftLeft_eq]
            have h1 : (2 ^ tr.val - 1) * 2 ^ (bit.val - tr.val) < 2 ^ tr.val * 2 ^ (bit.val - tr.val) :=
              Nat.mul_lt_mul_of_pos_right (by have := Nat.one_le_two_pow (n := tr.val); omega)
                (Nat.two_pow_pos _)
            rw [← Nat.pow_add, show tr.val + (bit.val - tr.val) = bit.val by omega] at h1
            have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2
            simp at this; omega
          rw [hi6, hi5v, hi7', hu8, Nat.mod_eq_of_lt hm64]
          apply and_mask_high
          rw [htrv]; simpa using hd
/-- `decode_pad_len_a bit false` on an unpadded encoder output length. -/
theorem decode_base_len_ok (bit len : Std.Usize) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (x : Nat) (hlenx : len.val = encodedLenBase bit.val x) (hl : len.val ≤ Usize.max / 8) :
    adapted.decode_base_len_a bit len ⦃ r => ∃ o : Std.Usize, r = core.result.Result.Ok o ∧ o.val = x ⦄ := by
  obtain ⟨hbits, hzb, _, _, _⟩ := unpadded_bits bit.val hb1 hb2 x
  rw [← hlenx] at hbits
  have hmx : 8 * len.val ≤ Usize.max := by have := Nat.div_mul_le_self Usize.max 8; omega
  have hbl : bit.val * len.val ≤ Usize.max := by
    have := Nat.mul_le_mul_right len.val hb2; omega
  unfold adapted.decode_base_len_a adapted.decode_pad_len_a adapted.decode_wrap_len_a
  rw [if_neg (by decide)]
  step as ⟨p1, hp1⟩
  step as ⟨p2, hp2⟩
  have hp2v : p2.val < bit.val := by rw [hp2, hp1, hbits]; omega
  step as ⟨p3, hp3⟩
  have hp3v : p3.val = 0 := by rw [hp3]; exact Nat.div_eq_of_lt hp2v
  step as ⟨p4, hp4⟩
  step as ⟨p5, hp5⟩
  have hp4e : p4 = len := by apply UScalar.eq_of_val_eq; rw [hp4, hp3v]; simp
  rw [if_pos hp4e]
  simp only [WP.spec_ok]
  refine ⟨p5, rfl, ?_⟩
  rw [hp5, hp1, hbits]; omega

/-- Unpadded base decoder: Ok with the decoded length, output equals the data. -/
theorem decode_base_mut_a_spec (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none x)
    (ho : output.length = x.length) (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_base_mut_a bit msb ctb vt input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧ vals res.2 = x ⦄ := by
  obtain ⟨hbits, hzb, _, _, _⟩ := unpadded_bits bit.val hb1 hb2 x.length
  have hinl : input.length = encodedLenBase bit.val x.length := by
    rw [← vals_length, hin, encode_none_length bit.val hb1 hb2 msb alpha x hx]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hxl : 8 * x.length + 8 ≤ Usize.max := by
    have hU : 64 ≤ Usize.max := by scalar_tac
    have := Nat.div_mul_le_self Usize.max 8
    have h8 : 8 * x.length ≤ bit.val * input.length := by rw [hinl, hbits]; omega
    have h6 : bit.val * input.length ≤ 6 * input.length := Nat.mul_le_mul_right _ hb2
    by_cases h0 : x.length = 0
    · rw [h0]; omega
    · have h1 : 1 ≤ input.length := by
        rw [hinl, encodedLenBase]; unfold ceilDiv
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      omega
  unfold adapted.decode_base_mut_a
  step with (decode_base_len_ok bit input.len hb1 hb2 x.length (by rw [hilv]; exact hinl)
    (by rw [hilv]; exact hl)) as ⟨r, o, hr, ho'⟩
  subst hr
  simp only [adapted.ok_eq_a, bind_ok]
  have hoe : o = output.len := by apply UScalar.eq_of_val_eq; rw [ho', holv, ho]
  simp only [hoe, decide_true, massert, ite_true, bind_ok]
  step with (decode_mut_a_spec bit msb vt alpha hb1 hb2 hval x hx hxl input output hin ho)
    as ⟨r1, out1, h1, h2⟩
  rw [h1]
  erw [map_err_ok_eq]
  rw [bind_ok, branch_ok_eq, bind_ok]
  step with (check_trail_a_spec bit msb ctb vt alpha hb1 hb2 hval x hx hxl input hin) as ⟨r3, h3⟩
  rw [h3]
  erw [map_err_ok_eq]
  rw [bind_ok, branch_ok_eq, bind_ok]
  simp only [WP.spec_ok]
  refine ⟨⟨_, rfl, ?_⟩, h2⟩
  have := congrArg List.length h2
  rw [vals_length] at this
  simpa [Slice.len, Slice.length] using this


/-- Round trip through the public decoding chain without ignored characters and
without padding: `decode_wrap_mut_a` returns `Ok |x|` and the output is `x`. -/
theorem decode_wrap_mut_a_roundtrip_nopad (bit : Std.Usize) (msb ctb : Bool)
    (vt : Std.Array Std.U8 256#usize) (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hval : ∀ v < 2 ^ bit.val, (vt.val[alpha.getD v 0]!).val = v)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256)
    (input output : Slice Std.U8) (hin : vals input = encode bit.val msb alpha none x)
    (ho : output.length = x.length) (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_wrap_mut_a bit msb ctb vt false false input output ⦃ res =>
      (∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length) ∧ vals res.2 = x ⦄ := by
  unfold adapted.decode_wrap_mut_a adapted.decode_pad_mut_a
  simp only [Bool.false_eq_true, ite_false]
  exact decode_base_mut_a_spec bit msb ctb vt alpha hb1 hb2 hval x hx input output hin ho hl

end DataEncodingProofs
