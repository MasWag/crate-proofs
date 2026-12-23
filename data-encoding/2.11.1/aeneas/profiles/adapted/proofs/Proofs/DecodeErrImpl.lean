/-
  Adapted profile: the unpadded decoding chain (`decode_block_a`, `decode_mut_a`,
  `check_trail_a`, `decode_base_mut_a`) on arbitrary input of valid length, described
  through the digit list `digits vt input` (the values-table entry of every input byte).
-/
import Proofs.DecodeImpl
import Proofs.DecodeErrMath
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-- Values-table entry of a byte. -/
def vtf (vt : Std.Array Std.U8 256#usize) (c : Nat) : Nat := (vt.val[c]!).val

/-- Digits of a slice through a values table. -/
def digits (vt : Std.Array Std.U8 256#usize) (s : Slice Std.U8) : List Nat := (vals s).map (vtf vt)

/-- A digit is rejected by `decode_block_a` when it is not below `2^b`. -/
def badD (b d : Nat) : Bool := decide (2 ^ b ≤ d)

/-- Identity alphabet: digit `v` is written as `v`. -/
def idA (b : Nat) : List Nat := List.range (2 ^ b)

theorem idA_getD {b v : Nat} (h : v < 2 ^ b) : (idA b).getD v 0 = v := by
  simp [idA, List.getD_eq_getElem?_getD, h]

theorem list_getElem!_eq (l : List Nat) (i : Nat) (h : i < l.length) : l[i]! = l[i] := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem digits_length (vt : Std.Array Std.U8 256#usize) (s : Slice Std.U8) :
    (digits vt s).length = s.length := by simp [digits, vals_length]

theorem digits_getElem! (vt : Std.Array Std.U8 256#usize) (s : Slice Std.U8) (j : Nat)
    (hj : j < s.val.length) : (digits vt s)[j]! = (vt.val[(s.val[j]).val]!).val := by
  have : j < (digits vt s).length := by rw [digits_length]; simpa [Slice.length] using hj
  rw [list_getElem!_eq _ _ this]
  simp [digits, vals, vtf]

theorem accW_step' (msb : Bool) (w n : Nat) (l : List Nat) (i : Nat) (hi : i < l.length)
    (hx : ∀ k ≤ i, l[k]! < 2 ^ w) (hl : i + 1 ≤ n) :
    accW msb w n (l.take i) ||| l[i] * 2 ^ (w * ordN msb n i) = accW msb w n (l.take (i + 1)) := by
  have hx' : ∀ x ∈ l.take (i + 1), x < 2 ^ w := by
    intro x hx'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx'
    simp only [List.length_take] at hk
    have := hx k (by omega)
    rw [list_getElem!_eq _ _ (by omega)] at this
    simpa using this
  have := accW_step msb w n (l.take (i + 1)) hx' i (by simp; omega) (by simp; omega)
  simpa [List.take_take, List.getElem_take] using this

theorem findIdx_first (ds : List Nat) (b s : Nat) (hs : s < ds.length) (hbad : 2 ^ b ≤ ds[s])
    (hgood : ∀ i < s, ds[i]! < 2 ^ b) : ds.findIdx? (badD b) = some s := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hs, by simp [badD, hbad], ?_⟩
  intro k hk
  have := hgood k hk
  rw [list_getElem!_eq _ _ (by omega)] at this
  simp [badD]; omega

theorem findIdx_none (ds : List Nat) (b : Nat) (hgood : ∀ i < ds.length, ds[i]! < 2 ^ b) :
    ds.findIdx? (badD b) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
  have := hgood k hk
  rw [list_getElem!_eq _ _ hk] at this
  simp [badD]; omega

theorem findIdx_none_iff (ds : List Nat) (b : Nat) :
    ds.findIdx? (badD b) = none ↔ ∀ x ∈ ds, x < 2 ^ b := by
  rw [List.findIdx?_eq_none_iff]
  apply forall_congr'; intro x; apply imp_congr_right; intro _
  simp [badD]

theorem findIdx_some_lt (ds : List Nat) (b j : Nat) (h : ds.findIdx? (badD b) = some j) :
    j < ds.length ∧ 2 ^ b ≤ ds[j]! ∧ ∀ i < j, ds[i]! < 2 ^ b := by
  obtain ⟨hj, h1, h2⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨hj, ?_, ?_⟩
  · rw [list_getElem!_eq _ _ hj]; simpa [badD] using h1
  · intro i hi
    have := h2 i hi
    rw [list_getElem!_eq _ _ (by omega)]; simpa [badD] using this

/-- The digit-accumulation loop of `decode_block_a` on arbitrary digits: `Err j` at the first
digit `j` that is not below `2^b`, otherwise `Ok` and the block value's bytes. -/
theorem decode_block_acc_loop_gen (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (input output : Slice Std.U8) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hdd : input.length ≤ decLen bit.val) (henc : output.length ≤ encLen bit.val) :
    ∀ (r : core.ops.range.Range Std.Usize) (acc : Std.U64),
    r.end.val = input.length → r.start.val ≤ r.end.val →
    (∀ i < r.start.val, (digits vt input)[i]! < 2 ^ bit.val) →
    acc.val = accW msb bit.val (decLen bit.val) ((digits vt input).take r.start.val) →
    adapted.decode_block_a_loop0 r bit msb vt input output acc ⦃ res =>
      (∀ j, (digits vt input).findIdx? (badD bit.val) = some j →
        ∃ u : Std.Usize, res.1 = core.result.Result.Err u ∧ u.val = j) ∧
      ((digits vt input).findIdx? (badD bit.val) = none →
        res.1 = core.result.Result.Ok () ∧ res.2.length = output.length ∧
        ∀ j < output.length, (res.2.val[j]!).val =
          accW msb bit.val (decLen bit.val) (digits vt input) / 2 ^ (8 * ordN msb (encLen bit.val) j) % 256) ⦄ := by
  intro r acc he hs hg ha
  have hdl : (digits vt input).length = input.length := digits_length vt input
  have hsz := block_sizes bit.val hb1 hb2
  have hdec8 : decLen bit.val ≤ 8 := by
    have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h, decLen_1, decLen_2, decLen_3, decLen_4,
      decLen_5, decLen_6]
  unfold adapted.decode_block_a_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Std.U64) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end.val = input.length ∧ p.1.start.val ≤ p.1.end.val ∧
      (∀ i < p.1.start.val, (digits vt input)[i]! < 2 ^ bit.val) ∧
      p.2.val = accW msb bit.val (decLen bit.val) ((digits vt input).take p.1.start.val))
  · rintro ⟨r', acc'⟩ ⟨he', hs', hg', ha'⟩
    simp only at he' hs' hg' ha'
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
      have hdsl : r'.start.val < (digits vt input).length := by
        rw [hdl]; simp only [Slice.length] at hil ⊢; omega
      have hvv : v.val = (digits vt input)[r'.start.val]! := by
        have hvl : y.val < vt.val.length := by
          have := hidx; rw [hcast] at this; simpa [Std.Array.length] using this
        have e2 : v = vt.val[y.val]! := by
          rw [hv]; simp [hcast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl]
        rw [digits_getElem! vt input _ hil, e2, hy]
      step as ⟨t1, ht1, _⟩
      have ht1v : t1.val = 2 ^ bit.val := by
        have h64 : 2 ^ bit.val ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) hb2
        have hu8 : U8.size = 256 := by rw [U8.size_def, U8.numBits_def]; simp
        rw [ht1, Nat.shiftLeft_eq, hu8]
        rw [Nat.one_mul]; exact Nat.mod_eq_of_lt (by simp at h64; omega)
      by_cases hcmp : v < t1
      · rw [if_pos hcmp]
        have hvlt : v.val < 2 ^ bit.val := by
          have : v.val < t1.val := by scalar_tac
          omega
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
        have hgood' : ∀ k ≤ r'.start.val, (digits vt input)[k]! < 2 ^ bit.val := by
          intro k hk
          by_cases h : k < r'.start.val
          · exact hg' k h
          · have : k = r'.start.val := by omega
            subst this; rw [← hvv]; exact hvlt
        refine ⟨by rw [hre']; exact he', by omega, ?_, ?_, by omega⟩
        · intro i hi; exact hgood' i (by omega)
        · have hob : ordN msb (decLen bit.val) r'.start.val < 8 := by rw [← hen, ← ho8]; omega
          have hbound : v.val * 2 ^ (bit.val * ordN msb (decLen bit.val) r'.start.val) < U64.size := by
            have h1 : 2 ^ (bit.val * ordN msb (decLen bit.val) r'.start.val) ≤ 2 ^ 48 :=
              Nat.pow_le_pow_right (by decide) (by have := hm; rw [ho8, hen] at this; exact this)
            have h2 : v.val * 2 ^ (bit.val * ordN msb (decLen bit.val) r'.start.val) ≤ 64 * 2 ^ 48 := by
              have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2
              exact Nat.mul_le_mul (by simp at this; omega) h1
            have : U64.size = 2 ^ 64 := by rw [U64.size_def, U64.numBits_def]; simp
            rw [this]; omega
          have hvv' : v.val = (digits vt input)[r'.start.val] := by
            rw [hvv, list_getElem!_eq _ _ hdsl]
          rw [UScalar.val_or, ha', ht, core.convert.num.FromU64U8.from_val_eq, hs9, ho8, hen, hr1,
            Nat.shiftLeft_eq, Nat.mod_eq_of_lt hbound, hvv']
          exact accW_step' msb bit.val (decLen bit.val) _ r'.start.val hdsl hgood'
            (by rw [hdl] at hdsl; omega)
      · rw [if_neg hcmp]
        have hvge : 2 ^ bit.val ≤ v.val := by
          have : ¬ v.val < t1.val := fun h => hcmp (by scalar_tac)
          omega
        simp only [WP.spec_ok]
        have hfi : (digits vt input).findIdx? (badD bit.val) = some r'.start.val := by
          apply findIdx_first _ _ _ hdsl
          · rw [← list_getElem!_eq _ _ hdsl, ← hvv]; exact hvge
          · exact hg'
        refine ⟨?_, ?_⟩
        · intro j hj
          rw [hfi] at hj
          obtain rfl := Option.some.inj hj
          exact ⟨r'.start, rfl, rfl⟩
        · intro hn; rw [hfi] at hn; cases hn
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho⟩
      simp only [hlt', ite_false] at ho
      obtain ⟨rfl, hr1⟩ := ho
      simp only
      have hfin : r'.start.val = (digits vt input).length := by rw [hdl]; omega
      have hnone : (digits vt input).findIdx? (badD bit.val) = none :=
        findIdx_none _ _ (fun i hi => hg' i (by omega))
      rw [hfin, List.take_length] at ha'
      apply WP.spec_bind (decode_block_write_loop bit msb acc' hb1 hb2 output henc
        { start := 0#usize, «end» := Slice.len output } output (by simp [Slice.len, Slice.length])
        (by simp) rfl (by simp))
      intro res hres
      obtain ⟨h1, h2⟩ := hres
      rw [ha'] at h2
      simp only [WP.spec_ok]
      refine ⟨?_, fun _ => ⟨trivial, h1, h2⟩⟩
      intro j hj; rw [hnone] at hj; cases hj
  · exact ⟨he, hs, hg, ha⟩

/-! ## Block decoder on arbitrary digits -/

theorem decode_block_gen (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (input output : Slice Std.U8)
    (henc : output.length ≤ encLen bit.val)
    (hin : input.length = ceilDiv (8 * output.length) bit.val) :
    adapted.decode_block_a bit msb vt input output ⦃ res =>
      (∀ j, (digits vt input).findIdx? (badD bit.val) = some j →
        ∃ u : Std.Usize, res.1 = core.result.Result.Err u ∧ u.val = j) ∧
      ((digits vt input).findIdx? (badD bit.val) = none →
        res.1 = core.result.Result.Ok () ∧ res.2.length = output.length ∧
        ∀ j < output.length, (res.2.val[j]!).val =
          accW msb bit.val (decLen bit.val) (digits vt input) / 2 ^ (8 * ordN msb (encLen bit.val) j) % 256) ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hn := nsym_facts bit.val output.length hb1 hb2 henc
  have hmx : 64 ≤ Usize.max := by scalar_tac
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  unfold adapted.decode_block_a
  step*
  exact decode_block_acc_loop_gen bit msb vt input output hb1 hb2 (by rw [hin]; exact hn.2.1) henc
    _ _ (by simp [Slice.len, Slice.length]) (by simp) (by simp) (by simp [accW_nil])

theorem encodeBlock_idA_lt (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (blk : List Nat)
    (hx : ∀ x ∈ blk, x < 256) (hk : blk.length ≤ encLen b) :
    ∀ y ∈ encodeBlock b msb (idA b) blk, y < 2 ^ b := by
  rw [encodeBlock_arith b hb1 hb2 msb (idA b) blk hx hk]
  intro y hy
  simp only [List.mem_map, List.mem_range] at hy
  obtain ⟨j, _, rfl⟩ := hy
  rw [idA_getD (Nat.mod_lt _ (Nat.two_pow_pos _))]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- When the digits are the identity-alphabet encoding of `blk`, the block bytes are `blk`. -/
theorem block_bytes_eq (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (blk : List Nat)
    (hx : ∀ x ∈ blk, x < 256) (hk : blk.length ≤ encLen b)
    (ds : List Nat) (hds : ds = encodeBlock b msb (idA b) blk) (out : Slice Std.U8)
    (hol : out.length = blk.length)
    (hw : ∀ j < out.length, (out.val[j]!).val =
      accW msb b (decLen b) ds / 2 ^ (8 * ordN msb (encLen b) j) % 256) :
    vals out = blk := by
  have hdA := decodeBlock_arith b hb1 hb2 msb blk hx hk
  have hds' : ds = blockDigits b msb (accVal msb (encLen b) blk) (ceilDiv (8 * blk.length) b) := by
    rw [hds, encodeBlock_arith b hb1 hb2 msb (idA b) blk hx hk]
    unfold blockDigits; apply List.map_congr_left; intro j _
    exact idA_getD (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [hds', hdA.1] at hw
  apply List.ext_getElem
  · rw [vals_length, hol]
  · intro j hj1 hj2
    have hj : j < out.length := by rw [vals_length] at hj1; exact hj1
    have := hw j hj
    have hjv : j < out.val.length := by simpa [Slice.length] using hj
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjv] at this
    simp only [Option.getD_some] at this
    simp only [vals, List.getElem_map]
    rw [this]; exact hdA.2 j hj2

/-! ## Windows of the digit list -/

theorem de_take_setSlice_le {α : Type} (s s' : List α) (i k : Nat) (h : k ≤ i) :
    (s.setSlice! i s').take k = s.take k := by
  apply List.ext_getElem?; intro j
  rw [List.getElem?_take, List.getElem?_take]
  split
  · exact List.setSlice!_getElem?_prefix _ _ _ _ (by omega)
  · rfl

theorem getElem!_window (ds : List Nat) (a d k : Nat) (hk : k < d) :
    ((ds.drop a).take d)[k]! = ds[a + k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hk]

theorem getElem!_drop' (ds : List Nat) (a k : Nat) : (ds.drop a)[k]! = ds[a + k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop]

theorem findIdx_window (ds w : List Nat) (b a : Nat) (hw : ∀ k < w.length, w[k]! = ds[a + k]!)
    (hlen : a + w.length ≤ ds.length) (hgood : ∀ k < a, ds[k]! < 2 ^ b) (j : Nat)
    (hj : w.findIdx? (badD b) = some j) : ds.findIdx? (badD b) = some (a + j) := by
  obtain ⟨hj1, hj2, hj3⟩ := findIdx_some_lt w b j hj
  apply findIdx_first _ _ _ (by omega)
  · rw [← list_getElem!_eq _ _ (by omega), ← hw j hj1]; exact hj2
  · intro i hi
    by_cases h : i < a
    · exact hgood i h
    · have := hj3 (i - a) (by omega)
      rw [hw _ (by omega), show a + (i - a) = i by omega] at this; exact this

theorem good_window (ds w : List Nat) (b a : Nat) (hw : ∀ k < w.length, w[k]! = ds[a + k]!)
    (hgood : ∀ k < a, ds[k]! < 2 ^ b) (hn : w.findIdx? (badD b) = none) :
    ∀ k < a + w.length, ds[k]! < 2 ^ b := by
  rw [findIdx_none_iff] at hn
  intro k hk
  by_cases h : k < a
  · exact hgood k h
  · have hk' : k - a < w.length := by omega
    have := hn _ (List.getElem_mem hk')
    rw [← list_getElem!_eq _ _ hk', hw _ hk', show a + (k - a) = k by omega] at this; exact this

/-! ## Closures and `Result` combinators -/

theorem de_map_err_err_eq {T E F O : Type} (inst : core.ops.function.FnOnce O E F) (v : E) (c : O) :
    core.result.Result.map_err inst (core.result.Result.Err v : core.result.Result T E) c =
      (do let m ← inst.call_once c v; ok (core.result.Result.Err m)) := rfl

theorem de_branch_err_eq {T E : Type} (v : E) :
    core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Err v : core.result.Result T E) =
      ok (core.ops.control_flow.ControlFlow.Break (core.result.Result.Err v)) := rfl

theorem de_from_residual_err_eq {T E : Type} (v : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T
      (core.convert.FromSame E) (core.result.Result.Err v) = ok (core.result.Result.Err v) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem dm_closure_spec (d i u : Std.Usize) (h : d.val * i.val + u.val ≤ Usize.max) :
    adapted.decode_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once (d, i) u
      ⦃ r => r.val = d.val * i.val + u.val ⦄ := by
  unfold adapted.decode_mut_a.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
  step*

theorem dm_closure1_spec (d i u : Std.Usize) (h : d.val * i.val + u.val ≤ Usize.max) :
    adapted.decode_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once (d, i) u
      ⦃ r => r.val = d.val * i.val + u.val ⦄ := by
  unfold adapted.decode_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
  step*

/-! ## Length arithmetic -/

theorem enc_le_out (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (L m : Nat) (h : decLen b * m ≤ L) :
    encLen b * m ≤ L * b / 8 := by
  have hs := (block_sizes b hb1 hb2).1
  rw [Nat.le_div_iff_mul_le (by decide)]
  have h1 := Nat.mul_le_mul_right b h
  have e1 : encLen b * m * 8 = decLen b * m * b := by
    rw [Nat.mul_comm (encLen b * m) 8, ← Nat.mul_assoc, hs]; ring
  omega

theorem tail_len (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (L : Nat) :
    L - decLen b * (L / decLen b) < decLen b ∧
    L * b / 8 - encLen b * (L / decLen b) = (L - decLen b * (L / decLen b)) * b / 8 ∧
    (L - decLen b * (L / decLen b)) * b % 8 = L * b % 8 ∧
    decLen b * (L / decLen b) ≤ L := by
  have hs := (block_sizes b hb1 hb2).1
  have hd : 0 < decLen b := by interval_cases b <;> decide
  have hle : decLen b * (L / decLen b) ≤ L := Nat.mul_div_le _ _
  have hlt : L - decLen b * (L / decLen b) < decLen b := by
    have := Nat.mod_lt L hd; rw [Nat.mod_eq_sub_mul_div] at this; exact this
  generalize L / decLen b = n at *
  generalize hr : L - decLen b * n = r at *
  have hL : L = r + decLen b * n := by omega
  have hLb : L * b = r * b + 8 * (encLen b * n) := by
    have : decLen b * n * b = 8 * (encLen b * n) := by rw [← Nat.mul_assoc, hs]; ring
    rw [hL, Nat.add_mul, this]
  refine ⟨hlt, ?_, ?_, hle⟩
  · rw [hLb, Nat.add_mul_div_left _ _ (by decide)]; omega
  · rw [hLb, Nat.add_mul_mod_self_left]

theorem tail_block_len (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (r : Nat) (hr : r < decLen b)
    (hv : r * b % 8 < b) : r * b / 8 ≤ encLen b ∧ r = ceilDiv (8 * (r * b / 8)) b := by
  have hs := (block_sizes b hb1 hb2).1
  refine ⟨?_, (ceil_valid b r hb1 hv).symm⟩
  have : r * b ≤ decLen b * b := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
  rw [Nat.mul_comm (decLen b) b, ← hs] at this; omega

/-- Identity-alphabet blocks of an encoding. -/
theorem enc_blocks (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (x : List Nat)
    (hx : ∀ y ∈ x, y < 256) (D : List Nat) (hD : encode b msb (idA b) none x = D) (i : Nat)
    (hi : encLen b * (i + 1) ≤ x.length) :
    (D.drop (decLen b * i)).take (decLen b) =
      encodeBlock b msb (idA b) ((x.drop (encLen b * i)).take (encLen b)) := by
  rw [Nat.mul_succ] at hi
  rw [← hD, encode_none_drop b hb1 hb2 msb _ x hx i (by omega),
    encode_none_take_block b hb1 hb2 msb _ _ (fun z hz => hx z (List.mem_of_mem_drop hz))
      (by simp; omega)]

/-! ## The block loop of `decode_mut_a` on arbitrary digits -/

/-- Postcondition of the decoding loop. `K` full blocks are known to be the identity-alphabet
encodings of the blocks of `x`; their output is `x`'s prefix. -/
def mutPost (b : Nat) (msb : Bool) (ds : List Nat) (K n2 : Nat) (x : List Nat) (outLen : Nat)
    (res : core.result.Result Unit Std.Usize × Slice Std.U8) : Prop :=
  (∀ j, ds.findIdx? (badD b) = some j →
    ∃ u : Std.Usize, res.1 = core.result.Result.Err u ∧ u.val = j ∧
      (vals res.2).take (encLen b * K) = x.take (encLen b * K)) ∧
  (ds.findIdx? (badD b) = none →
    res.1 = core.result.Result.Ok () ∧ (vals res.2).take (encLen b * K) = x.take (encLen b * K) ∧
    (K = n2 → x.length = outLen →
      ds.drop (decLen b * K) = encodeBlock b msb (idA b) (x.drop (encLen b * K)) → vals res.2 = x))

theorem decode_mut_loop_gen (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (input output : Slice Std.U8) (hval : input.length * bit.val % 8 < bit.val)
    (ho : output.length = input.length * bit.val / 8)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256) (K : Nat)
    (e d n2 : Std.Usize) (he : e.val = encLen bit.val) (hd : d.val = decLen bit.val)
    (hn2 : n2.val = input.length / decLen bit.val) (hK : K ≤ n2.val)
    (hxK : encLen bit.val * K ≤ x.length)
    (hblk : ∀ i < K, ((digits vt input).drop (decLen bit.val * i)).take (decLen bit.val) =
        encodeBlock bit.val msb (idA bit.val) ((x.drop (encLen bit.val * i)).take (encLen bit.val))) :
    ∀ (r : core.ops.range.Range Std.Usize) (out : Slice Std.U8),
    r.end = n2 → r.start.val ≤ r.end.val → out.length = output.length →
    (∀ i < decLen bit.val * r.start.val, (digits vt input)[i]! < 2 ^ bit.val) →
    (vals out).take (encLen bit.val * min r.start.val K) = x.take (encLen bit.val * min r.start.val K) →
    adapted.decode_mut_a_loop r bit msb vt input out e d n2 ⦃ res =>
      mutPost bit.val msb (digits vt input) K n2.val x output.length res ⦄ := by
  intro r out hre hrs hol hg hpre
  have hsz := block_sizes bit.val hb1 hb2
  have hdl : (digits vt input).length = input.length := digits_length vt input
  have hdn : decLen bit.val * n2.val ≤ input.length := by rw [hn2]; exact Nat.mul_div_le _ _
  unfold adapted.decode_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Slice Std.U8) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end = n2 ∧ p.1.start.val ≤ p.1.end.val ∧ p.2.length = output.length ∧
      (∀ i < decLen bit.val * p.1.start.val, (digits vt input)[i]! < 2 ^ bit.val) ∧
      (vals p.2).take (encLen bit.val * min p.1.start.val K) =
        x.take (encLen bit.val * min p.1.start.val K))
  · rintro ⟨r', out'⟩ ⟨he', hs', hl', hg', hp'⟩
    simp only at he' hs' hl' hg' hp'
    unfold adapted.decode_mut_a_loop.body
    by_cases hlt : r'.start.val < r'.end.val
    · have hmax : r'.start.val < Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_true] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      have hre1 : r1.end = r'.end := by assumption
      simp only
      have hsn : r'.start.val + 1 ≤ n2.val := by rw [he'] at hlt; omega
      have hdi : decLen bit.val * (r'.start.val + 1) ≤ input.length :=
        le_trans (Nat.mul_le_mul_left _ hsn) hdn
      have hei : encLen bit.val * (r'.start.val + 1) ≤ output.length := by
        rw [ho]; exact enc_le_out bit.val hb1 hb2 _ _ hdi
      rw [Nat.mul_add, Nat.mul_one] at hdi hei
      apply WP.spec_bind (chunk_a_spec input d r'.start (by rw [hd]; exact hdi)); intro sIn hsIn
      step with (chunk_mut_a_spec out' e r'.start (by rw [he, hl']; exact hei)) as ⟨sOut, back, hsl, hback⟩
      have hdsIn : digits vt sIn = ((digits vt input).drop (decLen bit.val * r'.start.val)).take
          (decLen bit.val) := by
        unfold digits; rw [vals_chunk input sIn _ _ hsIn, hd]; simp [List.map_take, List.map_drop]
      have hsInl : sIn.length = decLen bit.val := by
        rw [← digits_length vt, hdsIn]; simp; omega
      step with (decode_block_gen bit msb vt hb1 hb2 sIn sOut (by rw [hsl, he])
        (by rw [hsInl, hsl, he, hsz.1, ceilDiv_mul _ _ hb1])) as ⟨r2, s2, hsome, hnone⟩
      have hwin : ∀ k < (digits vt sIn).length, (digits vt sIn)[k]! =
          (digits vt input)[decLen bit.val * r'.start.val + k]! := by
        intro k hk; rw [hdsIn]; apply getElem!_window; rw [digits_length, hsInl] at hk; exact hk
      have hwlen : decLen bit.val * r'.start.val + (digits vt sIn).length ≤ (digits vt input).length := by
        rw [digits_length, hdl, hsInl]; omega
      have hvb : ∀ s2' : Slice Std.U8, vals (back s2') =
          (vals out').setSlice! (encLen bit.val * r'.start.val) (vals s2') := by
        intro s2'; rw [hback, vals_setSlice, he]
      cases hfb : (digits vt sIn).findIdx? (badD bit.val) with
      | some j' =>
        obtain ⟨u, hu, huv⟩ := hsome j' hfb
        have hglob := findIdx_window _ _ _ _ hwin hwlen hg' j' hfb
        have hiK : K ≤ r'.start.val := by
          by_contra hlt2
          have hb := hblk r'.start.val (by omega)
          rw [← hdsIn] at hb
          have hj := (findIdx_some_lt _ _ _ hfb)
          have hjl := hj.1
          have hmem : (digits vt sIn)[j'] ∈ encodeBlock bit.val msb (idA bit.val)
              ((x.drop (encLen bit.val * r'.start.val)).take (encLen bit.val)) := by
            rw [← hb]; exact List.getElem_mem hjl
          have := encodeBlock_idA_lt bit.val hb1 hb2 msb _
            (fun z hz => hx z (List.mem_of_mem_drop (List.mem_of_mem_take hz))) (by simp) _ hmem
          have h2 := hj.2.1
          rw [list_getElem!_eq _ _ hjl] at h2
          omega
        have hjl := (findIdx_some_lt _ _ _ hfb).1
        rw [digits_length, hsInl] at hjl
        have hu8 : d.val * r'.start.val + u.val ≤ Usize.max := by
          have hil : input.length ≤ Usize.max := by scalar_tac
          rw [hd]; omega
        rw [hu]
        erw [de_map_err_err_eq]
        simp only [bind_assoc_eq, bind_ok]
        step with (dm_closure_spec d r'.start u hu8) as ⟨m, hm⟩
        rw [de_branch_err_eq, bind_ok]
        simp only
        rw [de_from_residual_err_eq, bind_ok]
        simp only [WP.spec_ok]
        refine ⟨?_, ?_⟩
        · intro j hj; rw [hglob] at hj; obtain rfl := Option.some.inj hj
          refine ⟨m, rfl, by rw [hm, hd, huv], ?_⟩
          rw [hvb, de_take_setSlice_le _ _ _ _ (Nat.mul_le_mul_left _ hiK)]
          rw [show min r'.start.val K = K by omega] at hp'; exact hp'
        · intro hn; rw [hglob] at hn; cases hn
      | none =>
        obtain ⟨hok, hs2l, hs2w⟩ := hnone hfb
        rw [hok]
        erw [map_err_ok_eq]
        rw [bind_ok, branch_ok_eq, bind_ok]
        simp only [WP.spec_ok]
        refine ⟨by rw [hre1]; exact he', by rw [hre1]; omega, ?_, ?_, ?_, by rw [hre1]; omega⟩
        · rw [← vals_length, hvb, List.length_setSlice!, vals_length, hl']
        · intro k hk
          rw [hr1, Nat.mul_add, Nat.mul_one] at hk
          exact good_window _ _ _ _ hwin hg' hfb k (by rw [digits_length, hsInl]; omega)
        · rw [hvb, hr1]
          by_cases hiK : r'.start.val < K
          · rw [show min (r'.start.val + 1) K = r'.start.val + 1 by omega]
            rw [show min r'.start.val K = r'.start.val by omega] at hp'
            have hb := hblk r'.start.val hiK
            rw [← hdsIn] at hb
            have hxi : encLen bit.val * (r'.start.val + 1) ≤ x.length :=
              le_trans (Nat.mul_le_mul_left _ (by omega)) hxK
            rw [Nat.mul_add, Nat.mul_one] at hxi
            have hblkl : ((x.drop (encLen bit.val * r'.start.val)).take (encLen bit.val)).length =
                encLen bit.val := by simp; omega
            have hs2 := block_bytes_eq bit.val hb1 hb2 msb _
              (fun z hz => hx z (List.mem_of_mem_drop (List.mem_of_mem_take hz))) (by rw [hblkl]) _ hb s2
              (by rw [hs2l, hsl, he, hblkl]) (by rw [hs2l]; exact hs2w)
            have hs2l' : (vals s2).length = encLen bit.val := by rw [hs2, hblkl]
            have key := take_setSlice (vals out') (vals s2) (encLen bit.val * r'.start.val)
              (by rw [hs2l', vals_length, hl']; omega)
            rw [hs2l'] at key
            rw [Nat.mul_add, Nat.mul_one, key, hp', hs2, ← List.take_add]
          · rw [show min (r'.start.val + 1) K = K by omega]
            rw [show min r'.start.val K = K by omega] at hp'
            rw [de_take_setSlice_le _ _ _ _ (Nat.mul_le_mul_left _ (by omega))]; exact hp'
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_false] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      simp only
      have hsn : r'.start.val = n2.val := by rw [he'] at hs' hlt; omega
      rw [hsn] at hp' hg'
      rw [show min n2.val K = K from Nat.min_eq_right hK] at hp'
      obtain ⟨tl1, tl2, tl3, tl4⟩ := tail_len bit.val hb1 hb2 input.length
      rw [← hn2] at tl1 tl2 tl3 tl4
      have hen : encLen bit.val * n2.val ≤ output.length := by
        rw [ho]; exact enc_le_out bit.val hb1 hb2 _ _ hdn
      have hmx2 : input.length ≤ Usize.max := by scalar_tac
      have hmx3 : d.val * n2.val ≤ Usize.max := by rw [hd]; omega
      have hmx4 : e.val * n2.val ≤ Usize.max := by
        have : output.length ≤ Usize.max := by scalar_tac
        rw [he]; omega
      step as ⟨i3, hi3⟩
      step as ⟨sIn, hsIn, hsInl⟩
      step as ⟨i4, hi4⟩
      step as ⟨sOut, back, hsOut, hsOutl, hback⟩
      have hdsIn : digits vt sIn = (digits vt input).drop (decLen bit.val * n2.val) := by
        unfold digits vals; rw [hsIn, hi3, hd]; simp [List.map_drop]
      have hsInl' : sIn.length = input.length - decLen bit.val * n2.val := by rw [hsInl, hi3, hd]
      have hsOutl' : sOut.length = output.length - encLen bit.val * n2.val := by
        rw [hsOutl, hi4, he, hl']
      have htb := tail_block_len bit.val hb1 hb2 (input.length - decLen bit.val * n2.val) tl1
        (by rw [tl3]; exact hval)
      step with (decode_block_gen bit msb vt hb1 hb2 sIn sOut
        (by rw [hsOutl', ho, tl2]; exact htb.1) (by rw [hsInl', hsOutl', ho, tl2]; exact htb.2))
        as ⟨r2, s2, hsome, hnone⟩
      have hwin : ∀ k < (digits vt sIn).length, (digits vt sIn)[k]! =
          (digits vt input)[decLen bit.val * n2.val + k]! := by
        intro k _; rw [hdsIn]; exact getElem!_drop' _ _ _
      have hwlen : decLen bit.val * n2.val + (digits vt sIn).length ≤ (digits vt input).length := by
        rw [digits_length, hdl, hsInl']; omega
      have hvb : ∀ s2' : Slice Std.U8, vals (back s2') =
          (vals out').setSlice! (encLen bit.val * n2.val) (vals s2') := by
        intro s2'; unfold vals; rw [hback]; simp [List.map_setSlice!, hi4, he]
      cases hfb : (digits vt sIn).findIdx? (badD bit.val) with
      | some j' =>
        obtain ⟨u, hu, huv⟩ := hsome j' hfb
        have hglob := findIdx_window _ _ _ _ hwin hwlen hg' j' hfb
        have hjl := (findIdx_some_lt _ _ _ hfb).1
        rw [digits_length, hsInl'] at hjl
        have hu8 : d.val * n2.val + u.val ≤ Usize.max := by rw [hd]; omega
        rw [hu]
        erw [de_map_err_err_eq]
        simp only [bind_assoc_eq, bind_ok]
        step with (dm_closure1_spec d n2 u hu8) as ⟨m, hm⟩
        try simp only [WP.spec_ok]
        refine ⟨?_, ?_⟩
        · intro j hj; rw [hglob] at hj; obtain rfl := Option.some.inj hj
          refine ⟨m, rfl, by rw [hm, hd, huv], ?_⟩
          rw [hvb, de_take_setSlice_le _ _ _ _ (Nat.mul_le_mul_left _ hK)]; exact hp'
        · intro hn; rw [hglob] at hn; cases hn
      | none =>
        obtain ⟨hok, hs2l, hs2w⟩ := hnone hfb
        have hall := good_window _ _ _ _ hwin hg' hfb
        have hnone' : (digits vt input).findIdx? (badD bit.val) = none :=
          findIdx_none _ _ (fun k hk => hall k (by rw [digits_length, hsInl']; rw [hdl] at hk; omega))
        rw [hok]
        erw [map_err_ok_eq]
        rw [bind_ok]
        simp only [WP.spec_ok]
        refine ⟨fun j hj => (by rw [hnone'] at hj; cases hj), fun _ => ⟨rfl, ?_, ?_⟩⟩
        · rw [hvb, de_take_setSlice_le _ _ _ _ (Nat.mul_le_mul_left _ hK)]; exact hp'
        · intro hKn hxl hdrop
          subst hKn
          have hxd : (x.drop (encLen bit.val * n2.val)).length = sOut.length := by
            rw [List.length_drop, hxl, hsOutl']
          have hs2 := block_bytes_eq bit.val hb1 hb2 msb _ (fun z hz => hx z (List.mem_of_mem_drop hz))
            (by rw [hxd, hsOutl', ho, tl2]; exact htb.1) (digits vt sIn) (by rw [hdsIn]; exact hdrop) s2
            (by rw [hs2l, hxd]) (by rw [hs2l]; exact hs2w)
          rw [hvb, setSlice_full _ _ _ (by rw [hs2, vals_length, hl', hxd, hsOutl']; omega), hp', hs2,
            List.take_append_drop]
  · exact ⟨hre, hrs, hol, hg, hpre⟩

/-! ## `decode_mut_a` and `check_trail_a` on arbitrary digits -/

theorem decode_mut_a_gen (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (input output : Slice Std.U8) (hval : input.length * bit.val % 8 < bit.val)
    (ho : output.length = input.length * bit.val / 8) (hl : input.length ≤ Usize.max / 8)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256) (K : Nat)
    (hK : K ≤ input.length / decLen bit.val) (hxK : encLen bit.val * K ≤ x.length)
    (hblk : ∀ i < K, ((digits vt input).drop (decLen bit.val * i)).take (decLen bit.val) =
        encodeBlock bit.val msb (idA bit.val) ((x.drop (encLen bit.val * i)).take (encLen bit.val))) :
    adapted.decode_mut_a bit msb vt input output ⦃ res =>
      mutPost bit.val msb (digits vt input) K (input.length / decLen bit.val) x output.length res ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hU : 64 ≤ Usize.max := by scalar_tac
  have h8 : 8 * output.len.val + 8 ≤ Usize.max := by
    rw [holv, ho]
    have h1 : input.length * bit.val ≤ input.length * 6 := Nat.mul_le_mul_left _ hb2
    have h2 := Nat.div_mul_le_self (input.length * bit.val) 8
    have h3 := Nat.div_mul_le_self Usize.max 8
    omega
  unfold adapted.decode_mut_a
  step as ⟨i2, hi2⟩
  have hieq : input.len = i2 := by
    apply UScalar.eq_of_val_eq; rw [hi2, hilv, holv, ho, ceil_valid _ _ hb1 hval]
  simp only [hieq, massert, decide_true, ite_true, bind_ok]
  step as ⟨i3, i3_post⟩
  step as ⟨i4, i4_post⟩
  step as ⟨i6, i6_post⟩
  have hn2 : i6.val = input.length / decLen bit.val := by
    rw [i6_post, show i2.val = input.length by rw [← hieq, hilv], i4_post]
  have := decode_mut_loop_gen bit msb vt hb1 hb2 input output hval ho x hx K i3 i4 i6 i3_post i4_post
    hn2 (by rw [hn2]; exact hK) hxK hblk { start := 0#usize, «end» := i6 } output rfl (by simp) rfl
    (by simp) (by simp)
  rw [hn2] at this
  exact this

theorem and_shift_mask (v r s : Nat) : v &&& ((2 ^ r - 1) <<< s) = (v / 2 ^ s % 2 ^ r) <<< s := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : s ≤ i
  · have : i - s + s = i := by omega
    simp [h, this, Bool.and_comm]
  · simp [h]

theorem and_shift_mask_zero (v r s : Nat) :
    v &&& ((2 ^ r - 1) <<< s) = 0 ↔ v / 2 ^ s % 2 ^ r = 0 := by
  rw [and_shift_mask, Nat.shiftLeft_eq_zero_iff]

set_option maxHeartbeats 800000 in
/-- The trailing-bit check on arbitrary digits (all below `2^b`): `Err` exactly when the
check is enabled and a trailing bit is set. -/
theorem check_trail_a_gen (bit : Std.Usize) (msb ctb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (input : Slice Std.U8)
    (hval : input.length * bit.val % 8 < bit.val) (hl : input.length ≤ Usize.max / 8)
    (hgood : ∀ v ∈ digits vt input, v < 2 ^ bit.val) :
    adapted.check_trail_a bit msb ctb vt input ⦃ r => r =
      if ctb && (trailD bit.val msb (digits vt input)).any id then core.result.Result.Err ()
      else core.result.Result.Ok () ⦄ := by
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hdl := digits_length vt input
  have hU : 64 ≤ Usize.max := by scalar_tac
  have hmx : bit.val * input.length ≤ Usize.max := by
    have := Nat.div_mul_le_self Usize.max 8
    have : bit.val * input.length ≤ 6 * input.length := Nat.mul_le_mul_right _ hb2
    omega
  have hnil : input.length * bit.val % 8 = 0 → (trailD bit.val msb (digits vt input)).any id = false := by
    intro h0
    have : trailD bit.val msb (digits vt input) = [] := by
      unfold trailD; apply List.drop_eq_nil_of_le; rw [bitsD_length, hdl]
      have := Nat.div_add_mod (input.length * bit.val) 8; omega
    rw [this]; rfl
  unfold adapted.check_trail_a
  step as ⟨q, hq⟩
  by_cases h8 : q = 0#usize
  · simp only [h8, ite_true, WP.spec_ok]
    have h80 : 8 % bit.val = 0 := by
      have : q.val = 0 := by rw [h8]; rfl
      rw [← this, hq]
    rw [hnil (trail_zero_of_dvd _ _ h80 hval)]; simp
  · simp only [h8, ite_false]
    cases ctb
    · simp only [Bool.false_eq_true, ite_false, WP.spec_ok, Bool.false_and]
    · simp only [ite_true]
      step as ⟨t1, ht1⟩
      step as ⟨tr, htr⟩
      have htrv : tr.val = input.length * bit.val % 8 := by rw [htr, ht1, hilv, Nat.mul_comm]
      by_cases h0 : tr = 0#usize
      · simp only [h0, ite_true, WP.spec_ok]
        rw [hnil (by rw [← htrv, h0]; rfl)]; simp
      · simp only [h0, ite_false]
        have htr0 : 0 < tr.val := by
          rcases Nat.eq_zero_or_pos tr.val with h | h
          · exfalso; apply h0; apply UScalar.eq_of_val_eq; rw [h]; rfl
          · exact h
        have hL0 : 0 < input.length := by
          rcases Nat.eq_zero_or_pos input.length with h | h
          · rw [htrv, h] at htr0; simp at htr0
          · exact h
        have htrb : tr.val < bit.val := by rw [htrv]; exact hval
        -- the last digit
        have hlast : input.length - 1 < (digits vt input).length := by rw [hdl]; omega
        set v := (digits vt input)[input.length - 1]! with hvdef
        have hvlt : v < 2 ^ bit.val := by
          rw [hvdef, list_getElem!_eq _ _ hlast]; exact hgood _ (List.getElem_mem _)
        have hdecomp : digits vt input = (digits vt input).take (input.length - 1) ++ [v] := by
          rw [hvdef, list_getElem!_eq _ _ hlast]
          conv_lhs => rw [← List.take_append_drop (input.length - 1) (digits vt input)]
          congr 1
          rw [List.drop_eq_getElem_cons hlast, List.drop_eq_nil_of_le (by rw [hdl]; omega)]
        have hinitl : ((digits vt input).take (input.length - 1)).length + 1 = input.length := by
          rw [List.length_take, hdl]; omega
        have hany : (trailD bit.val msb (digits vt input)).any id = false ↔
            (if msb then v % 2 ^ tr.val = 0 else v / 2 ^ (bit.val - tr.val) % 2 ^ tr.val = 0) := by
          rw [hdecomp, trailD_any_snoc bit.val msb _ v (by rw [hinitl]; exact hval), hinitl, ← htrv]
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
        have key : ∀ (mask : Std.U8),
            (do
              let i7 := Slice.len input
              let i8 ← i7 - 1#usize
              let i9 ← Slice.index_usize input i8
              let i10 ← lift (UScalar.cast .Usize i9)
              let i11 ← Array.index_usize vt i10
              let i12 ← lift (i11 &&& mask)
              if i12 = 0#u8 then ok (core.result.Result.Ok ()) else ok (core.result.Result.Err ()) :
              Result (core.result.Result Unit Unit)) ⦃ r =>
              r = if v &&& mask.val = 0 then core.result.Result.Ok () else core.result.Result.Err () ⦄ := by
          intro mask
          have hlp : 1 ≤ (Slice.len input).val := by rw [hilv]; omega
          step as ⟨i8, hi8⟩
          have hi8' : i8.val = input.length - 1 := by rw [hi8, hilv]
          have hil8 : i8.val < input.val.length := by rw [hi8']; simp [Slice.length] at hL0 ⊢; omega
          step as ⟨i9, hi9⟩
          simp only [lift, bind_ok]
          have hcast : (UScalar.cast UScalarTy.Usize i9).val = i9.val := by
            have := i9.hBounds
            simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (lt_numBits (by simp at this; omega : i9.val < 2 ^ 32))]
          have hidx : (UScalar.cast UScalarTy.Usize i9).val < vt.length := by
            rw [hcast]; have := i9.hBounds; simp [Std.Array.length] at this ⊢; omega
          step as ⟨i11, hi11⟩
          have hi11v : i11.val = v := by
            have hvl : i9.val < vt.val.length := by
              have := hidx; rw [hcast] at this; simpa [Std.Array.length] using this
            have e : i11 = vt.val[i9.val]! := by
              rw [hi11]; simp [hcast, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hvl]
            rw [e, hvdef, digits_getElem! vt input _ (by rw [← hi8']; exact hil8)]
            simp [hi9, hi8']
          by_cases hz : i11 &&& mask = 0#u8
          · simp only [hz, ite_true, WP.spec_ok]
            have : v &&& mask.val = 0 := by
              rw [← hi11v, ← UScalar.val_and, hz]; rfl
            simp [this]
          · simp only [hz, ite_false, WP.spec_ok]
            have : v &&& mask.val ≠ 0 := fun h =>
              hz (UScalar.eq_of_val_eq (by rw [UScalar.val_and, hi11v, h]; rfl))
            simp [this]
        cases msb with
        | true =>
          simp only [ite_true, bind_ok]
          apply WP.spec_mono (key i5); intro r hr; rw [hr]
          have hm : v &&& i5.val = v % 2 ^ tr.val := by rw [hi5v]; exact Nat.and_two_pow_sub_one_eq_mod _ _
          simp only [ite_true] at hany
          rw [hm]
          by_cases hc : v % 2 ^ tr.val = 0
          · have : (trailD bit.val true (digits vt input)).any id = false := hany.mpr hc
            simp [hc, this]
          · have : (trailD bit.val true (digits vt input)).any id = true := by
              cases h : (trailD bit.val true (digits vt input)).any id
              · exact absurd (hany.mp h) hc
              · rfl
            simp [hc, this]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          step as ⟨i7, hi7⟩
          have hi7' : i7.val = bit.val - tr.val := hi7
          have hi7l : i7.val < 8 := by omega
          step as ⟨i6, hi6, _⟩
          apply WP.spec_mono (key i6); intro r hr; rw [hr]
          have hm64 : (2 ^ tr.val - 1) <<< (bit.val - tr.val) < 256 := by
            rw [Nat.shiftLeft_eq]
            have h1 : (2 ^ tr.val - 1) * 2 ^ (bit.val - tr.val) < 2 ^ tr.val * 2 ^ (bit.val - tr.val) :=
              Nat.mul_lt_mul_of_pos_right (by have := Nat.one_le_two_pow (n := tr.val); omega)
                (Nat.two_pow_pos _)
            rw [← Nat.pow_add, show tr.val + (bit.val - tr.val) = bit.val by omega] at h1
            have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2
            simp at this; omega
          have hi6v : i6.val = (2 ^ tr.val - 1) <<< (bit.val - tr.val) := by
            rw [hi6, hi5v, hi7', hu8, Nat.mod_eq_of_lt hm64]
          simp only [Bool.false_eq_true, ite_false] at hany
          rw [hi6v]
          by_cases hc : v / 2 ^ (bit.val - tr.val) % 2 ^ tr.val = 0
          · have : (trailD bit.val false (digits vt input)).any id = false := hany.mpr hc
            simp [(and_shift_mask_zero _ _ _).mpr hc, this]
          · have : (trailD bit.val false (digits vt input)).any id = true := by
              cases h : (trailD bit.val false (digits vt input)).any id
              · exact absurd (hany.mp h) hc
              · rfl
            have hne : ¬ (v &&& ((2 ^ tr.val - 1) <<< (bit.val - tr.val)) = 0) :=
              fun h => hc ((and_shift_mask_zero _ _ _).mp h)
            simp [hne, this]

/-! ## `decode_base_mut_a` on arbitrary input -/

theorem base_fail_spec (bit u : Std.Usize) (kind : DecodeKind) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) :
    adapted.decode_base_mut_a.closure.Insts.CoreOpsFunctionFnPairUsizeDecodeKindDecodePartial.call bit
      (u, kind) ⦃ p => p.read.val = u.val / decLen bit.val * decLen bit.val ∧
        p.written.val = u.val / decLen bit.val * encLen bit.val ∧ p.error.position = u ∧
        p.error.kind = kind ⦄ := by
  have hed : encLen bit.val ≤ decLen bit.val ∧ 1 ≤ decLen bit.val := by
    have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by omega
    rcases this with h | h | h | h | h | h <;> rw [h] <;> decide
  have hu1 : u.val / decLen bit.val * decLen bit.val ≤ u.val := Nat.div_mul_le_self _ _
  have hu2 : u.val / decLen bit.val * encLen bit.val ≤ u.val :=
    le_trans (Nat.mul_le_mul_left _ hed.1) hu1
  have hum : u.val ≤ Usize.max := by scalar_tac
  unfold adapted.decode_base_mut_a.closure.Insts.CoreOpsFunctionFnPairUsizeDecodeKindDecodePartial.call
  step as ⟨i, hi⟩
  have hi0 : i.val ≠ 0 := by rw [hi]; omega
  step as ⟨i1, hi1⟩
  have hm1 : i1.val * i.val ≤ Usize.max := by rw [hi1, hi]; omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  have hm2 : i3.val * i4.val ≤ Usize.max := by rw [hi3, hi4, hi]; omega
  step as ⟨i5, hi5⟩
  all_goals (try refine ⟨?_, ?_, rfl, rfl⟩)
  all_goals (simp only [hi2, hi1, hi, hi5, hi3, hi4, and_self])

theorem base_fail1_spec (bit u : Std.Usize) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) :
    adapted.decode_base_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
      bit u ⦃ p => p.read.val = u.val / decLen bit.val * decLen bit.val ∧
        p.written.val = u.val / decLen bit.val * encLen bit.val ∧ p.error.position = u ∧
        p.error.kind = DecodeKind.Symbol ⦄ := by
  unfold adapted.decode_base_mut_a.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeDecodePartial.call_once
  exact base_fail_spec bit u DecodeKind.Symbol hb1 hb2

theorem base_fail2_spec (bit : Std.Usize) (input : Slice Std.U8) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (h0 : 0 < input.length) :
    adapted.decode_base_mut_a.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleDecodePartial.call_once
      (bit, input) () ⦃ p => p.read.val = (input.length - 1) / decLen bit.val * decLen bit.val ∧
        p.written.val = (input.length - 1) / decLen bit.val * encLen bit.val ∧
        p.error.position.val = input.length - 1 ∧ p.error.kind = DecodeKind.Trailing ⦄ := by
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  unfold adapted.decode_base_mut_a.closure_2.Insts.CoreOpsFunctionFnOnceTupleTupleDecodePartial.call_once
  simp only
  have : 1 ≤ (Slice.len input).val := by rw [hilv]; omega
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = input.length - 1 := by rw [hi1, hilv]
  apply WP.spec_mono (base_fail_spec bit i1 DecodeKind.Trailing hb1 hb2)
  rintro p ⟨h1, h2, h3, h4⟩
  rw [hi1'] at h1 h2
  exact ⟨h1, h2, by rw [h3, hi1'], h4⟩

/-- The first `K` full blocks of a digit list without bad digits are the identity-alphabet
encodings of the blocks of their decoded bytes. -/
theorem prefix_setup (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (ds : List Nat) (K : Nat)
    (hK : decLen b * K ≤ ds.length) (hg : ∀ k < decLen b * K, ds[k]! < 2 ^ b) :
    (∀ y ∈ bytesD b msb (ds.take (decLen b * K)), y < 256) ∧
    (bytesD b msb (ds.take (decLen b * K))).length = encLen b * K ∧
    ∀ i < K, (ds.drop (decLen b * i)).take (decLen b) =
      encodeBlock b msb (idA b) (((bytesD b msb (ds.take (decLen b * K))).drop (encLen b * i)).take
        (encLen b)) := by
  have hs := (block_sizes b hb1 hb2).1
  have hprel : (ds.take (decLen b * K)).length = decLen b * K := by simp; omega
  have hpreg : ∀ v ∈ ds.take (decLen b * K), v < 2 ^ b := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    rw [hprel] at hk
    have := hg k hk
    rw [list_getElem!_eq _ _ (by omega)] at this
    simpa using this
  obtain ⟨htf, hz⟩ := trailD_full b hb1 hb2 msb _ K hprel
  obtain ⟨henc, hxl, hxb⟩ := bytesD_encode b hb1 hb2 msb _ hpreg (by rw [hz]; omega)
    (by rw [htf]; rfl) (idA b)
  have henc' : encode b msb (idA b) none (bytesD b msb (ds.take (decLen b * K))) =
      ds.take (decLen b * K) := by
    rw [henc]; conv_rhs => rw [← List.map_id (ds.take (decLen b * K))]
    apply List.map_congr_left; intro v hv; exact idA_getD (hpreg v hv)
  have hxlen : (bytesD b msb (ds.take (decLen b * K))).length = encLen b * K := by
    rw [hxl, hprel]
    have : decLen b * K * b = 8 * (encLen b * K) := by
      rw [← Nat.mul_assoc, hs]; ring
    rw [this]; simp
  refine ⟨hxb, hxlen, ?_⟩
  intro i hi
  rw [← enc_blocks b hb1 hb2 msb _ hxb _ henc' i (by rw [hxlen]; exact Nat.mul_le_mul_left _ hi)]
  rw [List.drop_take, List.take_take]
  have : decLen b * (i + 1) ≤ decLen b * K := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this
  congr 1; omega

/-- A digit list without bad digits whose trailing bits are zero is the identity-alphabet
encoding of its bytes, block by block. -/
theorem full_setup (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (ds : List Nat)
    (hall : ∀ v ∈ ds, v < 2 ^ b) (hval : ds.length * b % 8 < b)
    (hany : (trailD b msb ds).any id = false) :
    (∀ y ∈ bytesD b msb ds, y < 256) ∧ (bytesD b msb ds).length = ds.length * b / 8 ∧
    (∀ i < ds.length / decLen b, (ds.drop (decLen b * i)).take (decLen b) =
      encodeBlock b msb (idA b) (((bytesD b msb ds).drop (encLen b * i)).take (encLen b))) ∧
    ds.drop (decLen b * (ds.length / decLen b)) =
      encodeBlock b msb (idA b) ((bytesD b msb ds).drop (encLen b * (ds.length / decLen b))) := by
  obtain ⟨henc, hxl, hxb⟩ := bytesD_encode b hb1 hb2 msb ds hall hval hany (idA b)
  have henc' : encode b msb (idA b) none (bytesD b msb ds) = ds := by
    rw [henc]; conv_rhs => rw [← List.map_id ds]
    apply List.map_congr_left; intro v hv; exact idA_getD (hall v hv)
  obtain ⟨tl1, tl2, tl3, tl4⟩ := tail_len b hb1 hb2 ds.length
  have htb := tail_block_len b hb1 hb2 _ tl1 (by rw [tl3]; exact hval)
  have hen : encLen b * (ds.length / decLen b) ≤ (bytesD b msb ds).length := by
    rw [hxl]; exact enc_le_out b hb1 hb2 _ _ tl4
  refine ⟨hxb, hxl, ?_, ?_⟩
  · intro i hi
    apply enc_blocks b hb1 hb2 msb _ hxb _ henc' i
    rw [hxl]; apply enc_le_out b hb1 hb2
    exact le_trans (Nat.mul_le_mul_left _ hi) tl4
  · have e1 : ds.drop (decLen b * (ds.length / decLen b)) =
        (encode b msb (idA b) none (bytesD b msb ds)).drop (decLen b * (ds.length / decLen b)) := by
      rw [henc']
    rw [e1, encode_none_drop b hb1 hb2 msb _ _ hxb _ hen]
    apply encode_none_short b hb1 hb2 msb
    rw [List.length_drop, hxl, tl2]; exact htb.1

/-- Outcome of the unpadded decoder (trailing check enabled) on digits `ds`. -/
def basePost (b : Nat) (msb : Bool) (ds : List Nat) (L : Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8) : Prop :=
  (∀ j, ds.findIdx? (badD b) = some j → ∃ p : DecodePartial, res.1 = core.result.Result.Err p ∧
    p.error.position.val = j ∧ p.error.kind = DecodeKind.Symbol ∧
    p.read.val = j / decLen b * decLen b ∧ p.written.val = j / decLen b * encLen b ∧
    (vals res.2).take p.written.val = bytesD b msb (ds.take p.read.val)) ∧
  (ds.findIdx? (badD b) = none → (trailD b msb ds).any id = true → ∃ p : DecodePartial,
    res.1 = core.result.Result.Err p ∧ p.error.position.val = L - 1 ∧
    p.error.kind = DecodeKind.Trailing ∧
    p.read.val = (L - 1) / decLen b * decLen b ∧ p.written.val = (L - 1) / decLen b * encLen b ∧
    (vals res.2).take p.written.val = bytesD b msb (ds.take p.read.val)) ∧
  (ds.findIdx? (badD b) = none → (trailD b msb ds).any id = false → ∃ n : Std.Usize,
    res.1 = core.result.Result.Ok n ∧ n.val = L * b / 8 ∧ vals res.2 = bytesD b msb ds)

set_option maxHeartbeats 800000 in
theorem decode_base_mut_a_gen (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (input output : Slice Std.U8)
    (hval : input.length * bit.val % 8 < bit.val) (ho : output.length = input.length * bit.val / 8)
    (hl : input.length ≤ Usize.max / 8) :
    adapted.decode_base_mut_a bit msb true vt input output ⦃ res =>
      basePost bit.val msb (digits vt input) input.length res ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hdl := digits_length vt input
  obtain ⟨tl1, tl2, tl3, tl4⟩ := tail_len bit.val hb1 hb2 input.length
  unfold adapted.decode_base_mut_a
  step with (decode_base_len_ok bit input.len hb1 hb2 (input.length * bit.val / 8)
    (by rw [hilv]; unfold encodedLenBase; exact (ceil_valid _ _ hb1 hval).symm)
    (by rw [hilv]; exact hl)) as ⟨r, o, hr, ho'⟩
  subst hr
  simp only [adapted.ok_eq_a, bind_ok]
  have hoe : o = output.len := by apply UScalar.eq_of_val_eq; rw [ho', holv, ho]
  simp only [hoe, decide_true, massert, ite_true, bind_ok]
  cases hfi : (digits vt input).findIdx? (badD bit.val) with
  | some j =>
    obtain ⟨hjL, _, hjgood⟩ := findIdx_some_lt _ _ j hfi
    have hdK : decLen bit.val * (j / decLen bit.val) ≤ j := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have hKn : j / decLen bit.val ≤ input.length / decLen bit.val :=
      Nat.div_le_div_right (by rw [hdl] at hjL; omega)
    obtain ⟨hxb, hxlen, hblk⟩ := prefix_setup bit.val hb1 hb2 msb (digits vt input) (j / decLen bit.val)
      (by omega) (fun k hk => hjgood k (by omega))
    step with (decode_mut_a_gen bit msb vt hb1 hb2 input output hval ho hl _ hxb _ hKn
      (by rw [hxlen]) hblk) as ⟨r1, out1, hpost⟩
    obtain ⟨hs, hn⟩ := hpost
    simp only at hs hn
    obtain ⟨u, hu, huv, hpre⟩ := hs j hfi
    rw [hu]
    erw [de_map_err_err_eq]
    simp only [bind_assoc_eq, bind_ok]
    step with (base_fail1_spec bit u hb1 hb2) as ⟨p, hp1, hp2, hp3, hp4⟩
    rw [de_branch_err_eq, bind_ok]
    simp only
    rw [de_from_residual_err_eq, bind_ok]
    simp only [WP.spec_ok]
    refine ⟨fun j' hj' => ?_, fun hn' => (by rw [hfi] at hn'; cases hn'),
      fun hn' => (by rw [hfi] at hn'; cases hn')⟩
    rw [hfi] at hj'; obtain rfl := Option.some.inj hj'
    refine ⟨p, rfl, by rw [hp3, huv], hp4, by rw [hp1, huv], by rw [hp2, huv], ?_⟩
    rw [hp2, hp1, huv, Nat.mul_comm (j / decLen bit.val) (encLen bit.val),
      Nat.mul_comm (j / decLen bit.val) (decLen bit.val), hpre, List.take_of_length_le (by rw [hxlen])]
  | none =>
    have hall : ∀ v ∈ digits vt input, v < 2 ^ bit.val := (findIdx_none_iff _ _).mp hfi
    cases hany : (trailD bit.val msb (digits vt input)).any id with
    | false =>
      obtain ⟨hxb, hxl, hblk, htail⟩ := full_setup bit.val hb1 hb2 msb _ hall (by rw [hdl]; exact hval) hany
      rw [hdl] at hxl hblk htail
      have hxlen : (bytesD bit.val msb (digits vt input)).length = output.length := by rw [hxl, ho]
      step with (decode_mut_a_gen bit msb vt hb1 hb2 input output hval ho hl _ hxb _ le_rfl
        (by rw [hxlen, ho]; exact enc_le_out bit.val hb1 hb2 _ _ tl4) hblk) as ⟨r1, out1, hpost⟩
      obtain ⟨hs, hn⟩ := hpost
      simp only at hs hn
      obtain ⟨hok, _, hfull⟩ := hn hfi
      have hout := hfull trivial hxlen htail
      rw [hok]
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      step with (check_trail_a_gen bit msb true vt hb1 hb2 input hval hl hall) as ⟨r3, h3⟩
      rw [h3, Bool.true_and, hany]
      simp only [Bool.false_eq_true, ite_false]
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      simp only [WP.spec_ok]
      refine ⟨fun j hj => (by rw [hfi] at hj; cases hj), fun _ h => (by rw [hany] at h; cases h),
        fun _ _ => ⟨_, rfl, ?_, hout⟩⟩
      have := congrArg List.length hout
      rw [vals_length, hxl] at this
      simpa [Slice.len, Slice.length] using this
    | true =>
      have hr0 : 0 < input.length - decLen bit.val * (input.length / decLen bit.val) := by
        rcases Nat.eq_zero_or_pos (input.length - decLen bit.val * (input.length / decLen bit.val)) with h | h
        · exfalso
          have h0 : input.length * bit.val % 8 = 0 := by rw [← tl3, h]; simp
          have : trailD bit.val msb (digits vt input) = [] := by
            unfold trailD; apply List.drop_eq_nil_of_le; rw [bitsD_length, hdl]
            have := Nat.div_add_mod (input.length * bit.val) 8; omega
          rw [this] at hany; cases hany
        · exact h
      have hL0 : 0 < input.length := by omega
      have hq : (input.length - 1) / decLen bit.val = input.length / decLen bit.val := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; omega
        · have := Nat.lt_mul_div_succ input.length (show 0 < decLen bit.val by omega)
          rw [Nat.mul_comm]; omega
      obtain ⟨hxb, hxlen, hblk⟩ := prefix_setup bit.val hb1 hb2 msb (digits vt input)
        (input.length / decLen bit.val) (by rw [hdl]; exact tl4)
        (fun k hk => by
          rw [list_getElem!_eq _ _ (by rw [hdl]; omega)]
          exact hall _ (List.getElem_mem _))
      step with (decode_mut_a_gen bit msb vt hb1 hb2 input output hval ho hl _ hxb _ le_rfl
        (by rw [hxlen]) hblk) as ⟨r1, out1, hpost⟩
      obtain ⟨hs, hn⟩ := hpost
      simp only at hs hn
      obtain ⟨hok, hpre, _⟩ := hn hfi
      rw [hok]
      erw [map_err_ok_eq]
      rw [bind_ok, branch_ok_eq, bind_ok]
      step with (check_trail_a_gen bit msb true vt hb1 hb2 input hval hl hall) as ⟨r3, h3⟩
      rw [h3, Bool.true_and, hany]
      simp only [ite_true]
      erw [de_map_err_err_eq]
      simp only [bind_assoc_eq, bind_ok]
      step with (base_fail2_spec bit input hb1 hb2 hL0) as ⟨p, hp1, hp2, hp3, hp4⟩
      rw [de_branch_err_eq, bind_ok]
      simp only
      rw [de_from_residual_err_eq, bind_ok]
      simp only [WP.spec_ok]
      refine ⟨fun j hj => (by rw [hfi] at hj; cases hj), fun _ _ => ⟨p, rfl, hp3, hp4, hp1, hp2, ?_⟩,
        fun _ h => (by rw [hany] at h; cases h)⟩
      rw [hp2, hp1, hq, Nat.mul_comm (input.length / decLen bit.val) (encLen bit.val),
        Nat.mul_comm (input.length / decLen bit.val) (decLen bit.val), hpre,
        List.take_of_length_le (by rw [hxlen])]

end DataEncodingProofs
