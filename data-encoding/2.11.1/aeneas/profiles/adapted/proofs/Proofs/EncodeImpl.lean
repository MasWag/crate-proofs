/-
  Adapted profile: the block encoder `encode_block_a` and the multi-block driver
  `encode_mut_a` compute the specification's `encodeBlock` / unpadded `encode`.
-/
import Proofs.Facts
import EncodeMath
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

@[step]
theorem enc_val_spec (b : Std.Usize) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 6) :
    enc b ⦃ r => r.val = encLen b.val ⦄ := by
  unfold enc
  have : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 := by omega
  rcases this with h | h | h | h | h | h <;> simp [h, WP.spec_ok, encLen] <;> decide

@[step]
theorem dec_val_spec (b : Std.Usize) (h1 : 1 ≤ b.val) (h2 : b.val ≤ 6) :
    dec b ⦃ r => r.val = decLen b.val ⦄ := by
  unfold dec
  apply WP.spec_bind (enc_val_spec b h1 h2); intro e he
  have hs := (block_sizes b.val h1 h2).1
  have := (block_sizes b.val h1 h2).2
  step*
  rw [r_post, i1_post, he, Nat.mul_comm, hs, Nat.mul_div_cancel_left _ (by omega)]

@[step]
theorem order_val_spec (msb : Bool) (n i : Std.Usize) (h : i.val < n.val) :
    order msb n i ⦃ r => r.val = ordN msb n.val i.val ⦄ := by
  unfold order
  cases msb
  · simp [WP.spec_ok, ordN]
  · simp only [ite_true]
    step*
    simp [ordN]; omega

/-- Byte selected for output position `j` by the block loop. -/
def digitByte (msb : Bool) (b dec x j : Nat) : Nat := (x / 2 ^ (b * ordN msb dec j)) % 256

theorem ordN_le (msb : Bool) (n j : Nat) (h : j < n) : ordN msb n j < n := by
  unfold ordN; split <;> omega

/-- The writing loop of `encode_block_a`. -/
theorem encode_block_write_loop (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (x : Std.U64) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (out0 : Slice Std.U8)
    (hdec : out0.length ≤ decLen bit.val) :
    ∀ (r : core.ops.range.Range Std.Usize) (out : Slice Std.U8),
    r.end.val = out0.length → r.start.val ≤ r.end.val → out.length = out0.length →
    (∀ j < r.start.val, out.val[j]! = sym.val[digitByte msb bit.val (decLen bit.val) x.val j]!) →
    adapted.encode_block_a_loop0_loop0 r bit msb sym out x ⦃ res =>
      res.length = out0.length ∧
      ∀ j < out0.length, res.val[j]! = sym.val[digitByte msb bit.val (decLen bit.val) x.val j]! ⦄ := by
  intro r out he hs hl hw
  have hdl : decLen bit.val ≤ 8 := by
    have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h, decLen_1, decLen_2, decLen_3, decLen_4,
      decLen_5, decLen_6]
  unfold adapted.encode_block_a_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Slice Std.U8) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end.val = out0.length ∧ p.1.start.val ≤ p.1.end.val ∧
      p.2.length = out0.length ∧
      ∀ j < p.1.start.val, p.2.val[j]! = sym.val[digitByte msb bit.val (decLen bit.val) x.val j]!)
  · rintro ⟨r', out'⟩ ⟨he', hs', hl', hw'⟩
    simp only at he' hs' hl' hw'
    unfold adapted.encode_block_a_loop0_loop0.body
    have hmax : r'.start.val < Usize.max := by scalar_tac
    by_cases hlt : r'.start.val < r'.end.val
    · step as ⟨o, r1, ho⟩
      simp only [hlt, ite_true] at ho
      obtain ⟨rfl, hr1⟩ := ho
      simp only
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have h3 : i3.val < 8 := by
        rw [hi3, hi2]; have := ordN_le msb (decLen bit.val) r'.start.val (by omega); omega
      have hm : bit.val * i3.val ≤ 48 := by
        have := Nat.mul_le_mul hb2 (Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le h3 (le_refl 8))))
        have := Nat.mul_le_mul hb2 (show i3.val ≤ 8 by omega); omega
      have hmx : 48 ≤ Usize.max := by scalar_tac
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5, _⟩
      step as ⟨i6, hi6, _⟩
      step as ⟨i7, hi7⟩
      have h7 : i7.val = digitByte msb bit.val (decLen bit.val) x.val r'.start.val := by
        rw [hi7, UScalar.cast_val_eq, hi6, UScalar.val_and, hi5, hi4, hi3, hi2]
        have h255 : (255#u64 : Std.U64).val = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
        unfold digitByte
        exact Nat.mod_eq_of_lt (lt_numBits (by have := Nat.mod_lt (x.val / 2 ^ (bit.val * ordN msb (decLen bit.val) r'.start.val)) (show 2 ^ 8 > 0 by decide); omega))
      have h7l : i7.val < sym.length := by
        rw [h7]; simp [Std.Array.length, digitByte]; exact Nat.mod_lt _ (by decide)
      step*
      have hre : r1.end = r'.end := by assumption
      have hre' : r1.end.val = r'.end.val := by rw [hre]
      refine ⟨by omega, by omega, by simp [s_post, Slice.length] at *; omega, ?_, by omega⟩
      intro j hj
      rw [s_post]
      by_cases hjr : j = r'.start.val
      · subst hjr
        have hlt' : r'.start.val < out'.val.length := by simp only [Slice.length] at hl' he'; omega
        rw [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlt']
        simp only [Option.getD_some, i8_post]
        have h7s : i7.val < sym.val.length := by simpa [Std.Array.length] using h7l
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← h7]; exact h7s)]
        simp [h7]
      · have : j < r'.start.val := by omega
        rw [Slice.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega),
          ← List.getElem!_eq_getElem?_getD]
        exact hw' j this
    · step as ⟨o, r1, ho⟩
      simp only [hlt, ite_false] at ho
      obtain ⟨rfl, hr1⟩ := ho
      simp only [WP.spec_ok]
      refine ⟨hl', fun j hj => hw' j (by omega)⟩
  · exact ⟨he, hs, hl, hw⟩

theorem take_setSlice {α : Type} (s s' : List α) (i : Nat) (h : i + s'.length ≤ s.length) :
    (s.setSlice! i s').take (i + s'.length) = s.take i ++ s' := by
  unfold List.setSlice!
  have hm : min s'.length (s.length - i) = s'.length := Nat.min_eq_left (by omega)
  simp only [hm, List.take_length]
  have hti : (List.take i s).length = i := by simp; omega
  rw [List.append_assoc, List.take_append, hti, Nat.add_sub_cancel_left,
    List.take_of_length_le (by omega), List.take_append, Nat.sub_self, List.take_zero,
    List.append_nil, List.take_of_length_le (le_refl _)]

theorem setSlice_full {α : Type} (s s' : List α) (i : Nat) (h : i + s'.length = s.length) :
    s.setSlice! i s' = s.take i ++ s' := by
  have := take_setSlice s s' i (by omega)
  rw [← this, List.take_of_length_le]; simp; omega

/-- Byte values of a slice. -/
def vals (s : Slice Std.U8) : List Nat := s.val.map (·.val)

theorem vals_lt (s : Slice Std.U8) : ∀ x ∈ vals s, x < 256 := by
  intro x hx; simp only [vals, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx; have := y.hBounds; simpa using this

theorem vals_length (s : Slice Std.U8) : (vals s).length = s.length := by simp [vals, Slice.length]

/-- The accumulation loop of `encode_block_a`, followed by its writing loop. -/
theorem encode_block_acc_loop (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (input output : Slice Std.U8) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hk : input.length ≤ encLen bit.val) (hdec : output.length ≤ decLen bit.val) :
    ∀ (r : core.ops.range.Range Std.Usize) (acc : Std.U64),
    r.end.val = input.length → r.start.val ≤ r.end.val →
    acc.val = accVal msb (encLen bit.val) ((vals input).take r.start.val) →
    adapted.encode_block_a_loop0 r bit msb sym input output acc ⦃ res =>
      res.length = output.length ∧
      ∀ j < output.length, res.val[j]! =
        sym.val[digitByte msb bit.val (decLen bit.val) (accVal msb (encLen bit.val) (vals input)) j]! ⦄ := by
  intro r acc he hs ha
  have hsz := block_sizes bit.val hb1 hb2
  unfold adapted.encode_block_a_loop0
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Std.U64) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end.val = input.length ∧ p.1.start.val ≤ p.1.end.val ∧
      p.2.val = accVal msb (encLen bit.val) ((vals input).take p.1.start.val))
  · rintro ⟨r', acc'⟩ ⟨he', hs', ha'⟩
    simp only at he' hs' ha'
    unfold adapted.encode_block_a_loop0.body
    have hmax : r'.start.val < Usize.max := by scalar_tac
    by_cases hlt : r'.start.val < r'.end.val
    · step as ⟨o, r1, ho⟩
      simp only [hlt, ite_true] at ho
      obtain ⟨rfl, hr1⟩ := ho
      have hre : r1.end = r'.end := by assumption
      have hre' : r1.end.val = r'.end.val := by rw [hre]
      simp only
      have hil : r'.start.val < input.val.length := by simp only [Slice.length] at he'; omega
      step as ⟨y, hy⟩
      simp only [lift, bind_ok]
      step as ⟨e, hen⟩
      step as ⟨o5, ho5⟩
      have ho5' : o5.val < encLen bit.val := by
        rw [ho5, hen]; exact ordN_le _ _ _ (by simp only [Slice.length] at he' hk; omega)
      have hmx : 40 ≤ Usize.max := by scalar_tac
      step as ⟨s6, hs6⟩
      have hs6' : s6.val < 64 := by omega
      step as ⟨t, ht, _⟩
      refine ⟨by rw [hre']; exact he', by omega, ?_, by omega⟩
      have hvl : r'.start.val < (vals input).length := by rw [vals_length]; simp only [Slice.length]; omega
      have hyv : (vals input)[r'.start.val] = y.val := by simp [vals, hy]
      have hyb : y.val < 256 := by have := y.hBounds; simpa using this
      have hob : ordN msb (encLen bit.val) r'.start.val < 5 := by rw [← hen, ← ho5]; omega
      have hbound : y.val * 2 ^ (8 * ordN msb (encLen bit.val) r'.start.val) < U64.size := by
        have h1 : 2 ^ (8 * ordN msb (encLen bit.val) r'.start.val) ≤ 2 ^ 32 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have h2 : y.val * 2 ^ (8 * ordN msb (encLen bit.val) r'.start.val) ≤ 255 * 2 ^ 32 :=
          Nat.mul_le_mul (by omega) h1
        have : U64.size = 2 ^ 64 := by rw [U64.size_def, U64.numBits_def]; simp
        rw [this]; omega
      rw [UScalar.val_or, ha', ht, core.convert.num.FromU64U8.from_val_eq, hs6, ho5, hen, hr1, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt hbound, ← hyv]
      exact accVal_step msb (encLen bit.val) (vals input) (vals_lt input) r'.start.val hvl
        (by rw [vals_length]; exact hk)
    · step as ⟨o, r1, ho⟩
      simp only [hlt, ite_false] at ho
      obtain ⟨rfl, hr1⟩ := ho
      simp only
      have hfin : r'.start.val = (vals input).length := by rw [vals_length]; omega
      rw [hfin, List.take_length] at ha'
      apply WP.spec_bind (encode_block_write_loop bit msb sym acc' hb1 hb2 output hdec
        { start := 0#usize, «end» := Slice.len output } output (by simp [Slice.len, Slice.length])
        (by simp) rfl (by simp))
      intro res hres
      obtain ⟨h1, h2⟩ := hres
      rw [ha'] at h2
      simp only [WP.spec_ok]
      exact ⟨h1, h2⟩
  · exact ⟨he, hs, ha⟩

@[step]
theorem div_ceil_spec (x m : Std.Usize) (hm : 1 ≤ m.val) (hx : x.val + m.val ≤ Usize.max) :
    div_ceil x m ⦃ r => r.val = ceilDiv x.val m.val ⦄ := by
  unfold div_ceil
  step*
  simp [ceilDiv, *]

@[step]
theorem encode_len_a_spec (bit len : Std.Usize) (hb : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hl : 8 * len.val + 8 ≤ Usize.max) :
    adapted.encode_len_a bit len ⦃ r => r.val = ceilDiv (8 * len.val) bit.val ⦄ := by
  unfold adapted.encode_len_a
  step*

/-- Block encoder: one block of at most `encLen b` bytes. -/
theorem encode_block_spec (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hsym : ∀ q < 256, sym.val[q]!.val = alpha.getD (q % 2 ^ bit.val) 0)
    (input output : Slice Std.U8) (hk : input.length ≤ encLen bit.val)
    (ho : output.length = ceilDiv (8 * input.length) bit.val) :
    adapted.encode_block_a bit msb sym input output ⦃ res =>
      vals res = encodeBlock bit.val msb alpha (vals input) ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hn := nsym_facts bit.val input.length hb1 hb2 hk
  have hmx : 64 ≤ Usize.max := by scalar_tac
  unfold adapted.encode_block_a
  step*
  have hdec : output.length ≤ decLen bit.val := by rw [ho]; exact hn.2.1
  apply WP.spec_mono (encode_block_acc_loop bit msb sym input output hb1 hb2 hk hdec
    { start := 0#usize, «end» := input.len } 0#u64 (by simp [Slice.len, Slice.length]) (by simp)
    (by simp [accVal_nil]))
  intro res ⟨hlen, hres⟩
  rw [encodeBlock_arith bit.val hb1 hb2 msb alpha (vals input) (vals_lt input)
    (by rw [vals_length]; exact hk)]
  apply List.ext_getElem
  · rw [vals_length, hlen, ho, List.length_map, List.length_range, vals_length]
  · intro j h1 h2
    have hj : j < output.length := by have := h1; rw [vals_length, hlen] at this; exact this
    have hjv : j < res.val.length := by rw [vals_length] at h1; simpa [Slice.length] using h1
    have := hres j hj
    have e : res.val[j]! = res.val[j] := by
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjv]
    simp only [vals, List.getElem_map, List.getElem_range]
    rw [← e, this, hsym _ (by unfold digitByte; exact Nat.mod_lt _ (by decide))]
    unfold digitByte
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show bit.val ≤ 8 by omega))]
    rfl

theorem chunk_a_spec {T : Type} (x : Slice T) (n i : Std.Usize)
    (h : n.val * i.val + n.val ≤ x.length) :
    adapted.chunk_a x n i ⦃ s => s.val = (x.val.drop (n.val * i.val)).take n.val ⦄ := by
  have hmx : x.length ≤ Usize.max := by scalar_tac
  unfold adapted.chunk_a
  step*
  simp [List.slice, *]

theorem chunk_mut_a_spec {T : Type} (x : Slice T) (n i : Std.Usize)
    (h : n.val * i.val + n.val ≤ x.length) :
    adapted.chunk_mut_a x n i ⦃ s back => s.length = n.val ∧
      ∀ s2, back s2 = x.setSlice! (n.val * i.val) s2.val ⦄ := by
  have hmx : x.length ≤ Usize.max := by scalar_tac
  unfold adapted.chunk_mut_a
  step*
  refine ⟨by omega, ?_⟩
  intro s2; simp [*]

theorem vals_setSlice (x s2 : Slice Std.U8) (k : Nat) :
    vals (x.setSlice! k s2.val) = (vals x).setSlice! k (vals s2) := by
  simp [vals, Slice.setSlice!, List.map_setSlice!]

/-- The full-block loop of `encode_mut_a`. -/
theorem encode_mut_loop (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hsym : ∀ q < 256, sym.val[q]!.val = alpha.getD (q % 2 ^ bit.val) 0)
    (input output : Slice Std.U8) (e d : Std.Usize) (he : e.val = encLen bit.val)
    (hd : d.val = decLen bit.val) (n : Nat) (hn : e.val * n ≤ input.length)
    (ho : d.val * n ≤ output.length) :
    ∀ (r : core.ops.range.Range Std.Usize) (out : Slice Std.U8),
    r.end.val = n → r.start.val ≤ r.end.val → out.length = output.length →
    (vals out).take (d.val * r.start.val) =
      encode bit.val msb alpha none ((vals input).take (e.val * r.start.val)) →
    adapted.encode_mut_a_loop r bit msb sym input out e d ⦃ res =>
      res.length = output.length ∧
      (vals res).take (d.val * n) = encode bit.val msb alpha none ((vals input).take (e.val * n)) ⦄ := by
  intro r out hre hrs hol hpre
  have hsz := block_sizes bit.val hb1 hb2
  unfold adapted.encode_mut_a_loop
  apply loop.spec_decr_nat
    (measure := fun (p : core.ops.range.Range Std.Usize × Slice Std.U8) => p.1.end.val - p.1.start.val)
    (inv := fun p => p.1.end.val = n ∧ p.1.start.val ≤ p.1.end.val ∧ p.2.length = output.length ∧
      (vals p.2).take (d.val * p.1.start.val) =
        encode bit.val msb alpha none ((vals input).take (e.val * p.1.start.val)))
  · rintro ⟨r', out'⟩ ⟨he', hs', hl', hp'⟩
    simp only at he' hs' hl' hp'
    unfold adapted.encode_mut_a_loop.body
    by_cases hlt : r'.start.val < r'.end.val
    · have hmax : r'.start.val < Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_true] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      have hre1 : r1.end = r'.end := by assumption
      have hre1' : r1.end.val = r'.end.val := by rw [hre1]
      simp only
      have hi1 : e.val * r'.start.val + e.val ≤ input.length := by
        have := Nat.mul_le_mul_left e.val (show r'.start.val + 1 ≤ n by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      have hi2 : d.val * r'.start.val + d.val ≤ out'.length := by
        have := Nat.mul_le_mul_left d.val (show r'.start.val + 1 ≤ n by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      apply WP.spec_bind (chunk_a_spec input e r'.start hi1); intro sIn hsIn
      apply WP.spec_bind (chunk_mut_a_spec out' d r'.start hi2); intro ⟨sOut, back⟩ ⟨hsl, hback⟩
      have hsInl : sIn.length = encLen bit.val := by
        simp only [Slice.length] at hi1 ⊢; rw [hsIn]; simp; omega
      apply WP.spec_bind (encode_block_spec bit msb sym alpha hb1 hb2 hsym sIn sOut (by omega)
        (by rw [hsl, hsInl, hd, hsz.1, ceilDiv_mul _ _ hb1]))
      intro s2 hs2
      rw [WP.spec_ok]
      have hs2l : s2.length = d.val := by
        rw [← vals_length, hs2, encodeBlock_length bit.val hb1 hb2 msb alpha _ (vals_lt _)
          (by rw [vals_length]; omega), vals_length, hsInl, hd, hsz.1, ceilDiv_mul _ _ hb1]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only; omega
      · simp only; omega
      · simp only; rw [hback]; simp [Slice.setSlice!, Slice.length]; simpa [Slice.length] using hl'
      · simp only
        rw [hback, vals_setSlice, hr1]
        have hvl : (vals s2).length = d.val := by rw [vals_length]; exact hs2l
        have key := take_setSlice (vals out') (vals s2) (d.val * r'.start.val)
          (by rw [hvl, vals_length]; omega)
        rw [hvl] at key
        rw [show d.val * (r'.start.val + 1) = d.val * r'.start.val + d.val by ring, key, hp', hs2, he]
        rw [he] at hi1
        rw [encode_none_prefix_step bit.val hb1 hb2 msb alpha _ _
          (by rw [vals_length, Nat.mul_add, Nat.mul_one]; exact hi1)]
        congr 2
        unfold vals; rw [hsIn, he]; simp [List.map_take, List.map_drop]
      · simp only; omega
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_false] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      simp only [WP.spec_ok]
      have : r'.start.val = n := by omega
      rw [this] at hp'
      exact ⟨hl', hp'⟩
  · exact ⟨hre, hrs, hol, hpre⟩

/-- Unpadded multi-block encoder `encode_mut_a` computes the specification's
unpadded `encode`. -/
theorem encode_mut_a_spec (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hsym : ∀ q < 256, sym.val[q]!.val = alpha.getD (q % 2 ^ bit.val) 0)
    (input output : Slice Std.U8) (hlen : 8 * input.length + 8 ≤ Usize.max)
    (ho : output.length = ceilDiv (8 * input.length) bit.val) :
    adapted.encode_mut_a bit msb sym input output ⦃ res =>
      vals res = encode bit.val msb alpha none (vals input) ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  unfold adapted.encode_mut_a
  step*
  have hlenv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have holv : output.len.val = output.length := by simp [Slice.len, Slice.length]
  have hel : 1 ≤ encLen bit.val := hsz.2.1
  have hn' : i6.val = input.length / encLen bit.val := by rw [i6_post, hlenv, i3_post]
  generalize hn : i6.val = n at *
  have henl : encLen bit.val * n ≤ input.length := by rw [hn']; exact Nat.mul_div_le _ _
  have hr : input.length - encLen bit.val * n < encLen bit.val := by
    have := Nat.mod_lt input.length (show encLen bit.val > 0 by omega)
    rw [Nat.mod_eq_sub_mul_div] at this; rw [hn']; exact this
  have hsplit : 8 * input.length = 8 * (input.length - encLen bit.val * n) + bit.val * (decLen bit.val * n) := by
    rw [← Nat.mul_assoc, ← hsz.1]; rw [Nat.mul_assoc]; omega
  have hol : output.length = ceilDiv (8 * (input.length - encLen bit.val * n)) bit.val + decLen bit.val * n := by
    rw [ho, hsplit, ceilDiv_add_mul _ _ _ hb1]
  apply WP.spec_bind (encode_mut_loop bit msb sym alpha hb1 hb2 hsym input output i3 i4 i3_post i4_post n
    (by rw [i3_post]; exact henl) (by rw [i4_post, hol]; omega)
    { start := 0#usize, «end» := i6 } output (by simp [hn]) (by simp) rfl (by simp [encode_nil]))
  intro output1 hres1
  obtain ⟨hl1, hp1⟩ := hres1
  have hmx : input.length ≤ Usize.max := by scalar_tac
  have hdn : decLen bit.val * n ≤ output1.length := by rw [hl1, hol]; omega
  step as ⟨i7, hi7⟩
  step as ⟨sIn, hsIn, hsInl⟩
  step as ⟨i8, hi8⟩
  step as ⟨sOut, back, hsOut, hsOutl, hback⟩
  have hsInl' : sIn.length = input.length - encLen bit.val * n := by
    rw [hsInl, hi7, i3_post, hn]
  have hsOutl' : sOut.length = ceilDiv (8 * sIn.length) bit.val := by
    rw [hsOutl, hi8, i4_post, hn, hl1, hol, hsInl']; omega
  apply WP.spec_bind (encode_block_spec bit msb sym alpha hb1 hb2 hsym sIn sOut (by omega) hsOutl')
  intro s2 hs2
  rw [WP.spec_ok]
  have hs2l : (vals s2).length = output1.length - decLen bit.val * n := by
    rw [hs2, encodeBlock_length bit.val hb1 hb2 msb alpha _ (vals_lt _) (by rw [vals_length]; omega),
      vals_length, ← hsOutl', hsOutl, hi8, i4_post, hn]
  have hvb : vals (back s2) = (vals output1).setSlice! (decLen bit.val * n) (vals s2) := by
    unfold vals; rw [hback]; simp [List.map_setSlice!]; rw [hi8, i4_post, hn]
  rw [i4_post, i3_post] at hp1
  rw [hvb, setSlice_full _ _ _ (by rw [hs2l, vals_length]; omega), hp1, hs2]
  rw [← encode_none_short bit.val hb1 hb2 msb alpha _ (by rw [vals_length]; omega),
    ← encode_append_mul bit.val hb1 hb2 msb alpha none n _ _ (by simp [vals_length]; omega)]
  congr 1
  rw [show vals sIn = (vals input).drop (encLen bit.val * n) by
    unfold vals; rw [hsIn, hi7, i3_post, hn]; simp [List.map_drop]]
  exact List.take_append_drop _ _

theorem encode_base_a_spec (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hsym : ∀ q < 256, sym.val[q]!.val = alpha.getD (q % 2 ^ bit.val) 0)
    (input output : Slice Std.U8) (hlen : 8 * input.length + 8 ≤ Usize.max)
    (ho : output.length = ceilDiv (8 * input.length) bit.val) :
    adapted.encode_base_a bit msb sym input output ⦃ res =>
      vals res = encode bit.val msb alpha none (vals input) ⦄ := by
  unfold adapted.encode_base_a adapted.encode_base_len_a
  have : input.len.val = input.length := by simp [Slice.len, Slice.length]
  step*
  exact encode_mut_a_spec bit msb sym alpha hb1 hb2 hsym input output hlen ho

theorem encode_pad_loop (p : Std.U8) (out0 : Slice Std.U8) (k : Nat) :
    ∀ (r : core.ops.range.Range Std.Usize) (out : Slice Std.U8),
    r.end.val = out0.length → k ≤ r.start.val → r.start.val ≤ r.end.val →
    out.length = out0.length →
    (vals out).take k = (vals out0).take k →
    (∀ j, k ≤ j → j < r.start.val → out.val[j]! = p) →
    adapted.encode_pad_a_loop r out p ⦃ res =>
      vals res = (vals out0).take k ++ List.replicate (out0.length - k) p.val ⦄ := by
  intro r out he hk hs hl hpre hpad
  unfold adapted.encode_pad_a_loop
  apply loop.spec_decr_nat
    (measure := fun (q : core.ops.range.Range Std.Usize × Slice Std.U8) => q.1.end.val - q.1.start.val)
    (inv := fun q => q.1.end.val = out0.length ∧ k ≤ q.1.start.val ∧ q.1.start.val ≤ q.1.end.val ∧
      q.2.length = out0.length ∧ (vals q.2).take k = (vals out0).take k ∧
      ∀ j, k ≤ j → j < q.1.start.val → q.2.val[j]! = p)
  · rintro ⟨r', out'⟩ ⟨he', hk', hs', hl', hpre', hpad'⟩
    simp only at *
    unfold adapted.encode_pad_a_loop.body
    by_cases hlt : r'.start.val < r'.end.val
    · have hmax : r'.start.val < Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_true] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      have hre1 : r1.end = r'.end := by assumption
      have hre1' : r1.end.val = r'.end.val := by rw [hre1]
      simp only
      have hil : r'.start.val < out'.length := by omega
      step as ⟨s2, hs2⟩
      have hlt' : r'.start.val < out'.val.length := by simpa [Slice.length] using hil
      refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, by omega⟩
      · rw [hs2]; simp [Slice.length] at hl' ⊢; exact hl'
      · rw [hs2, ← hpre']; unfold vals
        rw [Slice.set_val_eq, List.map_set]
        apply List.ext_getElem?; intro m
        by_cases hm : m < k
        · have : r'.start.val ≠ m := by omega
          simp [List.getElem?_take, hm, List.getElem?_set, this]
        · simp [List.getElem?_take, hm]
      · intro j hj1 hj2
        rw [hs2, Slice.set_val_eq, List.getElem!_eq_getElem?_getD]
        by_cases hjr : j = r'.start.val
        · subst hjr; rw [List.getElem?_set_self hlt']; rfl
        · rw [List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
          exact hpad' j hj1 (by omega)
    · have hmax : r'.start.val ≤ Usize.max := by scalar_tac
      step as ⟨o, r1, ho1⟩
      simp only [hlt, ite_false] at ho1
      obtain ⟨rfl, hr1⟩ := ho1
      simp only [WP.spec_ok]
      have hvl : (vals out').length = out0.length := by rw [vals_length]; exact hl'
      have hvl0 : (vals out0).length = out0.length := vals_length _
      apply List.ext_getElem
      · rw [List.length_append, List.length_take, List.length_replicate, hvl, hvl0]; omega
      · intro j h1 h2
        rw [hvl] at h1
        by_cases hj : j < k
        · rw [List.getElem_append_left (by rw [List.length_take, hvl0]; omega), List.getElem_take]
          have := congrArg (fun l => l[j]?) hpre'
          simp only [List.getElem?_take, hj, ite_true] at this
          rw [List.getElem?_eq_getElem (by rw [hvl]; exact h1),
            List.getElem?_eq_getElem (by rw [hvl0]; omega)] at this
          exact Option.some.inj this
        · rw [List.getElem_append_right (by rw [List.length_take, hvl0]; omega), List.getElem_replicate]
          have hjl : j < out'.val.length := by
            have : j < out'.length := by omega
            simpa [Slice.length] using this
          have := hpad' j (by omega) (by omega)
          simp only [vals, List.getElem_map]
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hjl] at this
          simp at this; rw [this]
  · exact ⟨he, hk, hs, hl, hpre, hpad⟩

theorem encode_pad_len_a_spec (bit : Std.Usize) (pad : Option Std.U8) (len : Std.Usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (hl : 8 * len.val + 8 ≤ Usize.max) :
    adapted.encode_pad_len_a bit pad len ⦃ r =>
      r.val = encodedLenUnwrapped bit.val pad.isSome len.val ⦄ := by
  have hsz := block_sizes bit.val hb1 hb2
  have hdl : decLen bit.val ≤ 8 := by
    have : bit.val = 1 ∨ bit.val = 2 ∨ bit.val = 3 ∨ bit.val = 4 ∨ bit.val = 5 ∨ bit.val = 6 := by omega
    rcases this with h | h | h | h | h | h <;> simp [h, decLen_1, decLen_2, decLen_3, decLen_4,
      decLen_5, decLen_6]
  unfold adapted.encode_pad_len_a adapted.encode_base_len_a
  cases pad with
  | none => simp only; apply WP.spec_mono (encode_len_a_spec bit len hb1 hb2 hl); intro r hr
            simp [encodedLenUnwrapped, encodedLenBase, hr]
  | some p =>
    simp only
    have hcd : ceilDiv len.val (encLen bit.val) ≤ len.val + 1 := by
      unfold ceilDiv
      apply Nat.div_le_of_le_mul
      have : len.val ≤ encLen bit.val * len.val := Nat.le_mul_of_pos_left _ (by omega)
      rw [Nat.mul_add, Nat.mul_one]; omega
    step as ⟨e, he⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    have : c.val * d.val ≤ Usize.max := by
      rw [hc, hd, he]
      have := Nat.mul_le_mul hcd hdl; omega
    step as ⟨r, hr⟩
    simp [encodedLenUnwrapped, encodedLenPad, hr, hc, hd, he]

theorem encode_pad_a_spec (bit : Std.Usize) (msb : Bool) (sym : Std.Array Std.U8 256#usize)
    (alpha : List Nat) (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6)
    (hsym : ∀ q < 256, sym.val[q]!.val = alpha.getD (q % 2 ^ bit.val) 0)
    (pad : Option Std.U8) (input output : Slice Std.U8) (hlen : 8 * input.length + 8 ≤ Usize.max)
    (ho : output.length = encodedLenUnwrapped bit.val pad.isSome input.length) :
    adapted.encode_pad_a bit msb sym pad input output ⦃ res =>
      vals res = encode bit.val msb alpha (pad.map (·.val)) (vals input) ⦄ := by
  have hlv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  unfold adapted.encode_pad_a
  cases pad with
  | none =>
    simp only
    exact encode_base_a_spec bit msb sym alpha hb1 hb2 hsym input output hlen (by
      rw [ho]; simp [encodedLenUnwrapped, encodedLenBase])
  | some p =>
    simp only
    have hlen' : 8 * input.len.val + 8 ≤ Usize.max := by rw [hlv]; exact hlen
    apply WP.spec_bind (encode_pad_len_a_spec bit (some p) input.len hb1 hb2 hlen'); intro i3 hi3
    have hcmp : Slice.len output = i3 := by
      apply UScalar.eq_of_val_eq; rw [hi3]; simp_all [Slice.len, Slice.length]
    simp only [hcmp, massert, ite_true, bind_ok]
    unfold adapted.encode_base_len_a
    apply WP.spec_bind (encode_len_a_spec bit input.len hb1 hb2 hlen'); intro i5 hi5
    obtain ⟨hle, hlenpad⟩ := encode_some_length bit.val hb1 hb2 msb alpha p.val (vals input) (vals_lt _)
    rw [vals_length] at hle
    have hi5' : i5.val ≤ output.length := by
      rw [hi5, ho, hlv]; simp [encodedLenUnwrapped]; exact hle
    step as ⟨sOut, back, hsv, hsl, hback⟩
    apply WP.spec_bind (encode_base_a_spec bit msb sym alpha hb1 hb2 hsym input sOut hlen
      (by rw [hsl, hi5, hlv])); intro s1 hs1
    have hs1l : s1.length = i5.val := by
      rw [← vals_length, hs1, encode_none_length bit.val hb1 hb2 msb alpha _ (vals_lt _), vals_length,
        hi5, hlv]; rfl
    have hbl : (back s1).length = output.length := by
      have := hback s1; simp [Slice.length] at this ⊢; rw [this]; simp
    have hvb : vals (back s1) = (vals output).setSlice! 0 (vals s1) := by
      unfold vals; have := hback s1; rw [this]; simp [List.map_setSlice!]
    have htk : (vals (back s1)).take i5.val = vals s1 := by
      rw [hvb]
      have := take_setSlice (vals output) (vals s1) 0 (by rw [vals_length, vals_length]; omega)
      rw [vals_length, hs1l] at this; simpa using this
    apply WP.spec_mono (encode_pad_loop p (back s1) i5.val
      { start := i5, «end» := Slice.len (back s1) } (back s1) (by simp [Slice.len, Slice.length])
      le_rfl (by have := hbl; simp only [Slice.len, Slice.length] at this hi5' ⊢; simp; omega) rfl rfl
      (by intro j h1 h2; simp at h2; omega))
    intro res hres
    rw [hres, htk, hs1, Option.map_some, encode_some_eq bit.val hb1 hb2 msb alpha p.val _ (vals_lt _),
      hbl, ho, hi5, hlv, vals_length]
    simp [encodedLenUnwrapped, encodedLenBase]

end DataEncodingProofs
