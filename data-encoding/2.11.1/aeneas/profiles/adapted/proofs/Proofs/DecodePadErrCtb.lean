/-
  Adapted profile: the unpadded decoder `decode_base_mut_a` on arbitrary input with the trailing-bit
  check OFF (`ctb = false`) and most-significant-bit-first order (`msb = true`), as needed by
  BASE64_MIME_PERMISSIVE. The final partial block may have nonzero trailing bits; its output bytes
  are those of the digits with the trailing bits masked. The block loop is a copy of
  `decode_mut_loop_gen` (Proofs/DecodeErrImpl.lean) whose tail clause uses `bytesD` instead of an
  exact encoder block.
-/
import Proofs.DecodePadErrImpl
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-! ## Masking the trailing bits of the last digit -/

theorem dpe_div_add_small (Y δ S s : Nat) (hδ : δ < 2 ^ S) (hs : S ≤ s) :
    (2 ^ S * Y + δ) / 2 ^ s = (2 ^ S * Y) / 2 ^ s := by
  have e : 2 ^ s = 2 ^ S * 2 ^ (s - S) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.two_pow_pos S),
    Nat.div_eq_of_lt hδ, Nat.add_zero, Nat.mul_div_cancel_left _ (Nat.two_pow_pos S)]

theorem dpe_bits_take (init : List Nat) (b t v : Nat) (ht : t ≤ b) :
    (bitsD b true (init ++ [v])).take (init.length * b + (b - t)) =
      bitsD b true init ++ bitsOf true (b - t) (v / 2 ^ t) := by
  unfold bitsD
  rw [List.flatMap_append, List.flatMap_singleton]
  have hA : (init.flatMap (bitsOf true b)).length = init.length * b := bitsD_length b true init
  have e : bitsOf true b v = bitsOf true (b - t) (v / 2 ^ t) ++ bitsOf true t v := by
    rw [← bitsOf_true_add]; congr 1; omega
  rw [e, List.take_append, List.take_of_length_le (by rw [hA]; omega), hA, Nat.add_sub_cancel_left,
    List.take_append_of_le_length (by rw [bitsOf_length]), List.take_of_length_le (by rw [bitsOf_length])]

theorem dpe_mask_div (v t : Nat) : (v - v % 2 ^ t) / 2 ^ t = v / 2 ^ t := by
  have h1 := Nat.div_add_mod v (2 ^ t)
  have : v - v % 2 ^ t = 2 ^ t * (v / 2 ^ t) := by omega
  rw [this, Nat.mul_div_cancel_left _ (Nat.two_pow_pos t)]

theorem dpe_bytesD_mask (b : Nat) (init : List Nat) (v t : Nat)
    (ht : (init.length + 1) * b % 8 = t) (htb : t < b) :
    bytesD b true (init ++ [v]) = bytesD b true (init ++ [v - v % 2 ^ t]) := by
  unfold bytesD
  have hlen : ∀ w, (init ++ [w]).length = init.length + 1 := by intro w; simp
  rw [hlen, hlen]
  have hX := Nat.div_add_mod ((init.length + 1) * b) 8
  have e1 : (init.length + 1) * b = init.length * b + b := by ring
  have hN : 8 * ((init.length + 1) * b / 8) = init.length * b + (b - t) := by omega
  rw [hN, dpe_bits_take init b t v (by omega), dpe_bits_take init b t _ (by omega), dpe_mask_div]

theorem dpe_accW_bytes (b n : Nat) (init : List Nat) (v t s : Nat) (htb : t ≤ b)
    (hs : b * (n - (init.length + 1)) + t ≤ s) :
    accW true b n (init ++ [v]) / 2 ^ s = accW true b n (init ++ [v - v % 2 ^ t]) / 2 ^ s := by
  simp only [accW, ite_true, beW_append_single, List.length_append, List.length_singleton]
  generalize b * (n - (init.length + 1)) = E at hs ⊢
  generalize beW b init = B
  have hm : v - v % 2 ^ t = 2 ^ t * (v / 2 ^ t) := by have := Nat.div_add_mod v (2 ^ t); omega
  have hp : 2 ^ b = 2 ^ t * 2 ^ (b - t) := by rw [← Nat.pow_add]; congr 1; omega
  have e1 : (2 ^ b * B + (v - v % 2 ^ t)) * 2 ^ E = 2 ^ (E + t) * (2 ^ (b - t) * B + v / 2 ^ t) := by
    rw [hm, hp, Nat.pow_add]; ring
  have hv' : v = (v - v % 2 ^ t) + v % 2 ^ t := by have := Nat.mod_le v (2 ^ t); omega
  have e2 : (2 ^ b * B + v) * 2 ^ E = (2 ^ b * B + (v - v % 2 ^ t)) * 2 ^ E + (v % 2 ^ t) * 2 ^ E := by
    conv_lhs => rw [hv']
    ring
  have hδ : (v % 2 ^ t) * 2 ^ E < 2 ^ (E + t) :=
    calc (v % 2 ^ t) * 2 ^ E < 2 ^ t * 2 ^ E :=
          Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos t)) (Nat.two_pow_pos E)
      _ = 2 ^ (E + t) := by rw [Nat.pow_add, Nat.mul_comm]
  rw [e2, e1, dpe_div_add_small _ _ _ _ hδ hs]

/-- A list of good digits of valid length has a masked version without trailing bits, with the
same bytes and the same block value above the trailing bits. -/
theorem dpe_mask_exists (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (ds : List Nat)
    (hall : ∀ v ∈ ds, v < 2 ^ b) (hval : ds.length * b % 8 < b) :
    ∃ ds'' : List Nat, ds''.length = ds.length ∧ (∀ v ∈ ds'', v < 2 ^ b) ∧
      (trailD b true ds'').any id = false ∧ bytesD b true ds = bytesD b true ds'' ∧
      ∀ n s, ds.length ≤ n → b * (n - ds.length) + ds.length * b % 8 ≤ s →
        accW true b n ds / 2 ^ s = accW true b n ds'' / 2 ^ s := by
  rcases List.eq_nil_or_concat ds with h0 | ⟨init, v, rfl⟩
  · subst h0
    exact ⟨[], rfl, by simp, by simp [trailD, bitsD], rfl, fun _ _ _ _ => rfl⟩
  · have hlen : (init ++ [v]).length = init.length + 1 := by simp
    rw [hlen] at hval
    generalize ht : (init.length + 1) * b % 8 = t at hval
    refine ⟨init ++ [v - v % 2 ^ t], by simp, ?_, ?_, dpe_bytesD_mask b init v t ht hval, ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact hall w (by simp [hw])
      · have := hall v (by simp); omega
    · have hv : ((init.length + 1) * b % 8 < b) := by rw [ht]; exact hval
      rw [trailD_any_snoc b true init _ hv]
      simp only [ite_true, ht]
      have := Nat.div_add_mod v (2 ^ t)
      have e : v - v % 2 ^ t = 2 ^ t * (v / 2 ^ t) := by omega
      rw [e, Nat.mul_mod_right]
    · intro n s hn hs
      rw [hlen, ht] at hs
      exact dpe_accW_bytes b n init v t s (by omega) hs

theorem dpe_bytesD_lt_true (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (ds : List Nat)
    (hall : ∀ v ∈ ds, v < 2 ^ b) (hval : ds.length * b % 8 < b) : ∀ y ∈ bytesD b true ds, y < 256 := by
  obtain ⟨ds'', hl, hall'', htr, hbeq, _⟩ := dpe_mask_exists b hb1 hb2 ds hall hval
  rw [hbeq]
  exact (bytesD_encode b hb1 hb2 true ds'' hall'' (by rw [hl]; exact hval) htr (idA b)).2.2

/-- Output bytes of a final partial block with possibly nonzero trailing bits. -/
theorem dpe_tail_bytes (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (ds : List Nat)
    (hall : ∀ v ∈ ds, v < 2 ^ b) (hL : ds.length < decLen b) (hval : ds.length * b % 8 < b)
    (out : Slice Std.U8) (hol : out.length = ds.length * b / 8)
    (hw : ∀ j < out.length, (out.val[j]!).val =
      accW true b (decLen b) ds / 2 ^ (8 * ordN true (encLen b) j) % 256) :
    vals out = bytesD b true ds := by
  have hsz := block_sizes b hb1 hb2
  obtain ⟨ds'', hl, hall'', htr, hbeq, hacc⟩ := dpe_mask_exists b hb1 hb2 ds hall hval
  obtain ⟨henc, hxl, hxb⟩ := bytesD_encode b hb1 hb2 true ds'' hall'' (by rw [hl]; exact hval) htr (idA b)
  have htb := tail_block_len b hb1 hb2 ds.length hL hval
  have hxl' : (bytesD b true ds'').length ≤ encLen b := by rw [hxl, hl]; exact htb.1
  have hds'' : ds'' = encodeBlock b true (idA b) (bytesD b true ds'') := by
    rw [← encode_none_short b hb1 hb2 true (idA b) _ hxl', henc]
    conv_lhs => rw [← List.map_id ds'']
    apply List.map_congr_left; intro w hw; exact (idA_getD (hall'' w hw)).symm
  rw [hbeq]
  apply block_bytes_eq b hb1 hb2 true _ hxb hxl' ds'' hds'' out (by rw [hol, hxl, hl])
  intro j hj
  rw [hw j hj]
  congr 1
  apply hacc _ _ (by omega)
  simp only [ordN, ite_true]
  have hX := Nat.div_add_mod (ds.length * b) 8
  have e : b * (decLen b - ds.length) + b * ds.length = b * decLen b := by
    rw [← Nat.mul_add]; congr 1; omega
  have e2 : b * ds.length = ds.length * b := Nat.mul_comm _ _
  rw [hol] at hj
  have := hsz.1
  omega

/-! ## The block loop and `decode_mut_a` with a tail given by its bytes -/

def dpe_mutPostT (b : Nat) (msb : Bool) (ds : List Nat) (K n2 : Nat) (x : List Nat) (outLen : Nat)
    (res : core.result.Result Unit Std.Usize × Slice Std.U8) : Prop :=
  (∀ j, ds.findIdx? (badD b) = some j →
    ∃ u : Std.Usize, res.1 = core.result.Result.Err u ∧ u.val = j ∧
      (vals res.2).take (encLen b * K) = x.take (encLen b * K)) ∧
  (ds.findIdx? (badD b) = none →
    res.1 = core.result.Result.Ok () ∧ (vals res.2).take (encLen b * K) = x.take (encLen b * K) ∧
    (K = n2 → x.length = outLen →
      x.drop (encLen b * K) = bytesD b msb (ds.drop (decLen b * K)) → vals res.2 = x))

theorem dpe_mut_loop_genT (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (hmsb : msb = true)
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
      dpe_mutPostT bit.val msb (digits vt input) K n2.val x output.length res ⦄ := by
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
          subst hmsb
          have hallt : ∀ v ∈ digits vt sIn, v < 2 ^ bit.val := (findIdx_none_iff _ _).mp hfb
          have hdsl' : (digits vt sIn).length = input.length - decLen bit.val * n2.val := by
            rw [digits_length, hsInl']
          have hs2b := dpe_tail_bytes bit.val hb1 hb2 (digits vt sIn) hallt (by rw [hdsl']; exact tl1)
            (by rw [hdsl', tl3]; exact hval) s2 (by rw [hs2l, hdsl', hsOutl', ho, tl2])
            (by rw [hs2l]; exact hs2w)
          have hs2 : vals s2 = x.drop (encLen bit.val * n2.val) := by rw [hs2b, hdsIn, ← hdrop]
          rw [hvb, setSlice_full _ _ _ (by rw [hs2, vals_length, hl', hxd, hsOutl']; omega), hp', hs2,
            List.take_append_drop]
  · exact ⟨hre, hrs, hol, hg, hpre⟩

/-! ## `decode_mut_a` and `check_trail_a` on arbitrary digits -/

theorem dpe_mut_a_genT (bit : Std.Usize) (msb : Bool) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) (hmsb : msb = true)
    (input output : Slice Std.U8) (hval : input.length * bit.val % 8 < bit.val)
    (ho : output.length = input.length * bit.val / 8) (hl : input.length ≤ Usize.max / 8)
    (x : List Nat) (hx : ∀ y ∈ x, y < 256) (K : Nat)
    (hK : K ≤ input.length / decLen bit.val) (hxK : encLen bit.val * K ≤ x.length)
    (hblk : ∀ i < K, ((digits vt input).drop (decLen bit.val * i)).take (decLen bit.val) =
        encodeBlock bit.val msb (idA bit.val) ((x.drop (encLen bit.val * i)).take (encLen bit.val))) :
    adapted.decode_mut_a bit msb vt input output ⦃ res =>
      dpe_mutPostT bit.val msb (digits vt input) K (input.length / decLen bit.val) x output.length res ⦄ := by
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
  have := dpe_mut_loop_genT bit msb vt hb1 hb2 hmsb input output hval ho x hx K i3 i4 i6 i3_post i4_post
    hn2 (by rw [hn2]; exact hK) hxK hblk { start := 0#usize, «end» := i6 } output rfl (by simp) rfl
    (by simp) (by simp)
  rw [hn2] at this
  exact this


/-! ## `decode_base_mut_a` with `msb = true`, `ctb = false` -/

set_option maxHeartbeats 800000 in
theorem dpe_baseSpec_false (bit : Std.Usize) (vt : Std.Array Std.U8 256#usize)
    (hb1 : 1 ≤ bit.val) (hb2 : bit.val ≤ 6) : dpe_BaseSpec bit true false vt := by
  intro input output hval ho hl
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
    obtain ⟨hxb, hxlen, hblk⟩ := prefix_setup bit.val hb1 hb2 true (digits vt input) (j / decLen bit.val)
      (by omega) (fun k hk => hjgood k (by omega))
    step with (decode_mut_a_gen bit true vt hb1 hb2 input output hval ho hl _ hxb _ hKn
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
    generalize hN : input.length / decLen bit.val = N at tl1 tl2 tl3 tl4
    have hdsN : ((digits vt input).take (decLen bit.val * N)).length = decLen bit.val * N := by
      rw [List.length_take, hdl]; omega
    obtain ⟨hxb, hxlen, hblk⟩ := prefix_setup bit.val hb1 hb2 true (digits vt input) N
      (by rw [hdl]; exact tl4)
      (fun k hk => by
        rw [list_getElem!_eq _ _ (by rw [hdl]; omega)]
        exact hall _ (List.getElem_mem _))
    have hdrl : ((digits vt input).drop (decLen bit.val * N)).length = input.length - decLen bit.val * N := by
      rw [List.length_drop, hdl]
    have hallt : ∀ v ∈ (digits vt input).drop (decLen bit.val * N), v < 2 ^ bit.val :=
      fun v hv => hall v (List.mem_of_mem_drop hv)
    have hxsplit : bytesD bit.val true (digits vt input) =
        bytesD bit.val true ((digits vt input).take (decLen bit.val * N)) ++
          bytesD bit.val true ((digits vt input).drop (decLen bit.val * N)) := by
      conv_lhs => rw [← List.take_append_drop (decLen bit.val * N) (digits vt input)]
      exact dpe_bytesD_append bit.val hb1 hb2 true _ _ N hdsN
    have hx : ∀ y ∈ bytesD bit.val true (digits vt input), y < 256 := by
      rw [hxsplit]; intro y hy
      rcases List.mem_append.mp hy with hy | hy
      · exact hxb y hy
      · exact dpe_bytesD_lt_true bit.val hb1 hb2 _ hallt (by rw [hdrl, tl3]; exact hval) y hy
    have hxl : (bytesD bit.val true (digits vt input)).length = output.length := by
      rw [dpe_bytesD_length, hdl, ho]
    have hblk' : ∀ i < N, ((digits vt input).drop (decLen bit.val * i)).take (decLen bit.val) =
        encodeBlock bit.val true (idA bit.val)
          (((bytesD bit.val true (digits vt input)).drop (encLen bit.val * i)).take (encLen bit.val)) := by
      intro i hi
      rw [hblk i hi, hxsplit]
      congr 1
      have : encLen bit.val * (i + 1) ≤ encLen bit.val * N := Nat.mul_le_mul_left _ hi
      rw [Nat.mul_succ] at this
      rw [List.drop_append_of_le_length (by rw [hxlen]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hxlen]; omega)]
    have hdrop : (bytesD bit.val true (digits vt input)).drop (encLen bit.val * N) =
        bytesD bit.val true ((digits vt input).drop (decLen bit.val * N)) := by
      rw [hxsplit, List.drop_append_of_le_length (by rw [hxlen]), hxlen, List.drop_self, List.nil_append]
    step with (dpe_mut_a_genT bit true vt hb1 hb2 rfl input output hval ho hl _ hx N (by rw [hN])
      (by rw [hxl, ho]; exact enc_le_out bit.val hb1 hb2 _ _ tl4) hblk') as ⟨r1, out1, hpost⟩
    obtain ⟨hs, hn⟩ := hpost
    simp only at hs hn
    obtain ⟨hok, _, hfull⟩ := hn hfi
    have hout := hfull hN.symm hxl hdrop
    rw [hok]
    erw [map_err_ok_eq]
    rw [bind_ok, branch_ok_eq, bind_ok]
    step with (check_trail_a_gen bit true false vt hb1 hb2 input hval hl hall) as ⟨r3, h3⟩
    rw [h3]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    erw [map_err_ok_eq]
    rw [bind_ok, branch_ok_eq, bind_ok]
    simp only [WP.spec_ok]
    refine ⟨fun j hj => (by rw [hfi] at hj; cases hj), fun _ h => (by simp at h),
      fun _ _ => ⟨_, rfl, ?_, hout⟩⟩
    rw [holv, ho]

end DataEncodingProofs
