import Proofs.Bytes

/-! # `from_bytes_general` (adapted) -/

open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

/-- Bit `k` of a byte sequence in the documented order (most significant bit of
    each byte first); `false` past the end. -/
def bbit (bytes : List U8) (k : Nat) : Bool :=
  match bytes[k / 8]? with
  | some b => b.val.testBit (7 - k % 8)
  | none => false

theorem bbit_cons (b : U8) (bs : List U8) (j : Nat) :
    bbit (b :: bs) (8 + j) = bbit bs j := by
  unfold bbit
  rw [show (8 + j) / 8 = j / 8 + 1 by omega, show (8 + j) % 8 = j % 8 by omega]
  simp

theorem flatMap_byteBits (bytes : List U8) :
    bytes.flatMap (fun b => byteBits b.val) = (List.range (bytes.length * 8)).map (bbit bytes) := by
  induction bytes with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, ih, List.length_cons, show (bs.length + 1) * 8 = 8 + bs.length * 8 by ring,
      List.range_add, List.map_append, List.map_map]
    have h1 : byteBits b.val = (List.range 8).map (bbit (b :: bs)) := by
      unfold byteBits; apply List.map_congr_left; intro k hk
      simp only [List.mem_range] at hk
      unfold bbit; rw [show k / 8 = 0 by omega, show k % 8 = k by omega]; simp
    have h2 : (List.range (bs.length * 8)).map (bbit bs) =
        (List.range (bs.length * 8)).map (bbit (b :: bs) ∘ fun x => 8 + x) := by
      apply List.map_congr_left; intro j _
      simp only [Function.comp]; rw [bbit_cons]
    rw [h1, h2]

theorem bbit_ge (bytes : List U8) (k : Nat) (h : bytes.length * 8 ≤ k) : bbit bytes k = false := by
  unfold bbit; rw [List.getElem?_eq_none (by omega)]

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

noncomputable def fromByteB (b : U8) : B := Classical.choose (L.from_byte_ok b)
theorem from_byte_eq (b : U8) : inst.from_byte b = ok (fromByteB L b) := (Classical.choose_spec (L.from_byte_ok b)).1
@[simp] theorem toNat_fromByteB (b : U8) : L.toNat (fromByteB L b) = b.val := (Classical.choose_spec (L.from_byte_ok b)).2

theorem w_eq_bytes : L.w / 8 * 8 = L.w := by rcases L.w_cases with h|h|h|h <;> omega

/-- One step of the byte accumulation: OR the reversed byte `r` in at byte
    position `idx` (`idx * 8 < w`). -/
theorem accum_step (acc : B) (byte : U8) (idx : Usize) (hidx : idx.val * 8 + 8 ≤ L.w) (i6 : Usize)
    (hi6 : i6.val = idx.val * 8) :
    (do
      let i5 ← adapted.reverse_bits_adapted byte
      let t ← inst.from_byte i5
      let t1 ← inst.coreopsbitShlSelfUsizeSelfInst.shl t i6
      inst.coreopsbitBitOrAssignInst.bitor_assign acc t1) ⦃ acc1 =>
      ∀ s, (L.toNat acc1).testBit s = ((L.toNat acc).testBit s ||
        (decide (idx.val * 8 ≤ s) && decide (s < idx.val * 8 + 8) && byte.val.testBit (7 - (s - idx.val * 8)))) ⦄ := by
  obtain ⟨r, hr, hrv⟩ := reverse_bits_eq byte
  rw [hr]; simp only [bind_ok, from_byte_eq L]
  have hlt : i6.val < L.w := by omega
  obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok (fromByteB L r) i6 hlt
  rw [ht1]; simp only [bind_ok]
  obtain ⟨a, ha, hav⟩ := L.bitor_assign_ok acc t1
  rw [ha]; apply (spec_ok _).mpr
  intro s
  rw [hav, Nat.testBit_or, ht1v, toNat_fromByteB, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hrv, hi6]
  congr 1
  by_cases h1 : idx.val * 8 ≤ s
  · by_cases h2 : s < idx.val * 8 + 8
    · simp [h1, h2, show s < L.w by omega, show s - idx.val * 8 < 8 by omega]
    · simp [h1, h2, show ¬ s - idx.val * 8 < 8 by omega]
  · simp [h1]

theorem fb_inner_spec (bytes : Slice U8) (bpb : Usize) (hbpb : bpb.val = L.w / 8) (j : Usize)
    (hj : (j.val + 1) * bpb.val ≤ bytes.val.length) :
    adapted.BitVec.from_bytes_general_adapted_loop0_loop0 inst bpb bytes j (zeroB L) 0#usize ⦃ acc =>
      ∀ s, (L.toNat acc).testBit s = (decide (s < L.w) && bbit bytes.val (j.val * L.w + s)) ⦄ := by
  have hw8 := w_eq_bytes L
  have hwpos := w_pos L
  unfold adapted.BitVec.from_bytes_general_adapted_loop0_loop0
  apply loop.spec_decr_nat (fun (x : B × Usize) => bpb.val - x.2.val)
    (fun x => x.2.val ≤ bpb.val ∧ ∀ s, (L.toNat x.1).testBit s = (decide (s < x.2.val * 8) && bbit bytes.val (j.val * L.w + s)))
  · intro x hx
    obtain ⟨acc, idx⟩ := x
    simp only at hx
    obtain ⟨hidx, hinv⟩ := hx
    unfold adapted.BitVec.from_bytes_general_adapted_loop0_loop0.body
    by_cases hlt : idx < bpb
    · simp only [hlt, ite_true]
      have hlt' : idx.val < bpb.val := by scalar_tac
      have hjb : j.val * bpb.val + bpb.val ≤ bytes.val.length := by rw [Nat.succ_mul] at hj; exact hj
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      obtain ⟨r, hr, hrv⟩ := reverse_bits_eq i4
      rw [hr]; simp only [bind_ok, from_byte_eq L]
      have hbpb8 : bpb.val ≤ 8 := by rw [hbpb]; have := w_le L; omega
      have : idx.val * 8 ≤ 64 := by omega
      step as ⟨i6, hi6⟩
      have hsh : i6.val < L.w := by
        have : idx.val * 8 + 8 ≤ bpb.val * 8 := by omega
        rw [hbpb, hw8] at this; omega
      obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok (fromByteB L r) i6 hsh
      rw [ht1]; simp only [bind_ok]
      obtain ⟨a1, ha1, ha1v⟩ := L.bitor_assign_ok acc t1
      rw [ha1]; simp only [bind_ok]
      step as ⟨idx1, hidx1⟩
      refine ⟨by omega, ?_, by omega⟩
      intro s
      rw [ha1v, Nat.testBit_or, ht1v, toNat_fromByteB, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hrv, hi6, hinv, hidx1]
      have hjw : j.val * L.w = 8 * (j.val * bpb.val) := by
        rw [hbpb]; (conv_lhs => rw [← hw8]); ring
      by_cases h1 : idx.val * 8 ≤ s
      · by_cases h2 : s < idx.val * 8 + 8
        · have hbb : bbit bytes.val (j.val * L.w + s) = i4.val.testBit (7 - (s - idx.val * 8)) := by
            unfold bbit
            rw [hjw, show (8 * (j.val * bpb.val) + s) / 8 = i3.val by rw [hi3, hi2]; omega,
              show (8 * (j.val * bpb.val) + s) % 8 = s - idx.val * 8 by omega,
              List.getElem?_eq_getElem (by rw [hi3, hi2]; omega), hi4]
          have hsw : s < L.w := by
            have : idx.val * 8 + 8 ≤ bpb.val * 8 := by omega
            rw [hbpb, hw8] at this; omega
          simp [h1, h2, hsw, hbb, show ¬ s < idx.val * 8 by omega, show s < (idx.val + 1) * 8 by omega,
            show s - idx.val * 8 < 8 by omega]
        · simp [h1, h2, show ¬ s < idx.val * 8 by omega, show ¬ s < (idx.val + 1) * 8 by omega,
            show ¬ s - idx.val * 8 < 8 by omega]
      · have : s < idx.val * 8 := by omega
        simp [h1, this, show s < (idx.val + 1) * 8 by omega]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : idx.val = bpb.val := by scalar_tac
      intro s; rw [hinv, this, hbpb, hw8]
  · exact ⟨by simp, fun s => by simp [toNat_zeroB]⟩

theorem fb_outer_spec (bytes : Slice U8) (bpb : Usize) (hbpb : bpb.val = L.w / 8) (cw : Usize)
    (hcw : cw.val * bpb.val ≤ bytes.val.length) (v0 : alloc.vec.Vec B) (hv0 : v0.val = []) :
    adapted.BitVec.from_bytes_general_adapted_loop0 inst bpb bytes v0 cw 0#usize ⦃ v =>
      v.val.length = cw.val ∧ ∀ j (hj : j < v.val.length) s,
        (L.toNat (v.val[j])).testBit s = (decide (s < L.w) && bbit bytes.val (j * L.w + s)) ⦄ := by
  unfold adapted.BitVec.from_bytes_general_adapted_loop0
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec B × Usize) => cw.val - x.2.val)
    (fun x => x.2.val ≤ cw.val ∧ x.1.val.length = x.2.val ∧ ∀ j (hj : j < x.1.val.length) s,
        (L.toNat (x.1.val[j])).testBit s = (decide (s < L.w) && bbit bytes.val (j * L.w + s)))
  · intro x hx
    obtain ⟨v, i1⟩ := x
    simp only at hx
    obtain ⟨hi1, hlen, hinv⟩ := hx
    unfold adapted.BitVec.from_bytes_general_adapted_loop0.body
    by_cases hlt : i1 < cw
    · simp only [hlt, ite_true, zero_eq L, bind_ok]
      have hlt' : i1.val < cw.val := by scalar_tac
      have hj : (i1.val + 1) * bpb.val ≤ bytes.val.length :=
        le_trans (Nat.mul_le_mul_right _ (by omega)) hcw
      apply spec_bind (fb_inner_spec L bytes bpb hbpb i1 hj)
      intro acc hacc
      have hpush : v.val.length < Usize.max := by
        have := cw.hBounds; scalar_tac
      step as ⟨v1, hv1⟩
      step as ⟨i2, hi2⟩
      refine ⟨by omega, by rw [hv1]; simp [hlen, hi2], ?_, by omega⟩
      intro j hj s
      have hj' : j < v.val.length + 1 := by rw [hv1] at hj; simpa using hj
      rw [List.getElem_of_eq hv1]
      by_cases hjj : j < v.val.length
      · rw [List.getElem_append_left hjj]; exact hinv j hjj s
      · have : j = v.val.length := by omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [hacc, hlen]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : i1.val = cw.val := by scalar_tac
      exact ⟨by rw [hlen, this], hinv⟩
  · exact ⟨by simp, by simp [hv0], fun j hj => by simp [hv0] at hj⟩

theorem fb_tail_spec (bytes : Slice U8) (bpb : Usize) (hbpb : bpb.val = L.w / 8) (start : Usize)
    (hst : start.val ≤ bytes.val.length) (hex : bytes.val.length - start.val < bpb.val) :
    adapted.BitVec.from_bytes_general_adapted_loop1 inst bytes (zeroB L) start 0#usize ⦃ lw =>
      ∀ s, (L.toNat lw).testBit s =
        (decide (s < (bytes.val.length - start.val) * 8) && bbit bytes.val (start.val * 8 + s)) ⦄ := by
  have hw8 := w_eq_bytes L
  unfold adapted.BitVec.from_bytes_general_adapted_loop1
  apply loop.spec_decr_nat (fun (x : B × Usize) => bytes.val.length - start.val - x.2.val)
    (fun x => start.val + x.2.val ≤ bytes.val.length ∧
      ∀ s, (L.toNat x.1).testBit s = (decide (s < x.2.val * 8) && bbit bytes.val (start.val * 8 + s)))
  · intro x hx
    obtain ⟨lw, i⟩ := x
    simp only at hx
    obtain ⟨hi, hinv⟩ := hx
    unfold adapted.BitVec.from_bytes_general_adapted_loop1.body
    step as ⟨i1, hi1⟩
    by_cases hlt : i1 < Slice.len bytes
    · simp only [hlt, ite_true]
      have hlt' : i1.val < bytes.val.length := by scalar_tac
      step as ⟨i3, hi3⟩
      obtain ⟨r, hr, hrv⟩ := reverse_bits_eq i3
      rw [hr]; simp only [bind_ok, from_byte_eq L]
      have hbpb8 : bpb.val ≤ 8 := by rw [hbpb]; have := w_le L; omega
      have : i.val * 8 ≤ 64 := by omega
      step as ⟨i5, hi5⟩
      have hsh : i5.val < L.w := by
        have : i.val * 8 + 8 ≤ bpb.val * 8 := by omega
        rw [hbpb, hw8] at this; omega
      obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok (fromByteB L r) i5 hsh
      rw [ht1]; simp only [bind_ok]
      obtain ⟨a1, ha1, ha1v⟩ := L.bitor_assign_ok lw t1
      rw [ha1]; simp only [bind_ok]
      step as ⟨i6, hi6⟩
      refine ⟨by omega, ?_, by omega⟩
      intro s
      rw [ha1v, Nat.testBit_or, ht1v, toNat_fromByteB, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hrv, hi5,
        hinv, hi6]
      by_cases h1 : i.val * 8 ≤ s
      · by_cases h2 : s < i.val * 8 + 8
        · have hbb : bbit bytes.val (start.val * 8 + s) = i3.val.testBit (7 - (s - i.val * 8)) := by
            unfold bbit
            rw [show (start.val * 8 + s) / 8 = i1.val by rw [hi1]; omega,
              show (start.val * 8 + s) % 8 = s - i.val * 8 by omega,
              List.getElem?_eq_getElem hlt', hi3]
          have hsw : s < L.w := by
            have : i.val * 8 + 8 ≤ bpb.val * 8 := by omega
            rw [hbpb, hw8] at this; omega
          simp [h1, hsw, hbb, show ¬ s < i.val * 8 by omega, show s < (i.val + 1) * 8 by omega,
            show s - i.val * 8 < 8 by omega]
        · simp [h1, h2, show ¬ s < i.val * 8 by omega, show ¬ s < (i.val + 1) * 8 by omega,
            show ¬ s - i.val * 8 < 8 by omega]
      · have : s < i.val * 8 := by omega
        simp [h1, this, show s < (i.val + 1) * 8 by omega]
    · simp only [hlt, ite_false]
      apply (spec_ok _).mpr
      have : i.val = bytes.val.length - start.val := by scalar_tac
      intro s; rw [hinv, this]
  · exact ⟨by simp; omega, fun s => by simp [toNat_zeroB]⟩

theorem fb_result (bytes : Slice U8) (S : List B) (cw extra : Nat)
    (hlen8 : bytes.val.length = cw * (L.w / 8) + extra) (hex : extra < L.w / 8)
    (hS : S.length = cw + (if extra > 0 then 1 else 0))
    (hfull : ∀ j (hj : j < cw) s, (hjS : j < S.length) →
        (L.toNat (S[j])).testBit s = (decide (s < L.w) && bbit bytes.val (j * L.w + s)))
    (hlast : extra > 0 → ∀ (hc : cw < S.length) s, (L.toNat (S[cw])).testBit s =
        (decide (s < extra * 8) && bbit bytes.val (cw * L.w + s))) :
    ∀ k, bitAt L S k = bbit bytes.val k := by
  have hw8 := w_eq_bytes L
  have hwpos := w_pos L
  intro k
  unfold bitAt
  have hk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
  have hkm : k % L.w < L.w := Nat.mod_lt _ hwpos
  have hcwW : cw * L.w = 8 * (cw * (L.w / 8)) := by (conv_lhs => rw [← hw8]); ring
  by_cases h1 : k / L.w < cw
  · rw [blockVal_of_lt L _ _ (by rw [hS]; split <;> omega), hfull _ h1 _ (by rw [hS]; split <;> omega), hk]
    simp [hkm]
  · by_cases h2 : k / L.w = cw ∧ extra > 0
    · obtain ⟨h2, h3⟩ := h2
      have hcS : cw < S.length := by rw [hS]; simp [h3]
      rw [blockVal_of_lt L _ _ (by rw [h2]; exact hcS)]
      simp only [h2]
      rw [hlast h3 hcS, ← h2, hk]
      by_cases h4 : k % L.w < extra * 8
      · simp [h4]
      · have : bytes.val.length * 8 ≤ k := by
          have : k / L.w * L.w = cw * L.w := by rw [h2]
          omega
        simp [h4, bbit_ge _ _ this]
    · rw [blockVal_of_ge L _ _ (by rw [hS]; split <;> omega)]
      have hge : bytes.val.length * 8 ≤ k := by
        have hc : cw + (if extra > 0 then 1 else 0) ≤ k / L.w := by split <;> omega
        have := (Nat.le_div_iff_mul_le hwpos).1 hc
        rw [Nat.add_mul] at this
        split at this
        · have : (L.w / 8) * 8 ≤ L.w := by omega
          omega
        · have : extra = 0 := by omega
          omega
      rw [bbit_ge _ _ hge]; simp

theorem from_bytes_general_spec (bytes : Slice U8) (h : bytes.val.length * 8 ≤ Usize.max) :
    ∃ v, adapted.BitVec.from_bytes_general_adapted inst bytes = ok v ∧ Valid L v ∧
      model L v = bytes.val.flatMap (fun b => byteBits b.val) := by
  have hwpos := w_pos L
  have hbpbpos : 0 < L.w / 8 := by rcases L.w_cases with h|h|h|h <;> omega
  suffices hs : spec (adapted.BitVec.from_bytes_general_adapted inst bytes)
      (fun v => Valid L v ∧ model L v = bytes.val.flatMap (fun b => byteBits b.val)) from
    spec_iff_exists.1 hs
  unfold adapted.BitVec.from_bytes_general_adapted
  have hcm := Usize.checked_mul_bv_spec (Slice.len bytes) 8#usize
  split at hcm
  · rename_i n hn
    obtain ⟨_, hnv, _⟩ := hcm
    simp only [lift, hn, bind_ok, core.option.Option.expect, Result.ofOption]
    apply spec_bind (with_capacity_general_spec L n)
    intro bv ⟨hbv, hbm⟩
    have hbs : bv.storage.val = [] := by
      have := (valid_iff L bv).1 hbv
      have hn0 : bv.nbits.val = 0 := by simpa using congrArg List.length hbm
      rw [hn0] at this; unfold blocksFor at this
      have : (0 + L.w - 1) / L.w = 0 := Nat.div_eq_of_lt (by omega)
      apply List.eq_nil_of_length_eq_zero; omega
    simp only [bytes_eq L, bind_ok]
    have hb : (bytesU L).val = L.w / 8 := bytesU_val L
    have hbnz : (bytesU L).val ≠ 0 := by omega
    step as ⟨cw, hcw⟩
    step as ⟨ex, hex⟩
    have hlen8 : bytes.val.length = cw.val * (L.w / 8) + ex.val := by
      rw [hcw, hex, hb]; simp only [Slice.len_val]; exact (Nat.div_add_mod' _ _).symm
    have hexlt : ex.val < L.w / 8 := by rw [hex, hb]; exact Nat.mod_lt _ (by omega)
    have hnv' : n.val = bytes.val.length * 8 := by rw [hnv]; simp
    apply spec_bind (fb_outer_spec L bytes (bytesU L) hb cw (by rw [hb]; omega) bv.storage hbs)
    intro v ⟨hvl, hvb⟩
    split
    · rename_i hpos
      have hpos' : ex.val > 0 := by clear hcw hex hlen8; scalar_tac
      simp only [zero_eq L, bind_ok]
      step as ⟨st, hst⟩
      apply spec_bind (fb_tail_spec L bytes (bytesU L) hb st (by rw [hst, hb]; omega)
        (by rw [hst, hb]; omega))
      intro lw hlw
      have hpush : v.val.length < Usize.max := by
        rw [hvl]; have : cw.val ≤ cw.val * (L.w / 8) := Nat.le_mul_of_pos_right _ hbpbpos
        omega
      step as ⟨v1, hv1⟩
      have hbits := fb_result L bytes v1.val cw.val ex.val hlen8 hexlt
        (by rw [hv1]; simp [hvl, hpos'])
        (by intro j hj s hjS
            rw [List.getElem_of_eq hv1, List.getElem_append_left (by omega)]
            exact hvb j (by omega) s)
        (by intro _ hc s
            rw [List.getElem_of_eq hv1, List.getElem_append_right (by omega)]
            simp only [hvl, Nat.sub_self, List.getElem_cons_zero]
            rw [hlw, hst, hb]
            have : bytes.val.length - cw.val * (L.w / 8) = ex.val := by omega
            rw [this, show cw.val * (L.w / 8) * 8 = cw.val * L.w by (conv_rhs => rw [← w_eq_bytes L]); ring])
      refine ⟨?_, ?_⟩
      · rw [valid_iff]
        refine ⟨?_, fun k hk => ?_⟩
        · simp only [hv1, List.length_append, hvl, List.length_singleton, hnv']
          unfold blocksFor
          rcases L.w_cases with hw|hw|hw|hw <;> simp only [hw] at hlen8 hexlt ⊢ <;> omega
        · simp only [hnv'] at hk; rw [hbits, bbit_ge _ _ hk]
      · unfold model; rw [flatMap_byteBits]; simp only [hnv']
        apply List.map_congr_left; intro k _; exact hbits k
    · rename_i hpos
      have hpos' : ex.val = 0 := by clear hcw hex hlen8; scalar_tac
      apply (spec_ok _).mpr
      have hbits := fb_result L bytes v.val cw.val ex.val hlen8 hexlt
        (by simp [hvl, hpos'])
        (by intro j hj s hjS; exact hvb j hjS s)
        (by intro h; omega)
      refine ⟨?_, ?_⟩
      · rw [valid_iff]
        refine ⟨?_, fun k hk => ?_⟩
        · simp only [hvl, hnv']
          unfold blocksFor
          rcases L.w_cases with hw|hw|hw|hw <;> simp only [hw] at hlen8 hexlt ⊢ <;> omega
        · simp only [hnv'] at hk; rw [hbits, bbit_ge _ _ hk]
      · unfold model; rw [flatMap_byteBits]; simp only [hnv']
        apply List.map_congr_left; intro k _; exact hbits k
  · exfalso; simp at hcm; omega

theorem from_bytes_general_overflow (bytes : Slice U8) (h : Usize.max < bytes.val.length * 8) :
    ∃ e, adapted.BitVec.from_bytes_general_adapted inst bytes = fail e := by
  unfold adapted.BitVec.from_bytes_general_adapted
  have hcm := Usize.checked_mul_bv_spec (Slice.len bytes) 8#usize
  split at hcm
  · exfalso; obtain ⟨h1, _⟩ := hcm; simp at h1; omega
  · rename_i hn
    exact ⟨Error.panic, by simp [lift, hn, core.option.Option.expect, Result.ofOption]⟩

end
end bit_vec.Proofs
