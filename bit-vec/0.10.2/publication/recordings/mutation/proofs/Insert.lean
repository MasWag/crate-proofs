import Proofs.Push
set_option maxHeartbeats 3000000
open Aeneas Aeneas.Std Result WP

namespace bit_vec.Proofs
open bit_vec.Spec

section
universe u
variable {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)

theorem block_bit (s : List B) (j : Nat) (hj : j < s.length) (t : Nat) (ht : t < L.w) :
    (L.toNat s[j]).testBit t = bitAt L s (j * L.w + t) := by
  rw [bitAt_div_mod L _ _ _ ht, blockVal_of_lt L _ _ hj]

theorem testBit_ge_w (x : B) (t : Nat) (ht : L.w ≤ t) : (L.toNat x).testBit t = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (toNat_lt L x) (Nat.pow_le_pow_right (by decide) ht))

/-- The carry-propagation loop of `insert`: every block from `i0` on becomes
    `(old << 1) | carry`, i.e. the storage bits from `i0 * w` on move up by one. -/
theorem insert_loop_spec (bits : Usize) (hbits : bits.val = L.w) (S0 : alloc.vec.Vec B)
    (g : Nat → Bool) (i0 : Nat)
    (hg : ∀ k, i0 * L.w ≤ k → g k = bitAt L S0.val (k - 1))
    (cur : alloc.vec.Vec B) (carry : B) (i : Usize)
    (hinv : i0 ≤ i.val ∧ i.val ≤ S0.val.length ∧ cur.val.length = S0.val.length ∧
      (∀ k, k / L.w < i.val → bitAt L cur.val k = g k) ∧
      (∀ k, i.val ≤ k / L.w → bitAt L cur.val k = bitAt L S0.val k) ∧
      (∀ t, (L.toNat carry).testBit t = (decide (t = 0) && bitAt L S0.val (i.val * L.w - 1))))
    (s : Slice B) (hs : s.val = cur.val.drop i.val)
    (restore : Slice B → alloc.vec.Vec B)
    (hr : ∀ z, (restore z).val = cur.val.setSlice! i.val z.val) :
    BitVec.insert_loop inst bits ⟨s,0⟩ (fun x => x) carry ⦃ r =>
      (restore r.slice).val.length = S0.val.length ∧
      ∀ k, k / L.w < S0.val.length → bitAt L (restore r.slice).val k = g k ⦄ := by
  have hw := w_pos L
  unfold BitVec.insert_loop
  apply loop.spec_decr_nat (fun x => s.val.length - x.1.i)
    (fun x => ∃ (c : alloc.vec.Vec B) (j : Nat),
      (i0 ≤ j ∧ j ≤ S0.val.length ∧ c.val.length = S0.val.length ∧
      (∀ k, k / L.w < j → bitAt L c.val k = g k) ∧
      (∀ k, j ≤ k / L.w → bitAt L c.val k = bitAt L S0.val k) ∧
      (∀ t, (L.toNat x.2.2).testBit t = (decide (t = 0) && bitAt L S0.val (j * L.w - 1)))) ∧
      x.1.slice = s ∧ x.1.i ≤ s.val.length ∧ c.val.drop j = s.val.drop x.1.i ∧
      ∀ z : core.slice.iter.IterMut B, z.slice.val.length = s.val.length →
        (restore (x.2.1 z).slice).val = c.val.take j ++ z.slice.val.drop x.1.i)
  · rintro ⟨⟨s',m⟩,bk,cy⟩ ⟨c,j,⟨hj0,hjl,hcl,hdone,hrest,hcy⟩,he,hm,hd,hbk⟩
    simp only at he hm hd hbk hcy
    subst s'
    have hlen := congrArg List.length hd
    simp only [List.length_drop] at hlen
    unfold BitVec.insert_loop.body
    by_cases hlt : m < s.val.length
    · have hlt' : j < c.val.length := by omega
      let blk := s.val[m]
      have hblk : blk = c.val[j] := by
        have h := congrArg List.head? hd
        rw [List.head?_drop,List.head?_drop, List.getElem?_eq_getElem hlt',
          List.getElem?_eq_getElem hlt] at h
        exact (Option.some.inj h).symm
      simp [core.slice.iter.IteratorIterMut.next,hlt,Aeneas.Std.uncurry]
      have hb1 : bits.val - 1 < L.w := by omega
      step as ⟨i3, hi3⟩
      have hi3w : i3.val < L.w := by omega
      obtain ⟨cc, hcc, hccv⟩ := L.shr_ok blk i3 hi3w
      erw [hcc]; simp only [bind_ok]
      have h1 : (1#usize).val < L.w := by have := L.w_cases; simp; rcases this with h|h|h|h <;> omega
      obtain ⟨t1, ht1, ht1v⟩ := L.shl_ok blk 1#usize h1
      erw [ht1]; simp only [bind_ok]
      obtain ⟨t2, ht2, ht2v⟩ := L.bitor_ok t1 cy
      rw [ht2]; simp only [bind_ok]
      let c' : alloc.vec.Vec B := ⟨c.slice.setAtNat j t2⟩
      have hback : c'.val = c.val.set j t2 := by simp [c',alloc.vec.Vec.val,Slice.setAtNat]
      -- bits of the old block
      have hold : ∀ u, u < L.w → (L.toNat blk).testBit u = bitAt L S0.val (j * L.w + u) := by
        intro u hu
        rw [hblk, block_bit L _ _ hlt' u hu, hrest _ (by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt hu]; omega)]
      have hnew : ∀ u, (L.toNat t2).testBit u =
          (decide (u < L.w) && (if u = 0 then bitAt L S0.val (j * L.w - 1) else bitAt L S0.val (j * L.w + u - 1))) := by
        intro u
        rw [ht2v, Nat.testBit_or, ht1v, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hcy]
        simp only [show (1#usize).val = 1 by rfl]
        by_cases hu : u < L.w
        · by_cases hu0 : u = 0
          · subst hu0; simp [hu]
          · have := hold (u - 1) (by omega)
            simp [hu, hu0, show 1 ≤ u by omega, this, show j * L.w + (u - 1) = j * L.w + u - 1 by omega]
        · have hu0 : u ≠ 0 := by omega
          simp [hu, hu0]
      apply (spec_ok _).mpr
      refine ⟨⟨c',j+1,by omega, by omega, by rw [hback]; simp [hcl], ?_, ?_, ?_,
        rfl, hlt, ?_, ?_⟩, by dsimp; omega⟩
      · intro k hk
        rw [hback]
        rw [bitAt_set L _ _ _ hlt']
        split
        · rename_i hkj
          have hkm : k % L.w < L.w := Nat.mod_lt _ hw
          have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
          rw [hnew]
          have hge : i0 * L.w ≤ k := by
            have : i0 * L.w ≤ j * L.w := Nat.mul_le_mul_right _ hj0
            rw [← hkj] at this; omega
          rw [hg k hge]
          by_cases hk0 : k % L.w = 0
          · have : k - 1 = j * L.w - 1 := by rw [← hkj]; omega
            simp [hk0, this, hw]
          · have : k - 1 = j * L.w + k % L.w - 1 := by rw [← hkj]; omega
            simp [hkm, hk0, this]
        · rename_i hkj; exact hdone k (by omega)
      · intro k hk
        rw [hback]
        rw [bitAt_set L _ _ _ hlt', ite_eq_right (by omega)]
        exact hrest k (by omega)
      · intro t
        rw [hccv, Nat.testBit_shiftRight, hi3, hbits]
        by_cases ht : t = 0
        · subst ht
          rw [hold _ (by omega)]
          simp only [Nat.add_zero, decide_true, Bool.true_and]
          congr 1; rw [Nat.add_mul, Nat.one_mul]; omega
        · rw [testBit_ge_w L _ _ (by omega)]; simp [ht]
      · rw [hback,List.drop_set_of_lt (by omega)]
        simpa only [List.drop_drop] using congrArg (List.drop 1) hd
      · intro z hz
        simp only
        rw [hbk _ (by simp [Slice.setAtNat,hz]), hback]
        simp only [Slice.setAtNat, Slice.from_val]
        rw [List.take_succ_eq_append_getElem (by simpa using hlt'),
          List.take_set_of_le (by omega), List.getElem_set_self, List.append_assoc,
          List.singleton_append, List.drop_eq_getElem_cons (by simpa [hz] using hlt),
          List.getElem_set_self, List.drop_set_of_lt (by omega)]
    · simp [core.slice.iter.IteratorIterMut.next,hlt,Aeneas.Std.uncurry]
      have h := hbk ⟨s,m⟩ rfl
      simp only [List.take_of_length_le (show c.val.length ≤ j by omega),
        List.drop_eq_nil_of_le (show s.val.length ≤ m by omega),List.append_nil] at h
      rw [h]
      exact ⟨hcl, fun k hk => hdone k (by omega)⟩
  · refine ⟨cur,i.val,hinv,rfl,Nat.zero_le _,by simp [hs],?_⟩
    intro z hz
    have hz' : z.slice.val.length = cur.val.length - i.val := by rw [hz,hs,List.length_drop]
    simp only [hr, List.setSlice!, Nat.min_eq_left hz'.le, List.take_length,
      List.drop_eq_nil_of_le (show cur.val.length ≤ i.val + z.slice.val.length by omega),
      List.append_nil, List.drop_zero]

theorem testBit_low_ones (m t : Nat) : (2 ^ m - 1).testBit t = decide (t < m) := by
  rw [Nat.testBit_two_pow_sub_one]

/-- Bit `k` after inserting `bit` at `at_` into the bit function `old`. -/
def insBit (old : Nat → Bool) (at_ : Nat) (bit : Bool) (k : Nat) : Bool :=
  if k < at_ then old k else if k = at_ then bit else old (k - 1)

theorem insert_eq (v : BitVec B) (hv : Valid L v) (at_ : Usize) (bit : Bool)
    (hat : at_.val ≤ v.nbits.val) (hmax : v.nbits.val + 1 ≤ Usize.max) :
    ∃ v', BitVec.insert inst v at_ bit = ok v' ∧ Valid L v' ∧
      model L v' = (model L v).insertIdx at_.val bit := by
  have hw := w_pos L
  have hv' := (valid_iff L v).1 hv
  suffices hs : spec (BitVec.insert inst v at_ bit)
      (fun v' => Valid L v' ∧ model L v' = (model L v).insertIdx at_.val bit) from spec_iff_exists.1 hs
  unfold BitVec.insert BitVec.ensure_invariant
  have hatle : at_ ≤ v.nbits := by scalar_tac
  simp only [hatle, ite_true, bind_ok, bits_eq L]
  have hbnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  have hbw : (bitsU L).val = L.w := bitsU_val L
  step as ⟨lbb, hlbb⟩
  step as ⟨ba, hba⟩
  step as ⟨bt, hbt⟩
  have hbav : ba.val = at_.val / L.w := by rw [hba, hbw]
  have hbtv : bt.val = at_.val % L.w := by rw [hbt, hbw]
  have hbtw : bt.val < L.w := by rw [hbtv]; exact Nat.mod_lt _ hw
  -- storage with room for one more bit
  apply spec_bind (Pₘ := fun (S0 : alloc.vec.Vec B) => S0.val.length = blocksFor L.w (v.nbits.val + 1) ∧
      ∀ k, bitAt L S0.val k = bitAt L v.storage.val k)
  · split
    · rename_i h0
      have h0' : v.nbits.val % L.w = 0 := by rw [← hbw, ← hlbb]; scalar_tac
      simp only [zero_eq L, bind_ok]
      have hpl : v.storage.val.length < Usize.max := by
        have : v.storage.val.length ≤ v.nbits.val := by
          rw [hv'.1]; unfold blocksFor; rcases L.w_cases with h|h|h|h <;> rw [h] <;> omega
        omega
      step as ⟨S0, hS0⟩
      refine ⟨?_, fun k => ?_⟩
      · rw [hS0, List.length_append, hv'.1]; simp; unfold blocksFor
        rcases L.w_cases with h|h|h|h <;> rw [h] at h0' ⊢ <;> omega
      · rw [hS0]
        by_cases hk : k / L.w < v.storage.val.length
        · exact bitAt_append_of_lt L _ _ _ hk
        · have hn : v.storage.val[k / L.w]? = none := List.getElem?_eq_none (by omega)
          unfold bitAt blockVal
          rw [hn, List.getElem?_append_right (by omega)]
          by_cases hk2 : k / L.w - v.storage.val.length = 0
          · rw [hk2]; simp
          · rw [List.getElem?_eq_none (by simp; omega)]
    · rename_i h0
      have h0' : v.nbits.val % L.w ≠ 0 := by intro h; apply h0; rw [← hbw] at h; scalar_tac
      apply (spec_ok _).mpr
      refine ⟨?_, fun k => rfl⟩
      rw [hv'.1]; unfold blocksFor
      rcases L.w_cases with h|h|h|h <;> rw [h] at h0' ⊢ <;> omega
  intro S0 ⟨hS0l, hS0b⟩
  step as ⟨n1, hn1⟩
  have hbal : ba.val < S0.val.length := by
    rw [hS0l, hbav]; exact div_lt_blocksFor L _ _ (by omega)
  have hbal' : ba.val < S0.length := hbal
  step as ⟨t, ht⟩
  have htb : ∀ u, u < L.w → (L.toNat t).testBit u = bitAt L v.storage.val (ba.val * L.w + u) := by
    intro u hu; rw [ht, block_bit L _ _ hbal u hu, hS0b]
  step as ⟨i2, hi2⟩
  have hi2w : i2.val < L.w := by rw [hi2, hbw]; omega
  obtain ⟨carry, hc, hcv⟩ := L.shr_ok t i2 hi2w
  rw [hc]; simp only [bind_ok, one_eq L]
  obtain ⟨t2, ht2, ht2v⟩ := L.shl_ok (oneB L) bt hbtw
  rw [ht2]; simp only [bind_ok]
  have ht2' := shl_one_toNat L bt hbtw t2 ht2v
  obtain ⟨msk, hmsk, hmskv⟩ := L.sub_ok t2 (oneB L) (by rw [ht2', toNat_oneB]; exact Nat.one_le_two_pow)
  rw [hmsk]; simp only [bind_ok]
  have hmskv' : L.toNat msk = 2 ^ bt.val - 1 := by rw [hmskv, ht2', toNat_oneB]
  -- the set bit
  apply spec_bind (Pₘ := fun (t3 : B) => L.toNat t3 = if bit then 1 else 0)
  · cases bit
    · simp [zero_eq L]
    · simp
  intro t3 ht3
  have ht3b : L.toNat t3 ≤ 1 := by rw [ht3]; split <;> omega
  obtain ⟨sb, hsb, hsbv⟩ := L.shl_ok t3 bt hbtw
  rw [hsb]; simp only [bind_ok]
  simp only [and_eq L, not_eq L, or_eq L, bind_ok]
  have h1 : (1#usize).val < L.w := by have := L.w_cases; simp; rcases this with h|h|h|h <;> omega
  obtain ⟨t7, ht7, ht7v⟩ := L.shl_ok (andB L t (notB L msk)) 1#usize h1
  rw [ht7]; simp only [bind_ok]
  step as ⟨o, back, _, hback⟩
  have hbal2 : ba < alloc.vec.Vec.len (back (orB L (orB L (andB L t msk) t7) sb)) := by
    have : (back (orB L (orB L (andB L t msk) t7) sb)).val.length = S0.val.length := by rw [hback]; simp
    scalar_tac
  step as ⟨i4, hi4⟩
  -- the new block bits
  have hat : at_.val = ba.val * L.w + bt.val := by
    rw [hbav, hbtv, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
  have ht3t : ∀ x, (L.toNat t3).testBit x = (decide (x = 0) && bit) := by
    intro x; rw [ht3]
    cases bit
    · simp
    · simp only [ite_true]; rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [eq_comm]
  have hnewb : ∀ u, u < L.w → (L.toNat (orB L (orB L (andB L t msk) t7) sb)).testBit u =
      insBit (bitAt L v.storage.val) at_.val bit (ba.val * L.w + u) := by
    intro u hu
    rw [toNat_orB, Nat.testBit_or, toNat_orB, Nat.testBit_or, toNat_andB, Nat.testBit_and, hmskv',
      testBit_low_ones, ht7v, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, toNat_andB, Nat.testBit_and,
      testBit_notB, hmskv', testBit_low_ones, hsbv, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, ht3t]
    simp only [show (1#usize).val = 1 by rfl]
    unfold insBit
    by_cases hlt : u < bt.val
    · have h2 : ba.val * L.w + u < at_.val := by omega
      simp [hlt, hu, h2, htb u hu, show ¬ bt.val ≤ u by omega]
      intro _ _ _; omega
    · by_cases heq : u = bt.val
      · subst heq
        have h2 : ¬ ba.val * L.w + bt.val < at_.val := by omega
        have h3 : ba.val * L.w + bt.val = at_.val := by omega
        simp [hu, h3]
        intro _ _; omega
      · have h2 : ¬ ba.val * L.w + u < at_.val := by omega
        have h3 : ba.val * L.w + u ≠ at_.val := by omega
        have h4 := htb (u - 1) (by omega)
        simp [hlt, hu, h2, h3, show 1 ≤ u by omega, show u - 1 < L.w by omega, show ¬ u - 1 < bt.val by omega,
          show bt.val ≤ u by omega, show u - bt.val ≠ 0 by omega, h4,
          show ba.val * L.w + (u - 1) = ba.val * L.w + u - 1 by omega]
  have hset : (back (orB L (orB L (andB L t msk) t7) sb)).val =
      S0.val.set ba.val (orB L (orB L (andB L t msk) t7) sb) := by rw [hback]; simp
  step as ⟨s, restore, hs, hlen, hrestore⟩
  simp only [MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    core.slice.Slice.iter_mut, bind_ok, Aeneas.Std.uncurry]
  apply spec_bind (insert_loop_spec L (bitsU L) hbw S0 (insBit (bitAt L v.storage.val) at_.val bit)
    (ba.val + 1) ?hg (back (orB L (orB L (andB L t msk) t7) sb)) carry i4 ?hinv s hs restore hrestore)
  case hg =>
    intro k hk
    have h1 : ¬ k < at_.val := by rw [Nat.add_mul, Nat.one_mul] at hk; omega
    have h2 : k ≠ at_.val := by rw [Nat.add_mul, Nat.one_mul] at hk; omega
    unfold insBit; rw [ite_eq_right h1, ite_eq_right h2, hS0b]
  case hinv =>
    refine ⟨by omega, by omega, by rw [hset]; simp, ?_, ?_, ?_⟩
    · intro k hk
      rw [hset, bitAt_set L _ _ _ hbal]
      split
      · rename_i hkb
        have hkm : k % L.w < L.w := Nat.mod_lt _ hw
        have hkk : k / L.w * L.w + k % L.w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k L.w
        rw [hnewb _ hkm]; congr 1; rw [← hkb]; exact hkk
      · rename_i hkb
        have hklt : k / L.w < ba.val := by omega
        have : k < at_.val := by
          have := (Nat.div_lt_iff_lt_mul hw).1 hklt; omega
        unfold insBit; simp [this, hS0b]
    · intro k hk
      rw [hset, bitAt_set L _ _ _ hbal, ite_eq_right (by omega)]
    · intro t'
      rw [hcv, Nat.testBit_shiftRight, hi2, hbw]
      by_cases ht' : t' = 0
      · subst ht'
        rw [Nat.add_zero, htb _ (by omega), hS0b]
        simp only [decide_true, Bool.true_and]
        congr 1; rw [hi4, Nat.add_mul, Nat.one_mul]; omega
      · rw [testBit_ge_w L _ _ (by omega)]; simp [ht']
  intro it ⟨hrl, hrb⟩
  apply (spec_ok _).mpr
  have hn1v : n1.val = v.nbits.val + 1 := hn1
  have hbits : ∀ k, bitAt L (restore it.slice).val k = if k < v.nbits.val + 1 then insBit (bitAt L v.storage.val) at_.val bit k else false := by
    intro k
    by_cases hk : k / L.w < S0.val.length
    · rw [hrb k hk]
      split
      · rfl
      · unfold insBit
        simp [show ¬ k < at_.val by omega, show k ≠ at_.val by omega]
        exact hv'.2 _ (by omega)
    · rw [bitAt_ge_len L _ _ (by rw [hrl]; have := (Nat.le_div_iff_mul_le hw).1 (by omega : S0.val.length ≤ k / L.w); omega)]
      have : ¬ k < v.nbits.val + 1 := by
        intro h; apply hk; rw [hS0l]; exact div_lt_blocksFor L _ _ h
      simp [this]
  refine ⟨?_, ?_⟩
  · rw [valid_iff]
    refine ⟨by simp only []; rw [hrl, hS0l, hn1v], fun k hk => ?_⟩
    simp only [] at hk; rw [hn1v] at hk
    rw [hbits]; simp [show ¬ k < v.nbits.val + 1 by omega]
  · apply model_ext L _ _ (by simp [List.length_insertIdx, hat, hn1v]; omega)
    intro k hk
    simp only [] at hk; rw [hn1v] at hk
    simp only []
    rw [hbits, ite_eq_left hk, List.getElem_insertIdx]
    unfold insBit
    split
    · rename_i h; rw [model_getElem]
    · split
      · rfl
      · rw [model_getElem]

end
theorem usize_add_overflow (x y : Usize) (h : Usize.max < x.val + y.val) :
    (x + y : Result Usize) = fail .integerOverflow := by
  have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by rw [Usize.max_def]; simp [Usize.numBits]
  have hp : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
  have h' : 2 ^ System.Platform.numBits ≤ x.val + y.val := by omega
  simp only [HAdd.hAdd, Add.add, UScalar.add, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption]
  split
  · rename_i hc; exfalso; simp [UScalar.check_bounds] at hc; obtain ⟨hc, _⟩ := hc
    simp only [HAdd.hAdd, Add.add] at h'; omega
  · rfl

theorem insert_overflow {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst) (v : BitVec B) (at_ : Usize)
    (bit : Bool) (hat : at_.val ≤ v.nbits.val) (h : v.nbits.val = Usize.max) :
    BitVec.insert inst v at_ bit = fail .integerOverflow := by
  have hw := w_pos L
  unfold BitVec.insert BitVec.ensure_invariant
  have hatle : at_ ≤ v.nbits := by scalar_tac
  simp only [hatle, ite_true, bind_ok, bits_eq L]
  have hnz : (bitsU L).val ≠ 0 := by simp [hw.ne']
  obtain ⟨r, hr, hrv⟩ := spec_iff_exists.1 (Usize.rem_spec v.nbits hnz)
  have hodd : v.nbits.val % L.w ≠ 0 := by
    rw [h]
    rcases Usize.bounds_eq with hm|hm <;> rw [hm] <;>
      rcases L.w_cases with hw'|hw'|hw'|hw' <;> rw [hw'] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]
  have hr0 : ¬ r = 0#usize := by
    intro h0; apply hodd; rw [bitsU_val] at hrv; rw [← hrv]; scalar_tac
  rw [hr]; simp only [bind_ok]
  obtain ⟨q, hq, _⟩ := spec_iff_exists.1 (Usize.div_spec at_ hnz)
  rw [hq]; simp only [bind_ok]
  obtain ⟨m, hm, _⟩ := spec_iff_exists.1 (Usize.rem_spec at_ hnz)
  rw [hm]; simp only [bind_ok, hr0, ite_false]
  rw [usize_add_overflow _ _ (by simp; omega)]
  simp


theorem insert_oob {B : Type u} {inst : BitBlock B} (v : BitVec B) (at_ : Usize)
    (bit : Bool) (hat : v.nbits.val < at_.val) :
    BitVec.insert inst v at_ bit = fail .panic := by
  have hn : ¬ at_ ≤ v.nbits := by scalar_tac
  rw [BitVec.insert, ite_eq_right hn]
  simp only [core.fmt.rt.Argument.new_display,Aeneas.Std.core.fmt.Arguments.new]
  erw [bind_ok,bind_ok,bind_ok]

theorem insert_spec {B : Type u} {inst : BitBlock B} (L : LawfulBlock inst)
    (v : BitVec B) (hv : Valid L v) (at_ : Usize) (bit : Bool) :
    (at_.val ≤ v.nbits.val → v.nbits.val < Usize.max →
      ∃ v', BitVec.insert inst v at_ bit = ok v' ∧ Valid L v' ∧
        model L v' = (model L v).insertIdx at_.val bit) ∧
    (v.nbits.val < at_.val → BitVec.insert inst v at_ bit = fail .panic) ∧
    (at_.val ≤ v.nbits.val → v.nbits.val = Usize.max →
      BitVec.insert inst v at_ bit = fail .integerOverflow) :=
  ⟨insert_eq L v hv at_ bit, insert_oob v at_ bit, insert_overflow L v at_ bit⟩

end bit_vec.Proofs
