import Pad
open Aeneas Aeneas.Std Result bit_set BitSetModel WP
namespace BitSetProofs.Mut
inductive Op where
  | Or | And | AndNot | Xor

def mergeOp : Op → U32 → U32 → U32
  | .Or, x, y => x ||| y
  | .And, x, y => x &&& y
  | .AndNot, x, y => x &&& ~~~y
  | .Xor, x, y => x ^^^ y

def opB : Op → Bool → Bool → Bool
  | .Or, x, y => x || y
  | .And, x, y => x && y
  | .AndNot, x, y => x && !y
  | .Xor, x, y => xor x y

theorem opB_ff (op : Op) : opB op false false = false := by
  cases op <;> rfl

theorem tb_merge (op : Op) (x y : U32) (j : Nat) (hj : j < 32) :
    (mergeOp op x y).val.testBit j = opB op (x.val.testBit j) (y.val.testBit j) := by
  cases op <;> simp only [mergeOp, opB, tb_or, tb_and, tb_xor, tb_not _ _ hj]

theorem shr_zero_of_high (x : U32) (r : Nat) (hx : ∀ j, r ≤ j → x.val.testBit j = false) :
    x.val >>> r = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, hx _ (by omega)]
  simp

/-- The loop of `other_op`, over the (grown) left operand `g` and the right operand `o`. -/
theorem other_loop_spec (I : bit_vec.BitBlock U32) (h : LawfulU32 I) (op : Op)
    (g o : bit_vec.BitVec U32) (hg : Inv g) (ho : Inv o) (hge : o.nbits.val ≤ g.nbits.val)

    (fn : core.ops.function.FnMut Unit (U32 × U32) U32)
    (hf : ∀ x y, fn.call_mut () (x,y) = ok (mergeOp op x y, ()))
    {it ys} (ht : Trace (words I) it ys)
    (pad : List U32) (hlen : pad.length = g.storage.val.length)
    (hpad : ∀ k, bitAt pad k = bitAt o.storage.val k)
    (c : bit_vec.BitVec U32) (start : Nat) (hs : start ≤ pad.length)
    (hp : ys.map raw = (pad.drop start).zipIdx start)
    (hcn : c.nbits = g.nbits) (hcl : c.storage.val.length = g.storage.val.length)
    (hcb : ∀ k, k / 32 < g.storage.val.length →
        bitAt c.storage.val k = if k / 32 < start then opB op (bitAt g.storage.val k) (bitAt o.storage.val k)
          else bitAt g.storage.val k) :
    set.BitSet.other_op_loop I fn it () c ⦃ r => r.nbits = g.nbits ∧
      r.storage.val.length = g.storage.val.length ∧
      ∀ k, k / 32 < g.storage.val.length →
        bitAt r.storage.val k = opB op (bitAt g.storage.val k) (bitAt o.storage.val k) ⦄ := by
  unfold set.BitSet.other_op_loop
  have hgL := hg.len
  induction ht generalizing c start with
  | done a ha =>
    have hz := congrArg List.length hp
    simp at hz
    rw [loop.eq_1]
    change core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _ at ha
    simp only [set.BitSet.other_op_loop.body,ha,bind_ok,uncurry_apply_pair,spec_ok]
    refine ⟨hcn,hcl,?_⟩
    intro k hk
    rw [hcb k hk,ite_eq_left (by omega)]
  | @cons it p ys a ha _ ih =>
      obtain ⟨j,w⟩ := p
      have hlt : start < pad.length := by
        have hz := congrArg List.length hp
        simp at hz
        omega
      rw [List.drop_eq_getElem_cons hlt, List.zipIdx_cons, List.map_cons, List.cons.injEq] at hp
      obtain ⟨⟨hw,hj⟩,htail⟩ := (show (w = pad[start] ∧ j.val = start) ∧ _ from
        ⟨Prod.mk.inj hp.1,hp.2⟩)
      subst start
      have hltc : j.val < c.storage.val.length := by omega
      have hwv : ∀ q, q < 32 → w.val.testBit q = bitAt o.storage.val (32 * j.val + q) := by
        intro q hq
        have e1 : (32 * j.val + q) / 32 = j.val := by omega
        have e2 : (32 * j.val + q) % 32 = q := by omega
        rw [← hpad,bitAt_of_lt _ _ (by omega)]
        simp only [e1,e2,hw]
      rw [loop.eq_1]
      change core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _ at ha
      simp only [set.BitSet.other_op_loop.body,ha,bind_ok,uncurry_apply_pair,storage_eq]
      rw [sidx _ _ (by rw [deref_val]; exact hltc)]
      simp only [bind_ok, deref_val, hf, storage_mut_eq, vidxm _ _ hltc, uncurry_apply_pair]
      set nb := mergeOp op c.storage.val[j.val] w with hnb
      -- bits of the new block
      have hnbits : ∀ q, q < 32 → nb.val.testBit q =
          opB op (bitAt g.storage.val (32 * j.val + q)) (bitAt o.storage.val (32 * j.val + q)) := by
        intro q hq
        rw [hnb, tb_merge _ _ _ _ hq, hwv q hq]
        have e1 : (32 * j.val + q) / 32 = j.val := by omega
        have e2 : (32 * j.val + q) % 32 = q := by omega
        have := hcb (32 * j.val + q) (by omega)
        rw [bitAt_of_lt _ _ (by rw [e1]; exact hltc)] at this
        simp only [e1, e2, lt_irrefl, ite_false] at this
        rw [this]
      have hsetl : (alloc.vec.Vec.deref (c.storage.set j nb)).val.length = g.storage.val.length := by
        rw [deref_val, alloc.vec.Vec.set_val_eq, List.length_set, hcl]
      obtain ⟨l1, hl1, hl1v⟩ := usub (Slice.len (alloc.vec.Vec.deref (c.storage.set j nb))) 1#usize
        (by rw [slen_val, hsetl, one_val]; omega)
      have hl1' : l1.val = g.storage.val.length - 1 := by rw [hl1v, slen_val, hsetl, one_val]
      simp only [hl1, bind_ok]

      have hnext := ih {c with storage := c.storage.set j nb} (j.val + 1) (by omega)
        htail hcn (by simp [hcl]) (by
        intro k hk
        rw [alloc.vec.Vec.set_val_eq, bitAt_set _ _ _ hltc]
        by_cases hkj : k / 32 = j.val
        · rw [ite_eq_left hkj, ite_eq_left (by omega)]
          have := hnbits (k % 32) (by omega)
          have e : 32 * j.val + k % 32 = k := by omega
          rw [e] at this; exact this
        · rw [ite_eq_right hkj, hcb k hk]
          by_cases hkl : k / 32 < j.val
          · rw [ite_eq_left hkl, ite_eq_left (by omega)]
          · rw [ite_eq_right hkl, ite_eq_right (by omega)]
      )
      simp only [set.BitSet.other_op_loop.body,bind_ok,uncurry_apply_pair,storage_eq,hf,storage_mut_eq] at hnext
      by_cases hjl : j = l1
      · simp only [ite_eq_left hjl,len_eq,h.bits,bind_ok]
        simp only [len_eq,h.bits,bind_ok] at hnext
        obtain ⟨r, hr, hrv⟩ := rem32 c.nbits
        simp only [hr, bind_ok]
        by_cases hr0 : r > 0#usize
        · have hr0' : 0 < r.val := hr0
          have hr32 : r.val < 32 := by omega
          obtain ⟨z, hz, hzv, _⟩ := ok_of_spec (U32.ShiftRight_spec nb r hr32)
          simp only [hr0, ite_true, h.shr, hz, h.zero, h.eq, bind_ok]
          have hz0 : z = 0#u32 := by
            rw [u32_eq_iff, hzv]
            have : nb.val >>> r.val = 0 := by
              apply shr_zero_of_high
              intro q hq
              by_cases hq32 : q < 32
              · rw [hnbits q hq32]
                have hjv : j.val = g.storage.val.length - 1 := by rw [← hl1', hjl]
                have hk : g.nbits.val ≤ 32 * j.val + q := by
                  rw [hjv, hgL]; rw [hcn] at hrv; omega
                rw [hg.tail _ hk, ho.tail _ (by omega), opB_ff]
              · exact tb_hi _ _ (by omega)
            rw [this]; simp

          simp only [h.shr,h.zero,h.eq,bind_ok] at hnext
          simpa only [hz0,decide_true,massert,ite_true,bind_ok] using hnext
        · simp only [hr0,ite_false,bind_ok]; exact hnext
      · simp only [hjl,ite_false,bind_ok]; exact hnext
