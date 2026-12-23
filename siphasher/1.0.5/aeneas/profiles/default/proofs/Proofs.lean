import Siphasher

open Aeneas Aeneas.Std siphasher
namespace SipHashProofs

theorem hash128_as_u64 (hash : sip128.Hash128) :
    sip128.Hash128.as_u64 hash = Result.ok (hash.h1, hash.h2) := by
  simp [sip128.Hash128.as_u64, siphasher.core.num.U64.to_le]

theorem hash128_as_u128 (hash : sip128.Hash128) :
    sip128.Hash128.as_u128 hash ⦃ result =>
      result.bv = hash.h2.bv ++ hash.h1.bv ⦄ := by
  unfold sip128.Hash128.as_u128
  simp only [siphasher.core.num.U64.to_le, Aeneas.Std.bind_tc_ok, Aeneas.Std.lift]
  step*
  simp_all [UScalar.cast_bv_eq]
  generalize hash.h1.bv = lo at *
  generalize hash.h2.bv = hi at *
  simpa [BitVec.or_comm] using (BitVec.setWidth_append_eq_shiftLeft_setWidth_or 
    (w'' := 128) (b := hi) (b' := lo)).symm

def round (a b c d : BitVec 64) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let ab := a + b
  let b' := b.rotateLeft 13 ^^^ ab
  let cd := c + d
  let d' := d.rotateLeft 16 ^^^ cd
  let ad := ab.rotateLeft 32 + d'
  let cb := cd + b'
  (ad, b'.rotateLeft 17 ^^^ cb, cb.rotateLeft 32, d'.rotateLeft 21 ^^^ ad)

def sipInitialState (k0 k1 : U64) : sip.State :=
  ⟨k0 ^^^ 0x736f6d6570736575#u64, k0 ^^^ 0x6c7967656e657261#u64,
    k1 ^^^ 0x646f72616e646f6d#u64, k1 ^^^ 0x7465646279746573#u64⟩

def sipInitialHasher {R : Type} (k0 k1 : U64) : sip.Hasher R :=
  ⟨k0, k1, 0#usize, sipInitialState k0 k1, 0#u64, 0#usize, ()⟩

theorem sip_siphasher_new_with_keys (k0 k1 : U64) :
    sip.SipHasher.new_with_keys k0 k1 =
      Result.ok ⟨sipInitialHasher k0 k1⟩ := by
  simp [sip.SipHasher.new_with_keys, sip.SipHasher24.new_with_keys,
    sip.Hasher.new_with_keys, sip.Hasher.reset, sipInitialHasher, sipInitialState,
    Aeneas.Std.lift]

theorem sip_siphasher_new :
    sip.SipHasher.new = Result.ok ⟨sipInitialHasher 0#u64 0#u64⟩ := by
  simpa [sip.SipHasher.new] using sip_siphasher_new_with_keys 0#u64 0#u64

theorem sip_siphasher_keys (hasher : sip.SipHasher) :
    sip.SipHasher.keys hasher = Result.ok (hasher.hasher.k0, hasher.hasher.k1) := rfl

theorem sip_siphasher13_new_with_keys (k0 k1 : U64) :
    sip.SipHasher13.new_with_keys k0 k1 =
      Result.ok ⟨sipInitialHasher k0 k1⟩ := by
  simp [sip.SipHasher13.new_with_keys, sip.SipHasher24.new_with_keys,
    sip.Hasher.new_with_keys, sip.Hasher.reset, sipInitialHasher, sipInitialState,
    Aeneas.Std.lift]

theorem sip_siphasher13_new :
    sip.SipHasher13.new = Result.ok ⟨sipInitialHasher 0#u64 0#u64⟩ := by
  simpa [sip.SipHasher13.new] using sip_siphasher13_new_with_keys 0#u64 0#u64

theorem sip_siphasher13_keys (hasher : sip.SipHasher13) :
    sip.SipHasher13.keys hasher = Result.ok (hasher.hasher.k0, hasher.hasher.k1) := rfl

theorem sip_siphasher24_new_with_keys (k0 k1 : U64) :
    sip.SipHasher24.new_with_keys k0 k1 =
      Result.ok ⟨sipInitialHasher k0 k1⟩ := by
  simp [sip.SipHasher24.new_with_keys, sip.SipHasher24.new_with_keys,
    sip.Hasher.new_with_keys, sip.Hasher.reset, sipInitialHasher, sipInitialState,
    Aeneas.Std.lift]

theorem sip_siphasher24_new :
    sip.SipHasher24.new = Result.ok ⟨sipInitialHasher 0#u64 0#u64⟩ := by
  simpa [sip.SipHasher24.new] using sip_siphasher24_new_with_keys 0#u64 0#u64

theorem sip_siphasher24_keys (hasher : sip.SipHasher24) :
    sip.SipHasher24.keys hasher = Result.ok (hasher.hasher.k0, hasher.hasher.k1) := rfl

def sip128InitialState (k0 k1 : U64) : sip128.State :=
  ⟨k0 ^^^ 0x736f6d6570736575#u64, k0 ^^^ 0x6c7967656e657261#u64,
    k1 ^^^ 0x646f72616e646f83#u64, k1 ^^^ 0x7465646279746573#u64⟩

def sip128InitialHasher {R : Type} (k0 k1 : U64) : sip128.Hasher R :=
  ⟨k0, k1, 0#usize, sip128InitialState k0 k1, 0#u64, 0#usize, ()⟩

theorem sip128_siphasher_new_with_keys (k0 k1 : U64) :
    sip128.SipHasher.new_with_keys k0 k1 =
      Result.ok ⟨sip128InitialHasher k0 k1⟩ := by
  simp [sip128.SipHasher.new_with_keys, sip128.SipHasher24.new_with_keys,
    sip128.Hasher.new_with_keys, sip128.Hasher.reset, sip128InitialHasher, sip128InitialState,
    Aeneas.Std.lift]

theorem sip128_siphasher_new :
    sip128.SipHasher.new = Result.ok ⟨sip128InitialHasher 0#u64 0#u64⟩ := by
  simpa [sip128.SipHasher.new] using sip128_siphasher_new_with_keys 0#u64 0#u64

theorem sip128_siphasher_keys (hasher : sip128.SipHasher) :
    sip128.SipHasher.keys hasher = Result.ok (hasher.hasher.k0, hasher.hasher.k1) := rfl

theorem sip128_siphasher13_new_with_keys (k0 k1 : U64) :
    sip128.SipHasher13.new_with_keys k0 k1 =
      Result.ok ⟨sip128InitialHasher k0 k1⟩ := by
  simp [sip128.SipHasher13.new_with_keys, sip128.SipHasher24.new_with_keys,
    sip128.Hasher.new_with_keys, sip128.Hasher.reset, sip128InitialHasher, sip128InitialState,
    Aeneas.Std.lift]

theorem sip128_siphasher13_new :
    sip128.SipHasher13.new = Result.ok ⟨sip128InitialHasher 0#u64 0#u64⟩ := by
  simpa [sip128.SipHasher13.new] using sip128_siphasher13_new_with_keys 0#u64 0#u64

theorem sip128_siphasher13_keys (hasher : sip128.SipHasher13) :
    sip128.SipHasher13.keys hasher = Result.ok (hasher.hasher.k0, hasher.hasher.k1) := rfl

theorem sip128_siphasher24_new_with_keys (k0 k1 : U64) :
    sip128.SipHasher24.new_with_keys k0 k1 =
      Result.ok ⟨sip128InitialHasher k0 k1⟩ := by
  simp [sip128.SipHasher24.new_with_keys, sip128.SipHasher24.new_with_keys,
    sip128.Hasher.new_with_keys, sip128.Hasher.reset, sip128InitialHasher, sip128InitialState,
    Aeneas.Std.lift]

theorem sip128_siphasher24_new :
    sip128.SipHasher24.new = Result.ok ⟨sip128InitialHasher 0#u64 0#u64⟩ := by
  simpa [sip128.SipHasher24.new] using sip128_siphasher24_new_with_keys 0#u64 0#u64

theorem sip128_siphasher24_keys (hasher : sip128.SipHasher24) :
    sip128.SipHasher24.keys hasher = Result.ok (hasher.hasher.k0, hasher.hasher.k1) := rfl



def sip128Round (state : sip128.State) : sip128.State :=
  let (a, b, c, d) := round state.v0.bv state.v1.bv state.v2.bv state.v3.bv
  ⟨UScalar.mk a, UScalar.mk c, UScalar.mk b, UScalar.mk d⟩

def rounds (n : Nat) (state : sip128.State) : sip128.State :=
  (sip128Round^[n]) state

theorem sip128_13_c_rounds (state : sip128.State) :
    sip128.Sip13Rounds.Insts.SiphasherSip128Sip.c_rounds state =
      Result.ok (rounds 1 state) := by
  simp [sip128.Sip13Rounds.Insts.SiphasherSip128Sip.c_rounds, Aeneas.Std.lift]
  rfl

theorem sip128_13_d_rounds (state : sip128.State) :
    sip128.Sip13Rounds.Insts.SiphasherSip128Sip.d_rounds state =
      Result.ok (rounds 3 state) := by
  simp [sip128.Sip13Rounds.Insts.SiphasherSip128Sip.d_rounds, Aeneas.Std.lift]
  rfl

theorem sip128_24_c_rounds (state : sip128.State) :
    sip128.Sip24Rounds.Insts.SiphasherSip128Sip.c_rounds state =
      Result.ok (rounds 2 state) := by
  simp [sip128.Sip24Rounds.Insts.SiphasherSip128Sip.c_rounds, Aeneas.Std.lift]
  rfl

theorem sip128_24_d_rounds (state : sip128.State) :
    sip128.Sip24Rounds.Insts.SiphasherSip128Sip.d_rounds state =
      Result.ok (rounds 4 state) := by
  simp [sip128.Sip24Rounds.Insts.SiphasherSip128Sip.d_rounds, Aeneas.Std.lift]
  rfl


def digest (state : sip128.State) : U64 :=
  state.v0 ^^^ state.v1 ^^^ state.v2 ^^^ state.v3

def finalBlock (length : Usize) (tail : U64) : U64 :=
  UScalar.mk ((BitVec.ofNat 64 (length.val % 256) <<< 56) ||| tail.bv)

def finish128 (compress finalize : Nat) (state : sip128.State)
    (length : Usize) (tail : U64) : sip128.Hash128 :=
  let block := finalBlock length tail
  let compressed := rounds compress { state with v3 := state.v3 ^^^ block }
  let first := rounds finalize { compressed with
      v0 := compressed.v0 ^^^ block, v2 := compressed.v2 ^^^ 0xee#u64 }
  let second := rounds finalize { first with v1 := first.v1 ^^^ 0xdd#u64 }
  ⟨digest first, digest second⟩

theorem finalBlock_eq (length : Usize) (tail : U64) :
    finalBlock length tail =
      (UScalar.mk ((UScalar.cast .U64 length &&& 255#u64).bv <<< (56 : Nat)) : U64) ||| tail := by
  have masked : (UScalar.cast .U64 length &&& 255#u64).bv = BitVec.ofNat 64 (length.val % 256) := by
    apply BitVec.eq_of_toNat_eq
    simp [UScalar.cast_bv_eq, BitVec.toNat_and]
    rw [show 255 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    change length.val % 18446744073709551616 % 256 = length.val % 256 % 18446744073709551616
    rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 18446744073709551616)]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [masked]
  rfl

private theorem finish128_refine {R : Type} (inst : sip128.Sip R)
    (compress finalize : Nat)
    (hc : ∀ st, inst.c_rounds st = Result.ok (rounds compress st))
    (hd : ∀ st, inst.d_rounds st = Result.ok (rounds finalize st))
    (state : sip128.State) (length : Usize) (tail : U64) :
    sip128.Hasher.finish128_with_state inst state length tail ⦃ result =>
      result = finish128 compress finalize state length tail ⦄ := by
  simp only [sip128.Hasher.finish128_with_state, Aeneas.Std.lift, Aeneas.Std.bind_tc_ok]
  step as ⟨shifted, hshifted, hbv⟩
  have hs : shifted = UScalar.mk ((UScalar.cast .U64 length &&& 255#u64).bv <<< (56 : Nat)) := by
    cases shifted
    congr
  have hblock : shifted ||| tail = finalBlock length tail := by
    rw [hs, finalBlock_eq]
  rw [hblock]
  simp [finish128, digest, hc, hd]

theorem sip128_siphasher13_finish128 (hasher : sip128.SipHasher13) :
    sip128.SipHasher13.Insts.SiphasherSip128Hasher128.finish128 hasher ⦃ result =>
        result = finish128 1 3 hasher.hasher.state hasher.hasher.length hasher.hasher.tail ⦄ := by
  exact finish128_refine _ 1 3 sip128_13_c_rounds sip128_13_d_rounds _ _ _

theorem sip128_siphasher24_finish128 (hasher : sip128.SipHasher24) :
    sip128.SipHasher24.Insts.SiphasherSip128Hasher128.finish128 hasher ⦃ result =>
        result = finish128 2 4 hasher.hasher.state hasher.hasher.length hasher.hasher.tail ⦄ := by
  exact finish128_refine _ 2 4 sip128_24_c_rounds sip128_24_d_rounds _ _ _

theorem sip128_siphasher_finish128 (hasher : sip128.SipHasher) :
    sip128.SipHasher.Insts.SiphasherSip128Hasher128.finish128 hasher ⦃ result =>
        result = finish128 2 4 hasher.hasher.state hasher.hasher.length hasher.hasher.tail ⦄ := by
  exact finish128_refine _ 2 4 sip128_24_c_rounds sip128_24_d_rounds _ _ _

end SipHashProofs
