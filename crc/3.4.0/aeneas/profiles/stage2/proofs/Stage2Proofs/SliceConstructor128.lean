import Stage2Proofs.SliceBy16U128
open Aeneas Aeneas.Std Aeneas.Std.WP
namespace CrcSliceConstructor128
open CrcSliceWide CrcSlice128

def Prefix (r : Bool) (p : U128) (t : Table) (n : Nat) : Prop :=
  ∀ b (hb : b < 256), b < n →
    (t.val[0].val[b]'(by scalar_tac)).bv = advance r p.bv (inject 128 r (BitVec.ofNat 8 b))

theorem first_body (r : Bool) (poly : U128) (t : Table) (i : Usize) (hi : i.val < 256)
    (hp : Prefix r poly t i.val) :
    WP.spec (CrcBody.table.crc128_table_loop0.body r poly t i)
      (fun out => ∃ t' j, out = .cont (t',j) ∧ j.val = i.val+1 ∧ Prefix r poly t' j.val) := by
  unfold CrcBody.table.crc128_table_loop0.body
  simp only [UScalar.lt_equiv, show (256#usize : Usize).val = 256 by rfl, hi, ↓reduceIte,
    show (16#usize : Usize) > 0#usize by decide]
  step
  have hi1 : i1.val = i.val := by scalar_tac
  obtain ⟨v,hv,hcanon⟩ := crc.crc128_polynomial_spec poly i1 r
  change CrcBody.util.crc128 poly r i1 = _ at hv
  rw [hv]
  simp only [bind_ok]
  step
  step
  step
  refine ⟨_, i3, rfl, i3_post, ?_⟩
  intro b hb hlt
  simp only [a_post, index_mut_back_post, a1_post, Array.set_val_eq,
    show (0#usize : Usize).val = 0 by rfl, List.getElem_set, ↓reduceIte]
  split
  · have he : i1.bv = (BitVec.ofNat 8 b).setWidth 128 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, UScalar.bv_toNat, BitVec.toNat_ofNat]
      omega
    rw [hcanon, he]
    cases r <;> rfl
  · apply hp b hb
    omega

theorem first_loop (r : Bool) (poly : U128) (t : Table) :
    WP.spec (CrcBody.table.crc128_table_loop0 r poly t 0#usize)
      (fun out => Prefix r poly out 256) := by
  unfold CrcBody.table.crc128_table_loop0
  apply loop.spec_decr_nat
    (measure := fun x : Table × Usize => 256-x.2.val)
    (inv := fun x : Table × Usize => x.2.val ≤ 256 ∧ Prefix r poly x.1 x.2.val)
  · rintro ⟨t,i⟩ ⟨hi,hp⟩
    dsimp only at hi hp
    by_cases hlt : i.val < 256
    · apply WP.spec_mono (first_body r poly t i hlt hp)
      rintro out ⟨t',j,rfl,hj,hp'⟩
      dsimp only
      exact ⟨⟨by omega,hp'⟩, by omega⟩
    · unfold CrcBody.table.crc128_table_loop0.body
      simp only [UScalar.lt_equiv, show (256#usize : Usize).val = 256 by rfl, hlt,
        ↓reduceIte, WP.spec_ok]
      have heq : i.val = 256 := by omega
      simpa only [heq] using hp
  · simp only [show (0#usize : Usize).val = 0 by rfl]
    exact ⟨by omega, by intro b hb h; omega⟩

/-- Row zero is complete. All columns before i are complete, and the current
    column i has been filled through row e - 1. -/
def Filled (r : Bool) (p : U128) (t : Table) (i e : Nat) : Prop :=
  ∀ k b (hk : k < 16) (hb : b < 256),
    (k = 0 ∨ b < i ∨ b = i ∧ k < e) →
    (t.val[k]'(by scalar_tac) |>.val[b]'(by scalar_tac)).bv =
      (advance r p.bv)^[k+1] (inject 128 r (BitVec.ofNat 8 b))

theorem write (r : Bool) (p : U128) (t : Table) (i e : Usize)
    (hi : i.val < 256) (he : 1 ≤ e.val) (hlt : e.val < 16)
    (hp : Filled r p t i.val e.val)
    (v : U128) (hv : v.bv = advance r p.bv
      (t.val[e.val-1]'(by scalar_tac) |>.val[i.val]'(by scalar_tac)).bv) :
    Filled r p (t.set e ((t.val[e.val]'(by scalar_tac)).set i v)) i.val (e.val+1) := by
  intro k b hk hb h
  simp only [Array.set_val_eq, List.getElem_set]
  split
  · subst k
    simp only [Array.set_val_eq, List.getElem_set]
    split
    · subst b
      rw [hv, hp (e.val-1) i.val (by omega) hi (by omega), Nat.sub_add_cancel he, Function.iterate_succ_apply']
    · exact hp _ _ (by omega) hb (by omega)
  · exact hp _ _ (by omega) hb (by omega)

theorem read_base (r : Bool) (p : U128) (t : Table) (i e : Nat)
    (hp : Filled r p t i e) (idx : Usize) (hb : idx.val < 256)
    (x : U128) (heq : idx.val = (headByte r x.bv).toNat) :
    shift r x.bv ^^^ (t.val[0].val[idx.val]'(by scalar_tac)).bv =
      advance r p.bv x.bv := by
  rw [hp 0 idx.val (by decide) hb (by omega), heq, BitVec.ofNat_toNat]
  exact (advance_split (by decide) r p.bv x.bv).symm


theorem inner_body (r : Bool) (p : U128) (t : Table) (i e : Usize)
    (hi : i.val < 256) (he : 1 ≤ e.val) (hlt : e.val < 16)
    (hp : Filled r p t i.val e.val) :
    WP.spec (CrcBody.table.crc128_table_loop1_loop0.body r i t e)
      (fun out => ∃ t' j, out = .cont (t',j) ∧ j.val = e.val+1 ∧ Filled r p t' i.val j.val) := by
  unfold CrcBody.table.crc128_table_loop1_loop0.body
  simp only [UScalar.lt_equiv, show (16#usize : Usize).val = 16 by rfl, hlt, ↓reduceIte]
  step
  step
  step
  cases r <;> simp only [↓reduceIte, Bool.false_eq_true]
  · step
    step
    step
    step
    step
    rename_i z hz hzv m hm idx hidx
    have hm' : m.val ≤ 255 := by
      simpa [hm, UScalar.val_and] using (Nat.and_le_right : z.val &&& 255 ≤ 255)
    have hidx' : idx.val = m.val := by rw [hidx]; apply CrcUpdate128.cast_index; omega
    step
    step
    obtain ⟨a2, back⟩ := x
    step
    step
    step
    rename_i shifted hsh hshv hmv row hrow v hv ha
    dsimp only at ha x_post1
    refine ⟨_, e1, rfl, e1_post, ?_⟩
    rw [x_post1, x_post, ha, e1_post]
    apply write _ _ _ _ _ hi he hlt hp
    have key : idx.val = (headByte false one_lower.bv).toNat := by
      rw [hidx', ← UScalar.bv_toNat, hmv, hzv]
      simp [headByte, BitVec.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have low := one_lower_post
    simp only [a_post, i1_post] at low
    refine lookup_table1_post1.trans ?_
    simp only [hshv, hv, hrow, ← low]
    exact read_base _ _ _ _ _ hp idx (by omega) one_lower key
  · step
    step
    step
    step
    rename_i m hm idx hidx
    have hm' : m.val ≤ 255 := by
      simpa [hm, UScalar.val_and] using (Nat.and_le_right : one_lower.val &&& 255 ≤ 255)
    have hidx' : idx.val = m.val := by rw [hidx]; apply CrcUpdate128.cast_index; omega
    step
    step
    obtain ⟨a2, back⟩ := x
    step
    step
    step
    rename_i shifted hsh hshv hmv row hrow v hv ha
    dsimp only at ha x_post1
    refine ⟨_, e1, rfl, e1_post, ?_⟩
    rw [x_post1, x_post, ha, e1_post]
    apply write _ _ _ _ _ hi he hlt hp
    have key : idx.val = (headByte true one_lower.bv).toNat := by
      rw [hidx', ← UScalar.bv_toNat, hmv]
      simp [headByte, BitVec.toNat_and]
      exact Nat.and_two_pow_sub_one_eq_mod _ 8
    have low := one_lower_post
    simp only [a_post, i1_post] at low
    refine lookup_table1_post1.trans ?_
    simp only [hshv, hv, hrow, ← low]
    exact read_base _ _ _ _ _ hp idx (by omega) one_lower key

theorem inner_loop (r : Bool) (p : U128) (t : Table) (i : Usize)
    (hi : i.val < 256) (hp : Filled r p t i.val 1) :
    WP.spec (CrcBody.table.crc128_table_loop1_loop0 r t i 1#usize)
      (fun out => Filled r p out (i.val+1) 1) := by
  unfold CrcBody.table.crc128_table_loop1_loop0
  apply loop.spec_decr_nat
    (measure := fun x : Table × Usize => 16-x.2.val)
    (inv := fun x : Table × Usize => 1 ≤ x.2.val ∧ x.2.val ≤ 16 ∧ Filled r p x.1 i.val x.2.val)
  · rintro ⟨t,e⟩ ⟨he,hmax,ht⟩
    dsimp only at he hmax ht
    by_cases hlt : e.val < 16
    · apply WP.spec_mono (inner_body r p t i e hi he hlt ht)
      rintro out ⟨t',j,rfl,hj,hp'⟩
      dsimp only
      exact ⟨⟨by omega, by omega,hp'⟩, by omega⟩
    · unfold CrcBody.table.crc128_table_loop1_loop0.body
      simp only [UScalar.lt_equiv, show (16#usize : Usize).val = 16 by rfl, hlt,
        ↓reduceIte, WP.spec_ok]
      intro k b hk hb h
      exact ht k b hk hb (by omega)
  · exact ⟨Nat.le_refl 1, show 1 ≤ 16 by decide, hp⟩

theorem outer_loop (r : Bool) (p : U128) (t : Table) (h : Prefix r p t 256) :
    WP.spec (CrcBody.table.crc128_table_loop1 r t 0#usize)
      (fun out => Filled r p out 256 1) := by
  unfold CrcBody.table.crc128_table_loop1
  apply loop.spec_decr_nat
    (measure := fun x : Table × Usize => 256-x.2.val)
    (inv := fun x : Table × Usize => x.2.val ≤ 256 ∧ Filled r p x.1 x.2.val 1)
  · rintro ⟨t,i⟩ ⟨hi,hp⟩
    dsimp only at hi hp
    unfold CrcBody.table.crc128_table_loop1.body
    by_cases hlt : i.val < 256
    · simp only [UScalar.lt_equiv, show (256#usize : Usize).val = 256 by rfl, hlt, ↓reduceIte]
      apply WP.spec_bind (inner_loop r p t i hlt hp)
      intro t' ht
      step
      exact ⟨by omega, by simpa only [i1_post] using ht, by omega⟩
    · simp only [UScalar.lt_equiv, show (256#usize : Usize).val = 256 by rfl, hlt,
        ↓reduceIte, WP.spec_ok]
      have heq : i.val = 256 := by omega
      simpa only [heq] using hp
  · simp only [show (0#usize : Usize).val = 0 by rfl]
    refine ⟨by omega, ?_⟩
    intro k b hk hb hm
    have : k = 0 := by omega
    subst k
    exact h b hb hb

theorem new_table16 (a : CrcBody.crc_catalog.Algorithm U128) (poly : BitVec a.width.val)
    (hw : 1 ≤ a.width.val ∧ a.width.val ≤ 128) (hp : a.poly.bv = poly.setWidth 128) :
    ∃ self : Crc128, CrcBody.crc128.CrcU128Table.new 16#usize a = .ok self ∧
      self.algorithm = a ∧ Coherent a.refin poly self.data := by
  apply crc.total_result
  unfold CrcBody.crc128.CrcU128Table.new CrcBody.table.crc128_table
  simp only [show (16#usize : Usize) > 1#usize by decide, ↓reduceIte,
    Aeneas.Std.bind_assoc]
  change WP.spec (do
    let pp ← CrcBody.crc128.init a a.poly
    let table ← CrcBody.table.crc128_table_loop0 a.refin pp
      (Array.repeat 16#usize (Array.repeat 256#usize 0#u128)) 0#usize
    let full ← CrcBody.table.crc128_table_loop1 a.refin table 0#usize
    .ok ({algorithm := a, data := full} : Crc128)) _
  have hlow : a.poly.bv.setWidth a.width.val = poly := by
    rw [hp]
    simpa using BitVec.setWidth_setWidth_of_le poly hw.2
  have hinit := CrcWidthEndpoints.init128_eq_encoded a a.poly hw
  rw [hlow] at hinit
  rw [hinit]
  simp only [bind_ok]
  apply WP.spec_bind (first_loop _ _ _)
  intro table ht
  apply WP.spec_bind (outer_loop _ _ _ ht)
  intro full hf
  simp only [WP.spec_ok]
  refine ⟨True.intro, ?_⟩
  have lanes : ∀ k hk (x : U8), (lane full k hk x).bv =
      (advance a.refin (CrcPartialSpec.physical 128 a.refin poly))^[k+1] (inject 128 a.refin x.bv) := by
    intro k hk x
    have hb : x.val < 256 := by have := x.hmax; scalar_tac
    have h := hf k x.val hk hb (by omega)
    have hx : BitVec.ofNat 8 x.val = x.bv := by
      change BitVec.ofNat 8 x.bv.toNat = _
      simp
    rw [hx] at h
    exact h
  refine ⟨?_, lanes⟩
  intro x
  exact (lanes 0 (by decide) x).trans (lane_canonical hw.1 hw.2 (by decide) a.refin poly x.bv 0)

end CrcSliceConstructor128
