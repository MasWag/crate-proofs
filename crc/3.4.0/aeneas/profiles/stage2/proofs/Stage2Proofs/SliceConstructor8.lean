import Stage2Proofs.PartialConstructor8
import Stage2Proofs.SliceBy16U8
open Aeneas Aeneas.Std Aeneas.Std.WP
namespace CrcSliceConstructor8
open CrcSlice8

def byte (b : Nat) : U8 := UScalar.mk (ty := .U8) (BitVec.ofNat 8 b)
def advance (r : Bool) (p : U8) (x : U8) : U8 :=
  UScalar.mk (ty := .U8) (crc.polynomialRun p.bv r 8 x.bv)

def Prefix (r : Bool) (p : U8) (t : Table) (n : Nat) : Prop :=
  ∀ b (hb : b < 256), b < n →
    t.val[0].val[b]'(by scalar_tac) = advance r p (byte b)

theorem first_body (r : Bool) (poly : U8) (t : Table) (i : Usize) (hi : i.val < 256)
    (hp : Prefix r poly t i.val) :
    WP.spec (CrcBody.table.crc8_table_loop0.body r poly t i)
      (fun out => ∃ t' j, out = .cont (t',j) ∧ j.val = i.val+1 ∧ Prefix r poly t' j.val) := by
  unfold CrcBody.table.crc8_table_loop0.body
  simp only [UScalar.lt_equiv, show (256#usize : Usize).val = 256 by rfl, hi, ↓reduceIte,
    show (16#usize : Usize) > 0#usize by decide]
  step
  have hi1 : i1.val = i.val := by scalar_tac
  obtain ⟨v,hv,hcanon⟩ := crc.crc8_polynomial_spec poly i1 r
  change CrcBody.util.crc8 poly r i1 = _ at hv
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
  · have he : byte b = i1 := by
      have hb' : b = i1.val := by omega
      rw [hb']
      apply (UScalar.eq_equiv_bv_eq _ _).mpr
      change BitVec.ofNat 8 i1.val = i1.bv
      rw [← UScalar.bv_toNat, BitVec.ofNat_toNat]
      rfl
    rw [he]
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    exact hcanon
  · apply hp b hb
    omega

theorem first_loop (r : Bool) (poly : U8) (t : Table) :
    WP.spec (CrcBody.table.crc8_table_loop0 r poly t 0#usize)
      (fun out => Prefix r poly out 256) := by
  unfold CrcBody.table.crc8_table_loop0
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
    · unfold CrcBody.table.crc8_table_loop0.body
      simp only [UScalar.lt_equiv, show (256#usize : Usize).val = 256 by rfl, hlt,
        ↓reduceIte, WP.spec_ok]
      have heq : i.val = 256 := by omega
      simpa only [heq] using hp
  · simp only [show (0#usize : Usize).val = 0 by rfl]
    exact ⟨by omega, by intro b hb h; omega⟩

/-- Row zero is complete. All columns before i are complete, and the current
    column i has been filled through row e - 1. -/
def Filled (r : Bool) (p : U8) (t : Table) (i e : Nat) : Prop :=
  ∀ k b (hk : k < 16) (hb : b < 256),
    (k = 0 ∨ b < i ∨ b = i ∧ k < e) →
    (t.val[k]'(by scalar_tac)).val[b]'(by scalar_tac) =
      (advance r p)^[k+1] (byte b)

theorem write (r : Bool) (p : U8) (t : Table) (i e : Usize)
    (hi : i.val < 256) (he : 1 ≤ e.val) (hlt : e.val < 16)
    (hp : Filled r p t i.val e.val)
    (v : U8) (hv : v = advance r p
      ((t.val[e.val-1]'(by scalar_tac)).val[i.val]'(by scalar_tac))) :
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


theorem inner_body (r : Bool) (p : U8) (t : Table) (i e : Usize)
    (hi : i.val < 256) (he : 1 ≤ e.val) (hlt : e.val < 16)
    (hp : Filled r p t i.val e.val) :
    WP.spec (CrcBody.table.crc8_table_loop1_loop0.body i t e)
      (fun out => ∃ t' j, out = .cont (t',j) ∧ j.val = e.val+1 ∧ Filled r p t' i.val j.val) := by
  unfold CrcBody.table.crc8_table_loop1_loop0.body
  simp only [UScalar.lt_equiv, show (16#usize : Usize).val = 16 by rfl, hlt, ↓reduceIte]
  step
  step
  step
  step
  step
  have hcast : i2.val = one_lower.val := by scalar_tac
  have hmax := one_lower.hmax
  step
  step
  step
  step
  refine ⟨_, e1, rfl, e1_post, ?_⟩
  simp only [e1_post, index_mut_back_post, a3_post, a2_post]
  apply write r p t i e hi he hlt hp
  have hr : i3 = advance r p (byte i2.val) := by
    rw [i3_post, a1_post]
    exact hp 0 i2.val (by decide) (by scalar_tac) (by omega)
  have hb : byte i2.val = one_lower := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change BitVec.ofNat 8 i2.val = one_lower.bv
    rw [hcast, ← UScalar.bv_toNat, BitVec.ofNat_toNat]; rfl
  simp only [hr, hb, one_lower_post, a_post, i1_post]

theorem inner_loop (r : Bool) (p : U8) (t : Table) (i : Usize)
    (hi : i.val < 256) (hp : Filled r p t i.val 1) :
    WP.spec (CrcBody.table.crc8_table_loop1_loop0 t i 1#usize)
      (fun out => Filled r p out (i.val+1) 1) := by
  unfold CrcBody.table.crc8_table_loop1_loop0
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
    · unfold CrcBody.table.crc8_table_loop1_loop0.body
      simp only [UScalar.lt_equiv, show (16#usize : Usize).val = 16 by rfl, hlt,
        ↓reduceIte, WP.spec_ok]
      intro k b hk hb h
      exact ht k b hk hb (by omega)
  · exact ⟨Nat.le_refl 1, show 1 ≤ 16 by decide, hp⟩

theorem outer_loop (r : Bool) (p : U8) (t : Table) (h : Prefix r p t 256) :
    WP.spec (CrcBody.table.crc8_table_loop1 t 0#usize)
      (fun out => Filled r p out 256 1) := by
  unfold CrcBody.table.crc8_table_loop1
  apply loop.spec_decr_nat
    (measure := fun x : Table × Usize => 256-x.2.val)
    (inv := fun x : Table × Usize => x.2.val ≤ 256 ∧ Filled r p x.1 x.2.val 1)
  · rintro ⟨t,i⟩ ⟨hi,hp⟩
    dsimp only at hi hp
    unfold CrcBody.table.crc8_table_loop1.body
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
theorem new_table16 (a : CrcBody.crc_catalog.Algorithm U8) (poly : BitVec a.width.val)
    (hw : 1 ≤ a.width.val ∧ a.width.val ≤ 8) (hp : a.poly.bv = poly.setWidth 8) :
    ∃ self : Crc8, CrcBody.crc8.CrcU8Table.new 16#usize a = .ok self ∧
      self.algorithm = a ∧ Coherent a.refin poly self.data := by
  apply crc.total_result
  unfold CrcBody.crc8.CrcU8Table.new CrcBody.table.crc8_table
  simp only [show (16#usize : Usize) > 1#usize by decide, ↓reduceIte,
    Aeneas.Std.bind_assoc]
  change WP.spec (do
    let pp ← CrcBody.crc8.init a a.poly
    let table ← CrcBody.table.crc8_table_loop0 a.refin pp
      (Array.repeat 16#usize (Array.repeat 256#usize 0#u8)) 0#usize
    let full ← CrcBody.table.crc8_table_loop1 table 0#usize
    .ok ({algorithm := a, data := full} : Crc8)) _
  rw [CrcPartial8.prepared_poly a poly hw hp]
  simp only [bind_ok]
  apply WP.spec_bind (first_loop _ _ _)
  intro table ht
  apply WP.spec_bind (outer_loop _ _ _ ht)
  intro full hf
  simp only [WP.spec_ok]
  refine ⟨True.intro, ?_⟩
  let p := UScalar.mk (ty := .U8) (CrcPartialSpec.physical 8 a.refin poly)
  have lanes : ∀ k hk (x : U8), lane full k hk x = (advance a.refin p)^[k+1] x := by
    intro k hk x
    have hb : x.val < 256 := by have := x.hmax; scalar_tac
    have h := hf k x.val hk hb (by omega)
    have hx : byte x.val = x := by
      apply (UScalar.eq_equiv_bv_eq _ _).mpr
      change BitVec.ofNat 8 x.val = x.bv
      rw [← UScalar.bv_toNat, BitVec.ofNat_toNat]
      rfl
    rw [hx] at h
    exact h
  have hbase : CrcUpdate8.tableRead (base full) = advance a.refin p := by
    funext x
    rw [lane_zero]
    exact lanes 0 (by decide) x
  constructor
  · intro x
    rw [hbase]
    change crc.polynomialRun (CrcPartialSpec.physical 8 a.refin poly) a.refin 8 x.bv = _
    cases a.refin
    · rw [CrcPartialConstructor8.entry_nonref hw.1 hw.2, CrcCanonical8.byteStep_injection]
      change crc.polynomialRun (CrcWidthEncoding.encode 8 poly) false 8 x.bv = _
      simp
    · exact (CrcPartialConstructor8.entry_reflected hw.1 hw.2 poly x.bv).symm
  · rw [hbase]
    exact lanes

end CrcSliceConstructor8
