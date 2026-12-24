import Stage2Proofs.Partial128
import Stage2Proofs.SliceBy16U8
import Stage2Proofs.SliceWide

open Aeneas Aeneas.Std Aeneas.Std.WP
namespace CrcSlice128
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
abbrev Table := Array (Array U128 256#usize) 16#usize

def lane (t : Table) (k : Nat) (hk : k < 16) (x : U8) : U128 :=
  (t.val[k]'(by scalar_tac)).val[x.val]'(by have h := x.hmax; scalar_tac)

open CrcSliceWide
def stateByte (r : Bool) (s : U128) (k : Nat) : U8 :=
  UScalar.cast .U8 (UScalar.mk (ty := .U128) (s.bv >>> (if r then 8 * k else 120 - 8 * k)))

def block (r : Bool) (t : Table) (bytes : Slice U8) (state : U128) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) : U128 :=
  lane t 0 (by decide) (bytes.val[i.val + 15]'(by omega) ^^^ stateByte r state 15) ^^^
  lane t 1 (by decide) (bytes.val[i.val + 14]'(by omega) ^^^ stateByte r state 14) ^^^
  lane t 2 (by decide) (bytes.val[i.val + 13]'(by omega) ^^^ stateByte r state 13) ^^^
  lane t 3 (by decide) (bytes.val[i.val + 12]'(by omega) ^^^ stateByte r state 12) ^^^
  lane t 4 (by decide) (bytes.val[i.val + 11]'(by omega) ^^^ stateByte r state 11) ^^^
  lane t 5 (by decide) (bytes.val[i.val + 10]'(by omega) ^^^ stateByte r state 10) ^^^
  lane t 6 (by decide) (bytes.val[i.val + 9]'(by omega) ^^^ stateByte r state 9) ^^^
  lane t 7 (by decide) (bytes.val[i.val + 8]'(by omega) ^^^ stateByte r state 8) ^^^
  lane t 8 (by decide) (bytes.val[i.val + 7]'(by omega) ^^^ stateByte r state 7) ^^^
  lane t 9 (by decide) (bytes.val[i.val + 6]'(by omega) ^^^ stateByte r state 6) ^^^
  lane t 10 (by decide) (bytes.val[i.val + 5]'(by omega) ^^^ stateByte r state 5) ^^^
  lane t 11 (by decide) (bytes.val[i.val + 4]'(by omega) ^^^ stateByte r state 4) ^^^
  lane t 12 (by decide) (bytes.val[i.val + 3]'(by omega) ^^^ stateByte r state 3) ^^^
  lane t 13 (by decide) (bytes.val[i.val + 2]'(by omega) ^^^ stateByte r state 2) ^^^
  lane t 14 (by decide) (bytes.val[i.val + 1]'(by omega) ^^^ stateByte r state 1) ^^^
  lane t 15 (by decide) (bytes.val[i.val + 0]'(by omega) ^^^ stateByte r state 0)

def base (t : Table) : CrcUpdate128.Table := Array.repeat 1#usize t.val[0]
def Coherent {w : Nat} (r : Bool) (p : BitVec w) (t : Table) : Prop :=
  (∀ x : U8, (CrcPublic128.tableRead (base t) x).bv = CrcPartialSpec.tableEntry 128 r p x.bv) ∧
  ∀ k hk (x : U8), (lane t k hk x).bv =
    (advance r (CrcPartialSpec.physical 128 r p))^[k+1] (inject 128 r x.bv)

def group (bytes : Slice U8) (i : Usize) (hi : i.val + 16 ≤ bytes.val.length) : List U8 :=
  bytes.val[i.val + 0]'(by omega) ::
  bytes.val[i.val + 1]'(by omega) ::
  bytes.val[i.val + 2]'(by omega) ::
  bytes.val[i.val + 3]'(by omega) ::
  bytes.val[i.val + 4]'(by omega) ::
  bytes.val[i.val + 5]'(by omega) ::
  bytes.val[i.val + 6]'(by omega) ::
  bytes.val[i.val + 7]'(by omega) ::
  bytes.val[i.val + 8]'(by omega) ::
  bytes.val[i.val + 9]'(by omega) ::
  bytes.val[i.val + 10]'(by omega) ::
  bytes.val[i.val + 11]'(by omega) ::
  bytes.val[i.val + 12]'(by omega) ::
  bytes.val[i.val + 13]'(by omega) ::
  bytes.val[i.val + 14]'(by omega) ::
  bytes.val[i.val + 15]'(by omega) :: []

theorem stateByte_bv (r : Bool) (s : U128) (k : Nat) (h : 8 * k + 8 ≤ 128) :
    (stateByte r s k).bv = headByte r ((shift r)^[k] s.bv) := by
  rw [head_shift r s.bv k h]
  rfl

theorem block_eq {w : Nat} (r : Bool) (p : BitVec w) (t : Table)
    (ht : Coherent r p t) (bytes : Slice U8) (state : U128) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) :
    (block r t bytes state i hi).bv =
      lanes r (CrcPartialSpec.physical 128 r p) state.bv ((group bytes i hi).map UScalar.bv) := by
  simp only [block, group, List.map_cons, List.map_nil, UScalar.bv_xor, ht.2,
    lanes, List.length_cons, List.length_nil,
    stateByte_bv r state 0 (by decide),
    stateByte_bv r state 1 (by decide),
    stateByte_bv r state 2 (by decide),
    stateByte_bv r state 3 (by decide),
    stateByte_bv r state 4 (by decide),
    stateByte_bv r state 5 (by decide),
    stateByte_bv r state 6 (by decide),
    stateByte_bv r state 7 (by decide),
    stateByte_bv r state 8 (by decide),
    stateByte_bv r state 9 (by decide),
    stateByte_bv r state 10 (by decide),
    stateByte_bv r state 11 (by decide),
    stateByte_bv r state 12 (by decide),
    stateByte_bv r state 13 (by decide),
    stateByte_bv r state 14 (by decide),
    stateByte_bv r state 15 (by decide)]
  simp

theorem index_ok (x : U8) (a : Array U128 256#usize) :
    (UScalar.cast .Usize x).val < a.length := by scalar_tac

theorem state_shift (s : U128) (k : Nat) :
    (UScalar.mk (ty := .U128) (s.bv >>> k)).val = s.val >>> k := by rfl

theorem body_spec (r : Bool) (t : Table) (bytes : Slice U8) (state : U128) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) :
    WP.spec (CrcBody.crc128.update_table_loop0.body t bytes (Slice.len bytes) r state i)
      (fun out => ∃ j, out = .cont (block r t bytes state i hi, j) ∧ j.val = i.val + 16) := by
  unfold CrcBody.crc128.update_table_loop0.body
  step
  have hle : i1 ≤ Slice.len bytes := by scalar_tac
  cases r <;> simp only [hle, ↓reduceIte, Bool.false_eq_true, Aeneas.Std.lift, bind_ok]
  all_goals repeat' step
  all_goals first
    | apply index_ok
    | (refine ⟨i1, ?_, i1_post⟩; unfold block lane; simp_all [stateByte, state_shift])

def TableCoherent {w : Nat} (refin : Bool) (poly : BitVec w) (table : CrcUpdate128.Table) : Prop :=
  ∀ byte : U8, (CrcPublic128.tableRead table byte).bv = CrcPartialSpec.tableEntry 128 refin poly byte.bv

def surrogate {w : Nat} (self : CrcPublic128.Crc128) (poly : BitVec w) : CrcPublic128.Crc128 :=
  {self with algorithm := {self.algorithm with poly := UScalar.mk (ty := .U128) (CrcWidthEncoding.encode 128 poly)}}

theorem table_run_nonref {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 128)
    (poly state : BitVec w) (self : CrcPublic128.Crc128) (bytes : List U8)
    (ht : TableCoherent false poly self.data) :
    (CrcUpdate128.run self.data (UScalar.mk (ty := .U128) (CrcWidthEncoding.encode 128 state)) bytes).bv =
      CrcWidthEncoding.encode 128 (CrcCanonicalWide.run poly state (bytes.map UScalar.bv)) := by
  have hc : CrcPublic128.Coherent128 (surrogate self poly) := by
    intro b
    have hb := ht b
    refine hb.trans ?_
    change CrcWidthEncoding.encode 128 (CrcCanonicalWide.byteStep poly 0 b.bv) = _
    rw [CrcWidthEncoding.encode_byteStep hw hN]
    have hz : CrcWidthEncoding.encode 128 (0 : BitVec w) = 0 := by simp [CrcWidthEncoding.encode]
    rw [hz]
    rfl
  have hf := CrcPublic128.run_canonical (surrogate self poly) hc
    (UScalar.mk (ty := .U128) (CrcWidthEncoding.encode 128 state)) bytes
  exact hf.trans (CrcWidthEncoding.encode_run hw hN poly state (bytes.map (fun x : U8 => x.bv))).symm

theorem table_run_reflected {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 128)
    (poly state : BitVec w) (self : CrcPublic128.Crc128) (bytes : List U8)
    (ht : TableCoherent true poly self.data) :
    (CrcUpdate128Reflected.run self.data
      (UScalar.mk (ty := .U128) (CrcWidthEncoding.encode 128 state).reverse) bytes).bv =
      (CrcWidthEncoding.encode 128 (CrcReflectedWide.run poly state (bytes.map UScalar.bv))).reverse := by
  have hc : CrcReflectedTable128.Coherent (surrogate self poly) := by
    intro b
    have hb := ht b
    refine hb.trans ?_
    change (CrcWidthEncoding.encode 128 (CrcReflectedWide.byteStep poly 0 b.bv)).reverse = _
    rw [CrcWidthEndpoints.encode_reflected_byteStep hw hN]
    have hz : CrcWidthEncoding.encode 128 (0 : BitVec w) = 0 := by simp [CrcWidthEncoding.encode]
    rw [hz]
    rfl
  have hf := CrcReflectedTable128.run_canonical (surrogate self poly) hc
    (UScalar.mk (ty := .U128) (CrcWidthEncoding.encode 128 state).reverse) bytes
  have ha : (UScalar.mk (ty := .U128) (CrcWidthEncoding.encode 128 state).reverse).bv.reverse =
      CrcWidthEncoding.encode 128 state := BitVec.reverse_reverse_eq
  have hargs := congrArg (fun x : BitVec 128 => (CrcReflectedWide.run
    (CrcWidthEncoding.encode 128 poly) x (bytes.map UScalar.bv)).reverse) ha
  exact hf.trans (hargs.trans (congrArg BitVec.reverse
    (CrcWidthEndpoints.encode_reflected_run hw hN poly state (bytes.map (fun x : U8 => x.bv))).symm))

theorem base_row (t : Table) : (base t).val[0] = t.val[0] := by simp [base, Array.repeat]

theorem tail_body0 (table : Table) (bytes : Slice U8) (state : U128) (i : Usize)
    (hi : i.val < bytes.val.length) :
    WP.spec (CrcBody.crc128.update_table_loop2.body table bytes (Slice.len bytes) state i)
      (fun out => ∃ j, out = .cont (CrcUpdate128.lookup (base table) state bytes.val[i.val], j) ∧
        j.val = i.val + 1) := by
  unfold CrcBody.crc128.update_table_loop2.body
  simp only [UScalar.lt_equiv, Slice.len_val, hi, ↓reduceIte]
  step
  step
  step
  step
  step
  step
  step
  step
  · have hb : i5.val ≤ 255 := by
      simpa [i5_post, UScalar.val_and] using (Nat.and_le_right : i4.val &&& 255 ≤ 255)
    have he : table_index.val = i5.val := by rw [table_index_post]; exact CrcUpdate128.cast_index _ (by omega)
    have ha : a.length = 256 := by simp
    omega
  step
  step
  step
  refine ⟨i8, ?_, i8_post⟩
  congr 1
  congr 1
  have hindex : CrcUpdate128.indexWord state bytes.val[i.val] = i5 := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    rw [i5_post1, i4_post1, i1_post1, i3_post, i2_post]
    rfl
  have hidx : table_index.val = i5.val := by
    rw [table_index_post]
    apply CrcUpdate128.cast_index
    have hb := CrcUpdate128.indexWord_bound state bytes.val[i.val]
    rwa [hindex] at hb
  unfold CrcUpdate128.lookup
  rw [hindex, base_row]
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  have hi5 : i5.val < table.val[0].val.length := by simpa [← hindex] using CrcUpdate128.indexWord_bound state bytes.val[i.val]
  simpa only [UScalar.bv_xor, i6_post, a_post, hidx, i7_post1, UScalar.bv_mk, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi5, Option.getD_some] using crc1_post1

theorem tail0 (t : Table) (bytes : Slice U8) (initial : U128) (start : Usize)
    (hstart : start.val ≤ bytes.val.length) :
    WP.spec (CrcBody.crc128.update_table_loop2 initial t bytes (Slice.len bytes) start)
      (fun out => out = CrcUpdate128.run (base t) initial (bytes.val.drop start.val)) := by
  unfold CrcBody.crc128.update_table_loop2
  apply loop.spec_decr_nat
    (measure := fun x : U128 × Usize => bytes.val.length - x.2.val)
    (inv := fun x : U128 × Usize => x.2.val ≤ bytes.val.length ∧
      CrcUpdate128.run (base t) x.1 (bytes.val.drop x.2.val) =
        CrcUpdate128.run (base t) initial (bytes.val.drop start.val))
  · rintro ⟨state,i⟩ ⟨hi,hr⟩
    dsimp only at hi hr
    by_cases hlt : i.val < bytes.val.length
    · apply WP.spec_mono (tail_body0 t bytes state i hlt)
      rintro _ ⟨j, rfl, hj⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.drop_eq_getElem_cons hlt] at hr
      simpa only [CrcUpdate128.run, List.foldl_cons, hj] using hr
    · unfold CrcBody.crc128.update_table_loop2.body
      simp only [UScalar.lt_equiv, Slice.len_val, hlt, ↓reduceIte, WP.spec_ok]
      have heq : i.val = bytes.val.length := by omega
      simpa [CrcUpdate128.run, heq] using hr
  · exact ⟨hstart, rfl⟩


theorem tail_body1 (table : Table) (bytes : Slice U8) (state : U128) (i : Usize)
    (hi : i.val < bytes.val.length) :
    WP.spec (CrcBody.crc128.update_table_loop1.body table bytes (Slice.len bytes) state i)
      (fun out => ∃ j, out = .cont (CrcUpdate128Reflected.lookup (base table) state bytes.val[i.val], j) ∧
        j.val = i.val + 1) := by
  unfold CrcBody.crc128.update_table_loop1.body
  simp only [UScalar.lt_equiv, Slice.len_val, hi, ↓reduceIte]
  step
  step
  step
  step
  step
  step
  step
  · have hb : i4.val ≤ 255 := by
      simpa [i4_post, UScalar.val_and] using (Nat.and_le_right : i3.val &&& 255 ≤ 255)
    have he : table_index.val = i4.val := by rw [table_index_post]; exact CrcUpdate128Reflected.cast_index _ (by omega)
    have ha : a.length = 256 := by simp
    omega
  step
  step
  step
  refine ⟨i7, ?_, i7_post⟩
  congr 1
  congr 1
  have hindex : CrcUpdate128Reflected.indexWord state bytes.val[i.val] = i4 := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    rw [i4_post1, i3_post1, i2_post, i1_post]
    rfl
  have hidx : table_index.val = i4.val := by
    rw [table_index_post]
    apply CrcUpdate128Reflected.cast_index
    have hb := CrcUpdate128Reflected.indexWord_bound state bytes.val[i.val]
    rwa [hindex] at hb
  unfold CrcUpdate128Reflected.lookup
  rw [hindex, base_row]
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  have hi4 : i4.val < table.val[0].val.length := by simpa [← hindex] using CrcUpdate128Reflected.indexWord_bound state bytes.val[i.val]
  simpa only [UScalar.bv_xor, i5_post, a_post, hidx, i6_post1, UScalar.bv_mk,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi4, Option.getD_some] using crc1_post1

theorem tail1 (t : Table) (bytes : Slice U8) (initial : U128) (start : Usize)
    (hstart : start.val ≤ bytes.val.length) :
    WP.spec (CrcBody.crc128.update_table_loop1 initial t bytes (Slice.len bytes) start)
      (fun out => out = CrcUpdate128Reflected.run (base t) initial (bytes.val.drop start.val)) := by
  unfold CrcBody.crc128.update_table_loop1
  apply loop.spec_decr_nat
    (measure := fun x : U128 × Usize => bytes.val.length - x.2.val)
    (inv := fun x : U128 × Usize => x.2.val ≤ bytes.val.length ∧
      CrcUpdate128Reflected.run (base t) x.1 (bytes.val.drop x.2.val) =
        CrcUpdate128Reflected.run (base t) initial (bytes.val.drop start.val))
  · rintro ⟨state,i⟩ ⟨hi,hr⟩
    dsimp only at hi hr
    by_cases hlt : i.val < bytes.val.length
    · apply WP.spec_mono (tail_body1 t bytes state i hlt)
      rintro _ ⟨j, rfl, hj⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.drop_eq_getElem_cons hlt] at hr
      simpa only [CrcUpdate128Reflected.run, List.foldl_cons, hj] using hr
    · unfold CrcBody.crc128.update_table_loop1.body
      simp only [UScalar.lt_equiv, Slice.len_val, hlt, ↓reduceIte, WP.spec_ok]
      have heq : i.val = bytes.val.length := by omega
      simpa [CrcUpdate128Reflected.run, heq] using hr
  · exact ⟨hstart, rfl⟩


abbrev Crc128 := CrcBody.Crc U128 (CrcBody.Table 16#usize) Table
abbrev Digest128 := CrcBody.Digest U128 (CrcBody.Table 16#usize) Table

theorem drop_group (bytes : Slice U8) (i : Usize) (hi : i.val + 16 ≤ bytes.val.length) :
    bytes.val.drop i.val = group bytes i hi ++ bytes.val.drop (i.val + 16) := by
    unfold group
    rw [List.drop_eq_getElem_cons (show i.val < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 1 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 2 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 3 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 4 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 5 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 6 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 7 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 8 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 9 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 10 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 11 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 12 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 13 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 14 < bytes.val.length by omega)]
    rw [List.drop_eq_getElem_cons (show i.val + 15 < bytes.val.length by omega)]
    rfl


theorem run_append {w : Nat} (r : Bool) (p s : BitVec w) (xs ys : List (BitVec 8)) :
    CrcPartialSpec.run r p s (xs ++ ys) =
      CrcPartialSpec.run r p (CrcPartialSpec.run r p s xs) ys := by
  cases r <;> simp [CrcPartialSpec.run, CrcFullWidthSpec.run, CrcCanonicalWide.run,
    CrcReflectedWide.run, List.foldl_append]

def Inv {w : Nat} (r : Bool) (p s : BitVec w) (bytes : Slice U8)
    (pair : U128 × Usize) : Prop :=
  pair.2.val ≤ bytes.val.length ∧ ∃ v : BitVec w,
    pair.1.bv = CrcPartialSpec.physical 128 r v ∧
    CrcPartialSpec.run r p v ((bytes.val.drop pair.2.val).map UScalar.bv) =
      CrcPartialSpec.run r p s (bytes.val.map UScalar.bv)

theorem chunks {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 128) (r : Bool)
    (p s : BitVec w) (t : Table) (ht : Coherent r p t)
    (bytes : Slice U8) (hg : CrcSlice8.Guard bytes) :
    WP.spec (CrcBody.crc128.update_table_loop0
      (UScalar.mk (ty := .U128) (CrcPartialSpec.physical 128 r s))
      t bytes (Slice.len bytes) 0#usize r) (Inv r p s bytes) := by
  unfold CrcBody.crc128.update_table_loop0
  unfold CrcSlice8.Guard at hg
  apply loop.spec_decr_nat
    (measure := fun x : U128 × Usize => bytes.val.length - x.2.val)
    (inv := Inv r p s bytes)
  · rintro ⟨state,i⟩ ⟨hi,v,hs,hr⟩
    dsimp only at hi hr hs
    by_cases hlt : i.val + 16 ≤ bytes.val.length
    · apply WP.spec_mono (body_spec r t bytes state i hlt)
      rintro _ ⟨j,rfl,hj⟩
      simp only [Inv]
      refine ⟨⟨by omega, CrcPartialSpec.run r p v ((group bytes i hlt).map UScalar.bv), ?_, ?_⟩, by omega⟩
      · rw [block_eq r p t ht, hs]
        exact lanes_canonical hw hN (by decide) (by decide) r p v _ rfl
      · rw [drop_group bytes i hlt, List.map_append, run_append] at hr
        rw [hj]
        exact hr
    · unfold CrcBody.crc128.update_table_loop0.body
      obtain ⟨j, hj, hval⟩ := CrcSlice8.offset i 16#usize (by change i.val + 16 ≤ _; omega)
      have hgt : ¬ j ≤ Slice.len bytes := by scalar_tac
      simp only [hj, bind_ok, hgt, ↓reduceIte, WP.spec_ok]
      exact ⟨hi, v, hs, hr⟩
  · exact ⟨by simp, s, rfl, by simp⟩

theorem update_table16_encoded (self : Crc128) (bytes : Slice U8) (hg : CrcSlice8.Guard bytes)
    (poly state : BitVec self.algorithm.width.val)
    (hw : 1 ≤ self.algorithm.width.val ∧ self.algorithm.width.val ≤ 128)
    (ht : Coherent self.algorithm.refin poly self.data) :
    ∃ out, CrcBody.crc128.CrcU128Table.update self
      (UScalar.mk (ty := .U128) (CrcPartialSpec.physical 128 self.algorithm.refin state)) bytes = .ok out ∧
      out.bv = CrcPartialSpec.physical 128 self.algorithm.refin
        (CrcPartialSpec.run self.algorithm.refin poly state (bytes.val.map UScalar.bv)) := by
  obtain ⟨⟨next,j⟩,hnext,hj,v,hs,hr⟩ := crc.total_result
    (chunks hw.1 hw.2 self.algorithm.refin poly state self.data ht bytes hg)
  dsimp only at hj hs hr
  let one : CrcPublic128.Crc128 := ⟨self.algorithm, base self.data⟩
  have hbase : TableCoherent self.algorithm.refin poly one.data := ht.1
  have he : next = UScalar.mk (ty := .U128) (CrcPartialSpec.physical 128 self.algorithm.refin v) :=
    (UScalar.eq_equiv_bv_eq _ _).mpr hs
  unfold CrcBody.crc128.CrcU128Table.update CrcBody.crc128.update_table
  simp only [show (16#usize : Usize) > 0#usize by decide, ↓reduceIte, hnext, bind_ok]
  rw [← hr]
  cases hflag : self.algorithm.refin
  · rw [hflag] at hbase he
    obtain ⟨out, ho, hv⟩ := crc.total_result (tail0 self.data bytes next j hj)
    rw [he] at hv
    refine ⟨out, ?_, (congrArg UScalar.bv hv).trans
      (table_run_nonref hw.1 hw.2 poly v one (bytes.val.drop j.val) hbase)⟩
    exact ho
  · rw [hflag] at hbase he
    obtain ⟨out, ho, hv⟩ := crc.total_result (tail1 self.data bytes next j hj)
    rw [he] at hv
    refine ⟨out, ?_, (congrArg UScalar.bv hv).trans
      (table_run_reflected hw.1 hw.2 poly v one (bytes.val.drop j.val) hbase)⟩
    exact ho

theorem checksum_table16 (self : Crc128) (bytes : Slice U8) (hg : CrcSlice8.Guard bytes)
    (poly initial xorout : BitVec self.algorithm.width.val)
    (hw : 1 ≤ self.algorithm.width.val ∧ self.algorithm.width.val ≤ 128)
    (_hp : self.algorithm.poly.bv = poly.setWidth 128)
    (hi : self.algorithm.init.bv = initial.setWidth 128)
    (hx : self.algorithm.xorout.bv = xorout.setWidth 128)
    (ht : Coherent self.algorithm.refin poly self.data) :
    ∃ out, CrcBody.crc128.CrcU128Table.checksum self bytes = .ok out ∧
      out.bv = (CrcPartialSpec.checksum self.algorithm.refin self.algorithm.refout
        poly initial xorout (bytes.val.map UScalar.bv)).setWidth 128 := by
  have hl : self.algorithm.init.bv.setWidth self.algorithm.width.val = initial := by
    rw [hi, BitVec.setWidth_setWidth_of_le initial hw.2]
    simp
  have hinit := CrcWidthEndpoints.init128_eq_encoded self.algorithm self.algorithm.init hw
  rw [hl] at hinit
  obtain ⟨mid, hm, hmid⟩ := update_table16_encoded self bytes hg poly initial hw ht
  let resultState : BitVec self.algorithm.width.val :=
    CrcPartialSpec.run self.algorithm.refin poly initial (bytes.val.map (fun b : U8 => b.bv))
  have hmid' : mid.bv = CrcWidthEndpoints.storedEncode 128 self.algorithm.refin resultState := hmid
  obtain ⟨out, ho, hv⟩ := CrcWidthEndpoints.finalize128_encoded self.algorithm mid xorout resultState hw hx hmid'
  refine ⟨out, ?_, hv⟩
  simp only [CrcBody.crc128.CrcU128Table.checksum, hinit, hm, ho, bind_ok]

theorem digest_update_table16 (self : Digest128) (bytes : Slice U8) (hg : CrcSlice8.Guard bytes)
    (poly state : BitVec self.crc.algorithm.width.val)
    (hw : 1 ≤ self.crc.algorithm.width.val ∧ self.crc.algorithm.width.val ≤ 128)
    (_hp : self.crc.algorithm.poly.bv = poly.setWidth 128)
    (hs : self.value.bv = CrcPartialSpec.physical 128 self.crc.algorithm.refin state)
    (ht : Coherent self.crc.algorithm.refin poly self.crc.data) :
    ∃ out, CrcBody.crc128.DigestAU128Table.update self bytes = .ok out ∧ out.crc = self.crc ∧
      out.value.bv = CrcPartialSpec.physical 128 self.crc.algorithm.refin
        (CrcPartialSpec.run self.crc.algorithm.refin poly state (bytes.val.map UScalar.bv)) := by
  obtain ⟨mid, hm, hv⟩ := update_table16_encoded self.crc bytes hg poly state hw ht
  have he : self.value = UScalar.mk (ty := .U128) (CrcPartialSpec.physical 128 self.crc.algorithm.refin state) := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    exact hs
  refine ⟨{self with value := mid}, ?_, rfl, hv⟩
  simp only [CrcBody.crc128.DigestAU128Table.update, he, hm, bind_ok]

end CrcSlice128
