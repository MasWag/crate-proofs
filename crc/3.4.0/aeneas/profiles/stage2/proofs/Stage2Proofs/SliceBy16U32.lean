import Stage2Proofs.Partial32
import Stage2Proofs.SliceBy16U8
import Stage2Proofs.SliceWide

open Aeneas Aeneas.Std Aeneas.Std.WP
namespace CrcSlice32
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
abbrev Table := Array (Array U32 256#usize) 16#usize

def lane (t : Table) (k : Nat) (hk : k < 16) (x : U8) : U32 :=
  (t.val[k]'(by scalar_tac)).val[x.val]'(by have h := x.hmax; scalar_tac)

open CrcSliceWide
def byteAt (r : Bool) (s : U32) (k : Nat) : U8 :=
  UScalar.cast .U8 (UScalar.mk (ty := .U32) (s.bv >>> (if r then 8*k else 24-8*k)))

def block (r : Bool) (t : Table) (bytes : Slice U8) (state : U32) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) : U32 :=
  lane t 0 (by decide) (bytes.val[i.val + 15]'(by omega)) ^^^
  lane t 1 (by decide) (bytes.val[i.val + 14]'(by omega)) ^^^
  lane t 2 (by decide) (bytes.val[i.val + 13]'(by omega)) ^^^
  lane t 3 (by decide) (bytes.val[i.val + 12]'(by omega)) ^^^
  lane t 4 (by decide) (bytes.val[i.val + 11]'(by omega)) ^^^
  lane t 5 (by decide) (bytes.val[i.val + 10]'(by omega)) ^^^
  lane t 6 (by decide) (bytes.val[i.val + 9]'(by omega)) ^^^
  lane t 7 (by decide) (bytes.val[i.val + 8]'(by omega)) ^^^
  lane t 8 (by decide) (bytes.val[i.val + 7]'(by omega)) ^^^
  lane t 9 (by decide) (bytes.val[i.val + 6]'(by omega)) ^^^
  lane t 10 (by decide) (bytes.val[i.val + 5]'(by omega)) ^^^
  lane t 11 (by decide) (bytes.val[i.val + 4]'(by omega)) ^^^
  lane t 12 (by decide) (bytes.val[i.val + 3]'(by omega) ^^^ byteAt r state 3) ^^^
  lane t 13 (by decide) (bytes.val[i.val + 2]'(by omega) ^^^ byteAt r state 2) ^^^
  lane t 14 (by decide) (bytes.val[i.val + 1]'(by omega) ^^^ byteAt r state 1) ^^^
  lane t 15 (by decide) (bytes.val[i.val + 0]'(by omega) ^^^ byteAt r state 0)



def base (t : Table) : CrcUpdate32.Table := Array.repeat 1#usize t.val[0]
def Coherent {w : Nat} (r : Bool) (p : BitVec w) (t : Table) : Prop :=
  (∀ x : U8, (CrcPublic32.tableRead (base t) x).bv = CrcPartialSpec.tableEntry 32 r p x.bv) ∧
  ∀ k hk (x : U8), (lane t k hk x).bv =
    (advance r (CrcPartialSpec.physical 32 r p))^[k+1] (inject 32 r x.bv)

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

theorem byteAt_bv (r : Bool) (s : U32) (k : Nat) (h : k < 4) :
    (byteAt r s k).bv = headByte r ((shift r)^[k] s.bv) := by
  rw [head_shift r s.bv k (by omega)]
  rfl

theorem four (r : Bool) (x : BitVec 32) :
    shift r (shift r (shift r (shift r x))) = 0 := by
  cases r <;> simp [shift, ← BitVec.shiftLeft_add, ← BitVec.shiftRight_add]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

theorem block_eq {w : Nat} (r : Bool) (p : BitVec w) (t : Table)
    (ht : Coherent r p t) (bytes : Slice U8) (state : U32) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) :
    (block r t bytes state i hi).bv =
      lanes r (CrcPartialSpec.physical 32 r p) state.bv ((group bytes i hi).map UScalar.bv) := by
  have hz : shift r (0 : BitVec 32) = 0 := by cases r <;> simp [shift]
  have hb : headByte r (0 : BitVec 32) = 0 := by cases r <;> simp [headByte]
  simp only [block, group, List.map_cons, List.map_nil, UScalar.bv_xor, ht.2,
    byteAt_bv r state 0 (by decide), byteAt_bv r state 1 (by decide),
    byteAt_bv r state 2 (by decide), byteAt_bv r state 3 (by decide),
    Function.iterate_succ_apply, Function.iterate_zero_apply, lanes, four, hz, hb, List.length_cons, List.length_nil]
  simp

theorem index_ok (x : U8) (a : Array U32 256#usize) :
    (UScalar.cast .Usize x).val < a.length := by scalar_tac

theorem state_shift (s : U32) (k : Nat) :
    (UScalar.mk (ty := .U32) (s.bv >>> k)).val = s.val >>> k := by rfl

theorem body_spec (r : Bool) (t : Table) (bytes : Slice U8) (state : U32) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) :
    WP.spec (CrcBody.crc32.update_table_loop0.body t bytes (Slice.len bytes) r state i)
      (fun out => ∃ j, out = .cont (block r t bytes state i hi, j) ∧ j.val = i.val + 16) := by
  unfold CrcBody.crc32.update_table_loop0.body
  step
  have hle : i1 ≤ Slice.len bytes := by scalar_tac
  cases r <;> simp only [hle, ↓reduceIte, Bool.false_eq_true, Aeneas.Std.lift, bind_ok]
  all_goals repeat' step
  all_goals first
    | apply index_ok
    | (refine ⟨i1, ?_, i1_post⟩; unfold block lane; simp_all [byteAt, state_shift, Array.repeat])



def TableCoherent {w : Nat} (refin : Bool) (poly : BitVec w) (table : CrcUpdate32.Table) : Prop :=
  ∀ byte : U8, (CrcPublic32.tableRead table byte).bv = CrcPartialSpec.tableEntry 32 refin poly byte.bv

def surrogate {w : Nat} (self : CrcPublic32.Crc32) (poly : BitVec w) : CrcPublic32.Crc32 :=
  {self with algorithm := {self.algorithm with poly := UScalar.mk (ty := .U32) (CrcWidthEncoding.encode 32 poly)}}

theorem table_run_nonref {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 32)
    (poly state : BitVec w) (self : CrcPublic32.Crc32) (bytes : List U8)
    (ht : TableCoherent false poly self.data) :
    (CrcUpdate32.run self.data (UScalar.mk (ty := .U32) (CrcWidthEncoding.encode 32 state)) bytes).bv =
      CrcWidthEncoding.encode 32 (CrcCanonicalWide.run poly state (bytes.map UScalar.bv)) := by
  have hc : CrcPublic32.Coherent32 (surrogate self poly) := by
    intro b
    have hb := ht b
    refine hb.trans ?_
    change CrcWidthEncoding.encode 32 (CrcCanonicalWide.byteStep poly 0 b.bv) = _
    rw [CrcWidthEncoding.encode_byteStep hw hN]
    have hz : CrcWidthEncoding.encode 32 (0 : BitVec w) = 0 := by simp [CrcWidthEncoding.encode]
    rw [hz]
    rfl
  have hf := CrcPublic32.run_canonical (surrogate self poly) hc
    (UScalar.mk (ty := .U32) (CrcWidthEncoding.encode 32 state)) bytes
  exact hf.trans (CrcWidthEncoding.encode_run hw hN poly state (bytes.map (fun x : U8 => x.bv))).symm

theorem table_run_reflected {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 32)
    (poly state : BitVec w) (self : CrcPublic32.Crc32) (bytes : List U8)
    (ht : TableCoherent true poly self.data) :
    (CrcUpdate32Reflected.run self.data
      (UScalar.mk (ty := .U32) (CrcWidthEncoding.encode 32 state).reverse) bytes).bv =
      (CrcWidthEncoding.encode 32 (CrcReflectedWide.run poly state (bytes.map UScalar.bv))).reverse := by
  have hc : CrcReflectedTable32.Coherent (surrogate self poly) := by
    intro b
    have hb := ht b
    refine hb.trans ?_
    change (CrcWidthEncoding.encode 32 (CrcReflectedWide.byteStep poly 0 b.bv)).reverse = _
    rw [CrcWidthEndpoints.encode_reflected_byteStep hw hN]
    have hz : CrcWidthEncoding.encode 32 (0 : BitVec w) = 0 := by simp [CrcWidthEncoding.encode]
    rw [hz]
    rfl
  have hf := CrcReflectedTable32.run_canonical (surrogate self poly) hc
    (UScalar.mk (ty := .U32) (CrcWidthEncoding.encode 32 state).reverse) bytes
  have ha : (UScalar.mk (ty := .U32) (CrcWidthEncoding.encode 32 state).reverse).bv.reverse =
      CrcWidthEncoding.encode 32 state := BitVec.reverse_reverse_eq
  have hargs := congrArg (fun x : BitVec 32 => (CrcReflectedWide.run
    (CrcWidthEncoding.encode 32 poly) x (bytes.map UScalar.bv)).reverse) ha
  exact hf.trans (hargs.trans (congrArg BitVec.reverse
    (CrcWidthEndpoints.encode_reflected_run hw hN poly state (bytes.map (fun x : U8 => x.bv))).symm))

theorem base_row (t : Table) : (base t).val[0] = t.val[0] := by simp [base, Array.repeat]

theorem tail_body0 (table : Table) (bytes : Slice U8) (state : U32) (i : Usize)
    (hi : i.val < bytes.val.length) :
    WP.spec (CrcBody.crc32.update_table_loop2.body table bytes (Slice.len bytes) state i)
      (fun out => ∃ j, out = .cont (CrcUpdate32.lookup (base table) state bytes.val[i.val], j) ∧
        j.val = i.val + 1) := by
  unfold CrcBody.crc32.update_table_loop2.body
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
    scalar_tac
  step
  step
  step
  refine ⟨i8, ?_, i8_post⟩
  congr 1
  congr 1
  have hindex : CrcUpdate32.indexWord state bytes.val[i.val] = i5 := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    rw [i5_post1, i4_post1, i1_post1, i3_post, i2_post]
    rfl
  have hidx : table_index.val = i5.val := by rw [table_index_post]; exact U32.cast_Usize_val_eq _
  unfold CrcUpdate32.lookup
  rw [hindex, base_row]
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  have hi5 : i5.val < table.val[0].val.length := by simpa [← hindex] using CrcUpdate32.indexWord_bound state bytes.val[i.val]
  simpa only [UScalar.bv_xor, i6_post, a_post, hidx, i7_post1, UScalar.bv_mk, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi5, Option.getD_some] using crc1_post1

theorem tail0 (t : Table) (bytes : Slice U8) (initial : U32) (start : Usize)
    (hstart : start.val ≤ bytes.val.length) :
    WP.spec (CrcBody.crc32.update_table_loop2 initial t bytes (Slice.len bytes) start)
      (fun out => out = CrcUpdate32.run (base t) initial (bytes.val.drop start.val)) := by
  unfold CrcBody.crc32.update_table_loop2
  apply loop.spec_decr_nat
    (measure := fun x : U32 × Usize => bytes.val.length - x.2.val)
    (inv := fun x : U32 × Usize => x.2.val ≤ bytes.val.length ∧
      CrcUpdate32.run (base t) x.1 (bytes.val.drop x.2.val) =
        CrcUpdate32.run (base t) initial (bytes.val.drop start.val))
  · rintro ⟨state,i⟩ ⟨hi,hr⟩
    dsimp only at hi hr
    by_cases hlt : i.val < bytes.val.length
    · apply WP.spec_mono (tail_body0 t bytes state i hlt)
      rintro _ ⟨j, rfl, hj⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.drop_eq_getElem_cons hlt] at hr
      simpa only [CrcUpdate32.run, List.foldl_cons, hj] using hr
    · unfold CrcBody.crc32.update_table_loop2.body
      simp only [UScalar.lt_equiv, Slice.len_val, hlt, ↓reduceIte, WP.spec_ok]
      have heq : i.val = bytes.val.length := by omega
      simpa [CrcUpdate32.run, heq] using hr
  · exact ⟨hstart, rfl⟩


theorem tail_body1 (table : Table) (bytes : Slice U8) (state : U32) (i : Usize)
    (hi : i.val < bytes.val.length) :
    WP.spec (CrcBody.crc32.update_table_loop1.body table bytes (Slice.len bytes) state i)
      (fun out => ∃ j, out = .cont (CrcUpdate32Reflected.lookup (base table) state bytes.val[i.val], j) ∧
        j.val = i.val + 1) := by
  unfold CrcBody.crc32.update_table_loop1.body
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
    scalar_tac
  step
  step
  step
  refine ⟨i7, ?_, i7_post⟩
  congr 1
  congr 1
  have hindex : CrcUpdate32Reflected.indexWord state bytes.val[i.val] = i4 := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    rw [i4_post1, i3_post1, i2_post, i1_post]
    rfl
  have hidx : table_index.val = i4.val := by rw [table_index_post]; exact U32.cast_Usize_val_eq _
  unfold CrcUpdate32Reflected.lookup
  rw [hindex, base_row]
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  have hi4 : i4.val < table.val[0].val.length := by simpa [← hindex] using CrcUpdate32Reflected.indexWord_bound state bytes.val[i.val]
  simpa only [UScalar.bv_xor, i5_post, a_post, hidx, i6_post1, UScalar.bv_mk,
    List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi4, Option.getD_some] using crc1_post1

theorem tail1 (t : Table) (bytes : Slice U8) (initial : U32) (start : Usize)
    (hstart : start.val ≤ bytes.val.length) :
    WP.spec (CrcBody.crc32.update_table_loop1 initial t bytes (Slice.len bytes) start)
      (fun out => out = CrcUpdate32Reflected.run (base t) initial (bytes.val.drop start.val)) := by
  unfold CrcBody.crc32.update_table_loop1
  apply loop.spec_decr_nat
    (measure := fun x : U32 × Usize => bytes.val.length - x.2.val)
    (inv := fun x : U32 × Usize => x.2.val ≤ bytes.val.length ∧
      CrcUpdate32Reflected.run (base t) x.1 (bytes.val.drop x.2.val) =
        CrcUpdate32Reflected.run (base t) initial (bytes.val.drop start.val))
  · rintro ⟨state,i⟩ ⟨hi,hr⟩
    dsimp only at hi hr
    by_cases hlt : i.val < bytes.val.length
    · apply WP.spec_mono (tail_body1 t bytes state i hlt)
      rintro _ ⟨j, rfl, hj⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.drop_eq_getElem_cons hlt] at hr
      simpa only [CrcUpdate32Reflected.run, List.foldl_cons, hj] using hr
    · unfold CrcBody.crc32.update_table_loop1.body
      simp only [UScalar.lt_equiv, Slice.len_val, hlt, ↓reduceIte, WP.spec_ok]
      have heq : i.val = bytes.val.length := by omega
      simpa [CrcUpdate32Reflected.run, heq] using hr
  · exact ⟨hstart, rfl⟩


abbrev Crc32 := CrcBody.Crc U32 (CrcBody.Table 16#usize) Table
abbrev Digest32 := CrcBody.Digest U32 (CrcBody.Table 16#usize) Table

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
    (pair : U32 × Usize) : Prop :=
  pair.2.val ≤ bytes.val.length ∧ ∃ v : BitVec w,
    pair.1.bv = CrcPartialSpec.physical 32 r v ∧
    CrcPartialSpec.run r p v ((bytes.val.drop pair.2.val).map UScalar.bv) =
      CrcPartialSpec.run r p s (bytes.val.map UScalar.bv)

theorem chunks {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 32) (r : Bool)
    (p s : BitVec w) (t : Table) (ht : Coherent r p t)
    (bytes : Slice U8) (hg : CrcSlice8.Guard bytes) :
    WP.spec (CrcBody.crc32.update_table_loop0
      (UScalar.mk (ty := .U32) (CrcPartialSpec.physical 32 r s))
      t bytes (Slice.len bytes) 0#usize r) (Inv r p s bytes) := by
  unfold CrcBody.crc32.update_table_loop0
  unfold CrcSlice8.Guard at hg
  apply loop.spec_decr_nat
    (measure := fun x : U32 × Usize => bytes.val.length - x.2.val)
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
    · unfold CrcBody.crc32.update_table_loop0.body
      obtain ⟨j, hj, hval⟩ := CrcSlice8.offset i 16#usize (by change i.val + 16 ≤ _; omega)
      have hgt : ¬ j ≤ Slice.len bytes := by scalar_tac
      simp only [hj, bind_ok, hgt, ↓reduceIte, WP.spec_ok]
      exact ⟨hi, v, hs, hr⟩
  · exact ⟨by simp, s, rfl, by simp⟩

theorem update_table16_encoded (self : Crc32) (bytes : Slice U8) (hg : CrcSlice8.Guard bytes)
    (poly state : BitVec self.algorithm.width.val)
    (hw : 1 ≤ self.algorithm.width.val ∧ self.algorithm.width.val ≤ 32)
    (ht : Coherent self.algorithm.refin poly self.data) :
    ∃ out, CrcBody.crc32.CrcU32Table.update self
      (UScalar.mk (ty := .U32) (CrcPartialSpec.physical 32 self.algorithm.refin state)) bytes = .ok out ∧
      out.bv = CrcPartialSpec.physical 32 self.algorithm.refin
        (CrcPartialSpec.run self.algorithm.refin poly state (bytes.val.map UScalar.bv)) := by
  obtain ⟨⟨next,j⟩,hnext,hj,v,hs,hr⟩ := crc.total_result
    (chunks hw.1 hw.2 self.algorithm.refin poly state self.data ht bytes hg)
  dsimp only at hj hs hr
  let one : CrcPublic32.Crc32 := ⟨self.algorithm, base self.data⟩
  have hbase : TableCoherent self.algorithm.refin poly one.data := ht.1
  have he : next = UScalar.mk (ty := .U32) (CrcPartialSpec.physical 32 self.algorithm.refin v) :=
    (UScalar.eq_equiv_bv_eq _ _).mpr hs
  unfold CrcBody.crc32.CrcU32Table.update CrcBody.crc32.update_table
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

theorem checksum_table16 (self : Crc32) (bytes : Slice U8) (hg : CrcSlice8.Guard bytes)
    (poly initial xorout : BitVec self.algorithm.width.val)
    (hw : 1 ≤ self.algorithm.width.val ∧ self.algorithm.width.val ≤ 32)
    (_hp : self.algorithm.poly.bv = poly.setWidth 32)
    (hi : self.algorithm.init.bv = initial.setWidth 32)
    (hx : self.algorithm.xorout.bv = xorout.setWidth 32)
    (ht : Coherent self.algorithm.refin poly self.data) :
    ∃ out, CrcBody.crc32.CrcU32Table.checksum self bytes = .ok out ∧
      out.bv = (CrcPartialSpec.checksum self.algorithm.refin self.algorithm.refout
        poly initial xorout (bytes.val.map UScalar.bv)).setWidth 32 := by
  have hl : self.algorithm.init.bv.setWidth self.algorithm.width.val = initial := by
    rw [hi, BitVec.setWidth_setWidth_of_le initial hw.2]
    simp
  have hinit := CrcWidthEndpoints.init32_eq_encoded self.algorithm self.algorithm.init hw
  rw [hl] at hinit
  obtain ⟨mid, hm, hmid⟩ := update_table16_encoded self bytes hg poly initial hw ht
  let resultState : BitVec self.algorithm.width.val :=
    CrcPartialSpec.run self.algorithm.refin poly initial (bytes.val.map (fun b : U8 => b.bv))
  have hmid' : mid.bv = CrcWidthEndpoints.storedEncode 32 self.algorithm.refin resultState := hmid
  obtain ⟨out, ho, hv⟩ := CrcWidthEndpoints.finalize32_encoded self.algorithm mid xorout resultState hw hx hmid'
  refine ⟨out, ?_, hv⟩
  simp only [CrcBody.crc32.CrcU32Table.checksum, hinit, hm, ho, bind_ok]

theorem digest_update_table16 (self : Digest32) (bytes : Slice U8) (hg : CrcSlice8.Guard bytes)
    (poly state : BitVec self.crc.algorithm.width.val)
    (hw : 1 ≤ self.crc.algorithm.width.val ∧ self.crc.algorithm.width.val ≤ 32)
    (_hp : self.crc.algorithm.poly.bv = poly.setWidth 32)
    (hs : self.value.bv = CrcPartialSpec.physical 32 self.crc.algorithm.refin state)
    (ht : Coherent self.crc.algorithm.refin poly self.crc.data) :
    ∃ out, CrcBody.crc32.DigestAU32Table.update self bytes = .ok out ∧ out.crc = self.crc ∧
      out.value.bv = CrcPartialSpec.physical 32 self.crc.algorithm.refin
        (CrcPartialSpec.run self.crc.algorithm.refin poly state (bytes.val.map UScalar.bv)) := by
  obtain ⟨mid, hm, hv⟩ := update_table16_encoded self.crc bytes hg poly state hw ht
  have he : self.value = UScalar.mk (ty := .U32) (CrcPartialSpec.physical 32 self.crc.algorithm.refin state) := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    exact hs
  refine ⟨{self with value := mid}, ?_, rfl, hv⟩
  simp only [CrcBody.crc32.DigestAU32Table.update, he, hm, bind_ok]

end CrcSlice32
