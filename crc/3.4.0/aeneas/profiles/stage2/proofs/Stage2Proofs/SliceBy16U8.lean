import Stage2Proofs.Partial8

/- Optimized u8 CRC processing for Table<16>. The canonical register model
   and byte-level computation are inherited from Partial8. The block algebra
   uses XOR linearity, separately from the generated loop's machine bounds. -/
open Aeneas Aeneas.Std Aeneas.Std.WP
namespace CrcSlice8
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
abbrev Table := Array (Array U8 256#usize) 16#usize

def lane (t : Table) (k : Nat) (hk : k < 16) (x : U8) : U8 :=
  (t.val[k]'(by scalar_tac)).val[x.val]'(by have h := x.hmax; scalar_tac)

def block (t : Table) (bytes : Slice U8) (state : U8) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) : U8 :=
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
  lane t 12 (by decide) (bytes.val[i.val + 3]'(by omega)) ^^^
  lane t 13 (by decide) (bytes.val[i.val + 2]'(by omega)) ^^^
  lane t 14 (by decide) (bytes.val[i.val + 1]'(by omega)) ^^^
  lane t 15 (by decide) (bytes.val[i.val + 0]'(by omega) ^^^ state)

def base (t : Table) : CrcUpdate8.Table :=
  Array.repeat 1#usize (t.val[0])

def Coherent {w : Nat} (refin : Bool) (poly : BitVec w) (t : Table) : Prop :=
  CrcPartial8.TableCoherent refin poly (base t) ∧
    ∀ (k : Nat) (hk : k < 16) (x : U8), lane t k hk x =
      (CrcUpdate8.tableRead (base t))^[k+1] x

theorem lane_zero (t : Table) (x : U8) :
    CrcUpdate8.tableRead (base t) x = lane t 0 (by decide) x := by simp [lane, base, CrcUpdate8.tableRead, Array.repeat]

theorem read_xor {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 8) (refin : Bool)
    (poly : BitVec w) (t : CrcUpdate8.Table)
    (ht : CrcPartial8.TableCoherent refin poly t) (x y : U8) :
    CrcUpdate8.tableRead t (x ^^^ y) =
      CrcUpdate8.tableRead t x ^^^ CrcUpdate8.tableRead t y := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  unfold CrcPartial8.TableCoherent at ht
  simp only [UScalar.bv_xor, ht]
  have hz : CrcWidthEncoding.encode 8 (0 : BitVec w) = 0 := by simp [CrcWidthEncoding.encode]
  cases refin with
  | false =>
    change CrcWidthEncoding.encode 8 (CrcCanonicalWide.byteStep poly 0 (x.bv ^^^ y.bv)) =
      CrcWidthEncoding.encode 8 (CrcCanonicalWide.byteStep poly 0 x.bv) ^^^
      CrcWidthEncoding.encode 8 (CrcCanonicalWide.byteStep poly 0 y.bv)
    simp only [CrcWidthEncoding.encode_byteStep hw hN, hz,
      show ∀ b, CrcCanonicalWide.byteStep (CrcWidthEncoding.encode 8 poly) 0 b =
        CrcCanonical8.byteStep (CrcWidthEncoding.encode 8 poly) 0 b from fun _ => rfl,
      CrcCanonical8.byteStep_injection]
    simp
    exact CrcCanonicalWide.polynomialRun_xor _ _ _ _
  | true =>
    change (CrcWidthEncoding.encode 8 (CrcReflectedWide.byteStep poly 0 (x.bv ^^^ y.bv))).reverse =
      (CrcWidthEncoding.encode 8 (CrcReflectedWide.byteStep poly 0 x.bv)).reverse ^^^
      (CrcWidthEncoding.encode 8 (CrcReflectedWide.byteStep poly 0 y.bv)).reverse
    simp only [CrcWidthEndpoints.encode_reflected_byteStep hw hN, hz,
      CrcReflectedWide.byteStep_injection (by decide : 8 ≤ 8)]
    simp [show (0#8).reverse = 0 by decide]
    exact CrcReflectedWide.polynomialRun_xor _ _ _ _

/-- Iterating the first row advances the register by the corresponding number
    of zero bytes. This relates the lane recurrence to the register model. -/
theorem zero_bytes (t : CrcUpdate8.Table) (x : U8) (k : Nat) :
    CrcUpdate8.run t x (List.replicate k 0#u8) = (CrcUpdate8.tableRead t)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change CrcUpdate8.run t (CrcUpdate8.tableRead t (x ^^^ 0#u8)) _ = _
    have hzero : x ^^^ 0#u8 = x := by
      apply (UScalar.eq_equiv_bv_eq _ _).mpr
      change x.bv ^^^ (0 : BitVec 8) = x.bv
      simp
    rw [hzero, ih]
    rfl

theorem lane_canonical {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 8) (refin : Bool)
    (poly : BitVec w) (t : Table) (ht : Coherent refin poly t)
    (k : Nat) (hk : k < 16) (x : U8) :
    (lane t k hk x).bv = CrcPartialSpec.physical 8 refin
      (CrcPartialSpec.run refin poly (CrcPartialSpec.byteStep refin poly 0 x.bv)
        ((List.replicate k 0#u8).map UScalar.bv)) := by
  have ht0 := ht.1 x
  have h : CrcUpdate8.tableRead (base t) x = UScalar.mk (ty := .U8)
      (CrcPartialSpec.tableEntry 8 refin poly x.bv) :=
    (UScalar.eq_equiv_bv_eq _ _).mpr ht0
  rw [ht.2, Function.iterate_succ_apply, ← zero_bytes, h]
  exact CrcPartial8.table_run hw hN _ _ _ _ _ ht.1

theorem ux_comm (x y : U8) : x ^^^ y = y ^^^ x := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  exact BitVec.xor_comm _ _

theorem ux_assoc (x y z : U8) : (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) := by
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  exact BitVec.xor_assoc _ _ _

theorem iter_xor (f : U8 → U8) (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (n : Nat) (x y : U8) : f^[n] (x ^^^ y) = f^[n] x ^^^ f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h, Function.iterate_succ_apply' f n x,
      Function.iterate_succ_apply' f n y]

theorem iter_cons (f : U8 → U8) (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (n : Nat) (x y : U8) :
    f^[n] (f x ^^^ y) = f^[n] y ^^^ f^[n+1] x := by
  rw [iter_xor f h, ux_comm]
  rfl

theorem linear_block (f : U8 → U8) (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (s x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : U8) :
    f^[1] x15 ^^^
    f^[2] x14 ^^^
    f^[3] x13 ^^^
    f^[4] x12 ^^^
    f^[5] x11 ^^^
    f^[6] x10 ^^^
    f^[7] x9 ^^^
    f^[8] x8 ^^^
    f^[9] x7 ^^^
    f^[10] x6 ^^^
    f^[11] x5 ^^^
    f^[12] x4 ^^^
    f^[13] x3 ^^^
    f^[14] x2 ^^^
    f^[15] x1 ^^^
    f^[16] (x0 ^^^ s) =
    f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (s ^^^ x0) ^^^ x1) ^^^ x2) ^^^ x3) ^^^ x4) ^^^ x5) ^^^ x6) ^^^ x7) ^^^ x8) ^^^ x9) ^^^ x10) ^^^ x11) ^^^ x12) ^^^ x13) ^^^ x14) ^^^ x15) := by
  simp only [ux_assoc]
  conv =>
    rhs
    rw [ux_comm s x0]
    change f^[1] _
    rw [iter_cons f h 1]
    rw [iter_cons f h 2]
    rw [iter_cons f h 3]
    rw [iter_cons f h 4]
    rw [iter_cons f h 5]
    rw [iter_cons f h 6]
    rw [iter_cons f h 7]
    rw [iter_cons f h 8]
    rw [iter_cons f h 9]
    rw [iter_cons f h 10]
    rw [iter_cons f h 11]
    rw [iter_cons f h 12]
    rw [iter_cons f h 13]
    rw [iter_cons f h 14]
    rw [iter_cons f h 15]

theorem block_run {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 8) (refin : Bool)
    (poly : BitVec w) (t : Table) (ht : Coherent refin poly t)
    (bytes : Slice U8) (state : U8) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) :
    CrcUpdate8.run (base t) (block t bytes state i hi) (bytes.val.drop (i.val + 16)) =
      CrcUpdate8.run (base t) state (bytes.val.drop i.val) := by
  have hx := read_xor hw hN refin poly (base t) ht.1
  have expand : bytes.val.drop i.val =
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
      bytes.val[i.val + 15]'(by omega) ::
      bytes.val.drop (i.val + 16) := by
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
  conv => rhs; rw [expand]
  apply congrArg (fun s => CrcUpdate8.run (base t) s (bytes.val.drop (i.val + 16)))
  unfold block
  simp only [ht.2]
  exact linear_block (CrcUpdate8.tableRead (base t)) hx state
    (bytes.val[i.val + 0]'(by omega))
    (bytes.val[i.val + 1]'(by omega))
    (bytes.val[i.val + 2]'(by omega))
    (bytes.val[i.val + 3]'(by omega))
    (bytes.val[i.val + 4]'(by omega))
    (bytes.val[i.val + 5]'(by omega))
    (bytes.val[i.val + 6]'(by omega))
    (bytes.val[i.val + 7]'(by omega))
    (bytes.val[i.val + 8]'(by omega))
    (bytes.val[i.val + 9]'(by omega))
    (bytes.val[i.val + 10]'(by omega))
    (bytes.val[i.val + 11]'(by omega))
    (bytes.val[i.val + 12]'(by omega))
    (bytes.val[i.val + 13]'(by omega))
    (bytes.val[i.val + 14]'(by omega))
    (bytes.val[i.val + 15]'(by omega))

theorem offset (i k : Usize) (h : i.val + k.val ≤ Usize.max) :
    ∃ j, (i + k : Result Usize) = .ok j ∧ j.val = i.val + k.val :=
  crc.total_result (UScalar.add_spec (by scalar_tac))

theorem body_spec (t : Table) (bytes : Slice U8) (state : U8) (i : Usize)
    (hi : i.val + 16 ≤ bytes.val.length) :
    WP.spec (CrcBody.crc8.update_table_loop0.body t bytes (Slice.len bytes) state i)
      (fun out => ∃ j, out = .cont (block t bytes state i hi, j) ∧ j.val = i.val + 16) := by
  unfold CrcBody.crc8.update_table_loop0.body

  step
  have hle : i1 ≤ Slice.len bytes := by scalar_tac
  simp only [hle, ↓reduceIte]
  repeat' step
  all_goals first
    | (refine ⟨i1, ?_, i1_post⟩; unfold block lane; simp_all;
       apply (UScalar.eq_equiv_bv_eq _ _).mpr; exact crc1_post1)
    | (rename_i a; simp_all; done)
    | (simp only [Array.length]; scalar_tac)

/-- The Rust guard evaluates i + 16 before comparing to len. -/
def Guard (bytes : Slice U8) : Prop := bytes.val.length + 16 ≤ Usize.max

theorem chunks {w : Nat} (hw : 1 ≤ w) (hN : w ≤ 8) (refin : Bool)
    (poly : BitVec w) (t : Table) (ht : Coherent refin poly t)
    (bytes : Slice U8) (hg : Guard bytes) (initial : U8) :
    WP.spec (CrcBody.crc8.update_table_loop0 initial t bytes (Slice.len bytes) 0#usize)
      (fun p => p.2.val ≤ bytes.val.length ∧ CrcUpdate8.run (base t) p.1 (bytes.val.drop p.2.val) =
        CrcUpdate8.run (base t) initial bytes.val) := by
  unfold CrcBody.crc8.update_table_loop0
  unfold Guard at hg
  apply loop.spec_decr_nat
    (measure := fun x : U8 × Usize => bytes.val.length - x.2.val)
    (inv := fun x : U8 × Usize => x.2.val ≤ bytes.val.length ∧
      CrcUpdate8.run (base t) x.1 (bytes.val.drop x.2.val) =
        CrcUpdate8.run (base t) initial bytes.val)
  · rintro ⟨state,i⟩ ⟨hi,hr⟩
    dsimp only at hi hr
    by_cases hlt : i.val + 16 ≤ bytes.val.length
    · apply WP.spec_mono (body_spec t bytes state i hlt)
      rintro _ ⟨j,rfl,hj⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [hj, block_run hw hN refin poly t ht]
      exact hr
    · unfold CrcBody.crc8.update_table_loop0.body
      obtain ⟨j, hj, hval⟩ := offset i 16#usize (by change i.val + 16 ≤ _; omega)
      have hgt : ¬ j ≤ Slice.len bytes := by scalar_tac
      simp only [hj, bind_ok, hgt, ↓reduceIte, WP.spec_ok]
      exact ⟨hi, hr⟩
  · simp

theorem tail_body (t : Table) (bytes : Slice U8) (state : U8) (i : Usize)
    (hi : i.val < bytes.val.length) :
    WP.spec (CrcBody.crc8.update_table_loop1.body t bytes (Slice.len bytes) state i)
      (fun out => ∃ j, out = .cont (CrcUpdate8.lookup (base t) state bytes.val[i.val], j) ∧
        j.val = i.val + 1) := by
  unfold CrcBody.crc8.update_table_loop1.body
  simp only [UScalar.lt_equiv, Slice.len_val]
  simp only [hi, ↓reduceIte]
  step
  step
  step
  step
  step
  step
  refine ⟨i4, ?_, i4_post⟩
  congr 1
  unfold CrcUpdate8.lookup
  rw [lane_zero]
  unfold lane
  simp_all

theorem tail (t : Table) (bytes : Slice U8) (initial : U8) (start : Usize)
    (hstart : start.val ≤ bytes.val.length) :
    WP.spec (CrcBody.crc8.update_table_loop1 initial t bytes (Slice.len bytes) start)
      (fun out => out = CrcUpdate8.run (base t) initial (bytes.val.drop start.val)) := by
  unfold CrcBody.crc8.update_table_loop1
  apply loop.spec_decr_nat
    (measure := fun x : U8 × Usize => bytes.val.length - x.2.val)
    (inv := fun x : U8 × Usize => x.2.val ≤ bytes.val.length ∧
      CrcUpdate8.run (base t) x.1 (bytes.val.drop x.2.val) =
        CrcUpdate8.run (base t) initial (bytes.val.drop start.val))
  · rintro ⟨state,i⟩ ⟨hi,hr⟩
    dsimp only at hi hr
    by_cases hlt : i.val < bytes.val.length
    · apply WP.spec_mono (tail_body t bytes state i hlt)
      rintro _ ⟨j, rfl, hj⟩
      simp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [List.drop_eq_getElem_cons hlt] at hr
      simpa only [CrcUpdate8.run, List.foldl_cons, hj] using hr
    · unfold CrcBody.crc8.update_table_loop1.body
      simp only [UScalar.lt_equiv, Slice.len_val, hlt, ↓reduceIte, WP.spec_ok]
      have heq : i.val = bytes.val.length := by omega
      simpa [CrcUpdate8.run, heq] using hr
  · exact ⟨hstart, rfl⟩

abbrev Crc8 := CrcBody.Crc U8 (CrcBody.Table 16#usize) Table
abbrev Digest8 := CrcBody.Digest U8 (CrcBody.Table 16#usize) Table

theorem update_table16_encoded (self : Crc8) (bytes : Slice U8) (hg : Guard bytes)
    (poly state : BitVec self.algorithm.width.val)
    (hw : 1 ≤ self.algorithm.width.val ∧ self.algorithm.width.val ≤ 8)
    (ht : Coherent self.algorithm.refin poly self.data) :
    ∃ out, CrcBody.crc8.CrcU8Table.update self
      (UScalar.mk (ty := .U8) (CrcPartialSpec.physical 8 self.algorithm.refin state)) bytes = .ok out ∧
      out.bv = CrcPartialSpec.physical 8 self.algorithm.refin
        (CrcPartialSpec.run self.algorithm.refin poly state (bytes.val.map UScalar.bv)) := by
  let reg := UScalar.mk (ty := .U8) (CrcPartialSpec.physical 8 self.algorithm.refin state)
  obtain ⟨⟨next,j⟩,hnext,hj,hr⟩ := crc.total_result
    (chunks hw.1 hw.2 self.algorithm.refin poly self.data ht bytes hg reg)
  obtain ⟨out,hout,hv⟩ := crc.total_result (tail self.data bytes next j hj)
  have heq : out = CrcUpdate8.run (base self.data) reg bytes.val := hv.trans hr
  refine ⟨out, ?_, (congrArg UScalar.bv heq).trans
    (CrcPartial8.table_run hw.1 hw.2 _ poly state _ bytes.val ht.1)⟩
  unfold CrcBody.crc8.CrcU8Table.update CrcBody.crc8.update_table
  change CrcBody.crc8.update_table_loop0 reg self.data bytes (Slice.len bytes) 0#usize = _ at hnext
  dsimp [reg] at hnext
  simp only [show (16#usize : Usize) > 0#usize by decide, ↓reduceIte, hnext, bind_ok]
  exact hout

theorem checksum_table16 (self : Crc8) (bytes : Slice U8) (hg : Guard bytes)
    (poly initial xorout : BitVec self.algorithm.width.val)
    (hw : 1 ≤ self.algorithm.width.val ∧ self.algorithm.width.val ≤ 8)
    (_hp : self.algorithm.poly.bv = poly.setWidth 8)
    (hi : self.algorithm.init.bv = initial.setWidth 8)
    (hx : self.algorithm.xorout.bv = xorout.setWidth 8)
    (ht : Coherent self.algorithm.refin poly self.data) :
    ∃ out, CrcBody.crc8.CrcU8Table.checksum self bytes = .ok out ∧
      out.bv = (CrcPartialSpec.checksum self.algorithm.refin self.algorithm.refout
        poly initial xorout (bytes.val.map UScalar.bv)).setWidth 8 := by
  have hl : self.algorithm.init.bv.setWidth self.algorithm.width.val = initial := by
    rw [hi, BitVec.setWidth_setWidth_of_le initial hw.2]
    simp
  have hinit := CrcWidthEndpoints.init8_eq_encoded self.algorithm self.algorithm.init hw
  rw [hl] at hinit
  obtain ⟨mid, hm, hmid⟩ := update_table16_encoded self bytes hg poly initial hw ht
  let resultState : BitVec self.algorithm.width.val :=
    CrcPartialSpec.run self.algorithm.refin poly initial (bytes.val.map (fun b : U8 => b.bv))
  have hmid' : mid.bv = CrcWidthEndpoints.storedEncode 8 self.algorithm.refin resultState := hmid
  obtain ⟨out, ho, hv⟩ := CrcWidthEndpoints.finalize8_encoded self.algorithm mid xorout resultState hw hx hmid'
  refine ⟨out, ?_, hv⟩
  simp only [CrcBody.crc8.CrcU8Table.checksum, hinit, hm, ho, bind_ok]

theorem digest_update_table16 (self : Digest8) (bytes : Slice U8) (hg : Guard bytes)
    (poly state : BitVec self.crc.algorithm.width.val)
    (hw : 1 ≤ self.crc.algorithm.width.val ∧ self.crc.algorithm.width.val ≤ 8)
    (_hp : self.crc.algorithm.poly.bv = poly.setWidth 8)
    (hs : self.value.bv = CrcPartialSpec.physical 8 self.crc.algorithm.refin state)
    (ht : Coherent self.crc.algorithm.refin poly self.crc.data) :
    ∃ out, CrcBody.crc8.DigestAU8Table.update self bytes = .ok out ∧ out.crc = self.crc ∧
      out.value.bv = CrcPartialSpec.physical 8 self.crc.algorithm.refin
        (CrcPartialSpec.run self.crc.algorithm.refin poly state (bytes.val.map UScalar.bv)) := by
  obtain ⟨mid, hm, hv⟩ := update_table16_encoded self.crc bytes hg poly state hw ht
  have he : self.value = UScalar.mk (ty := .U8) (CrcPartialSpec.physical 8 self.crc.algorithm.refin state) := by
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    exact hs
  refine ⟨{self with value := mid}, ?_, rfl, hv⟩
  simp only [CrcBody.crc8.DigestAU8Table.update, he, hm, bind_ok]

end CrcSlice8
