import DpCore
import Specs.Codec

open Aeneas Aeneas.Std Result

namespace DiffDP

private theorem specResult {α : Type} {r : Result α} {p : α → Prop}
    (h : r ⦃ x => p x ⦄) : ∃ x, r = ok x ∧ p x := by
  cases r with
  | ret x => exact ⟨x, rfl, by simpa only [WP.spec_ok] using h⟩
  | vis e k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

abbrev coordinates (i j : Usize) : Array Usize 2#usize :=
  Array.make 2#usize [i, j]

abbrev rows {T : Type} (table : diff.dp.Vec2 T) : Usize :=
  table.len[0]!

abbrev cols {T : Type} (table : diff.dp.Vec2 T) : Usize :=
  table.len[1]!

def shaped {T : Type} (table : diff.dp.Vec2 T) : Prop :=
  DiffSpec.shape (rows table).val (cols table).val table.data.length

theorem offset_lt {T : Type} (table : diff.dp.Vec2 T) (i j : Usize)
    (shape : shaped table) (hi : i.val < (rows table).val)
    (hj : j.val < (cols table).val) :
    DiffSpec.offset (cols table).val i.val j.val < table.data.length := by
  simp only [shaped, DiffSpec.shape] at shape
  simp only [DiffSpec.offset]
  have h := Nat.mul_le_mul_right (cols table).val (show i.val + 1 ≤ (rows table).val by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

private theorem index_zero (v : Array Usize 2#usize) :
    v.index_usize 0#usize = ok v[0]! := by
  have h : (0#usize : Usize).val < v.length := by scalar_tac
  obtain ⟨x, hx, rfl⟩ := specResult (Array.index_usize_spec v 0#usize h)
  simpa using hx

private theorem index_one (v : Array Usize 2#usize) :
    v.index_usize 1#usize = ok v[1]! := by
  have h : (1#usize : Usize).val < v.length := by scalar_tac
  obtain ⟨x, hx, rfl⟩ := specResult (Array.index_usize_spec v 1#usize h)
  simpa using hx

private theorem offset_arith (cols i j : Usize)
    (h : DiffSpec.offset cols.val i.val j.val ≤ Usize.max) :
    ∃ base pos, i * cols = ok base ∧ base + j = ok pos ∧
      pos.val = DiffSpec.offset cols.val i.val j.val := by
  unfold DiffSpec.offset at *
  obtain ⟨base, hbase, hb⟩ := specResult (Usize.mul_spec (x := i) (y := cols) (by omega))
  obtain ⟨pos, hpos, hp⟩ := specResult (Usize.add_spec (x := base) (y := j) (by omega))
  exact ⟨base, pos, hbase, hpos, by omega⟩

private theorem coord_zero (i j : Usize) : (coordinates i j)[0]! = i := by
  simp [coordinates]

private theorem coord_one (i j : Usize) : (coordinates i j)[1]! = j := by
  simp [coordinates]

theorem vec2_new_spec {T : Type} (clone : core.clone.Clone T) (v : T) (r c : Usize)
    (hclone : clone.clone v = ok v) (hsize : r.val * c.val ≤ Usize.max) :
    ∃ out, diff.dp.Vec2.new clone v (coordinates r c) = ok out ∧
      out.len = coordinates r c ∧ out.data.val = List.replicate (r.val * c.val) v := by
  obtain ⟨n, hmul, hn⟩ := specResult (Usize.mul_spec (x := r) (y := c) hsize)
  obtain ⟨out, hout, hvalue, _⟩ := specResult (alloc.vec.from_elem_spec clone v n hclone)
  exact ⟨⟨coordinates r c, out⟩, by
    simp only [diff.dp.Vec2.new, index_zero, index_one, coord_zero, coord_one, hmul, hout, bind_ok],
    rfl, by simpa [hn] using hvalue⟩

theorem vec2_new_overflow {T : Type} (clone : core.clone.Clone T) (v : T) (r c : Usize)
    (oversize : Usize.max < r.val * c.val) :
    diff.dp.Vec2.new clone v (coordinates r c) = fail .integerOverflow := by
  have hmax : UScalar.max .Usize < r.val * c.val := by simpa only [UScalar.max_USize_eq] using oversize
  have hnone : UScalar.tryMkOpt .Usize (r.val * c.val) = none := by
    have h := UScalar.tryMkOpt_eq .Usize (r.val * c.val)
    cases he : UScalar.tryMkOpt .Usize (r.val * c.val) with
    | none => rfl
    | some w =>
      rw [he] at h
      have hb := h.2
      unfold UScalar.inBounds at hb
      simp only [UScalar.max] at hmax
      omega
  have hmul : (r * c : Result Usize) = fail .integerOverflow := by
    change UScalar.tryMk .Usize (r.val * c.val) = _
    rw [UScalar.tryMk, hnone]
    rfl
  simp only [diff.dp.Vec2.new, index_zero, index_one, coord_zero, coord_one, hmul, bind_ok, bind_fail]

theorem vec2_get_spec {T : Type} (table : diff.dp.Vec2 T) (i j : Usize)
    (shape : shaped table) (hi : i.val < (rows table).val)
    (hj : j.val < (cols table).val) :
    ∃ value, table.get (coordinates i j) = ok value ∧
      table.data.val[DiffSpec.offset (cols table).val i.val j.val]? = some value := by
  have hbound := offset_lt table i j shape hi hj
  have hlimit : table.data.length ≤ Usize.max := table.data.property
  obtain ⟨base, pos, hbase, hpos, hp⟩ := offset_arith (cols table) i j (by omega)
  have hidx : pos.val < table.data.length := by omega
  obtain ⟨value, hget, hv⟩ := specResult (alloc.vec.Vec.index_usize_spec table.data pos hidx)
  have hir : i < rows table := by scalar_tac
  have hjc : j < cols table := by scalar_tac
  refine ⟨value, ?_, ?_⟩
  · simp only [diff.dp.Vec2.get, index_zero, index_one, coord_zero, coord_one,
      bind_ok, massert, hir, hjc, ite_true, hbase, hpos, alloc.vec.Vec.index_slice_index, hget]
  · subst value
    exact (congrArg (fun idx => table.data.val[idx]?) hp).symm.trans
      (List.getElem?_eq_getElem (by simpa using hidx))

theorem vec2_set_spec {T : Type} (table : diff.dp.Vec2 T) (i j : Usize) (v : T)
    (shape : shaped table) (hi : i.val < (rows table).val)
    (hj : j.val < (cols table).val) :
    ∃ out, table.set (coordinates i j) v = ok out ∧
      out.len = table.len ∧
      out.data.val = table.data.val.set (DiffSpec.offset (cols table).val i.val j.val) v := by
  have hbound := offset_lt table i j shape hi hj
  have hlimit : table.data.length ≤ Usize.max := table.data.property
  obtain ⟨base, pos, hbase, hpos, hp⟩ := offset_arith (cols table) i j (by omega)
  have hidx : pos.val < table.data.length := by omega
  obtain ⟨⟨old, back⟩, hset, _, rfl⟩ :=
    specResult (alloc.vec.Vec.index_mut_usize_spec table.data pos hidx)
  have hir : i < rows table := by scalar_tac
  have hjc : j < cols table := by scalar_tac
  refine ⟨{ table with data := table.data.set pos v }, ?_, rfl, ?_⟩
  · simp only [diff.dp.Vec2.set, index_zero, index_one, coord_zero, coord_one,
      bind_ok, massert, hir, hjc, ite_true, hbase, hpos, alloc.vec.Vec.index_mut_slice_index, hset]
    rfl
  · simp [alloc.vec.Vec.set_val_eq, hp]

def entry (table : diff.dp.Vec2 U32) (i j : Nat) : Option U32 :=
  table.data.val[DiffSpec.offset (cols table).val i j]?

theorem vec2_new_zero (r c : Usize) (hsize : r.val * c.val ≤ Usize.max) :
    ∃ table, diff.dp.Vec2.new core.clone.CloneU32 0#u32 (coordinates r c) = ok table ∧
      rows table = r ∧ cols table = c ∧ shaped table ∧
      ∀ i j, i < r.val → j < c.val → entry table i j = some 0#u32 := by
  obtain ⟨table, hnew, hlen, hdata⟩ :=
    vec2_new_spec core.clone.CloneU32 0#u32 r c rfl hsize
  have hr : rows table = r := by simp only [rows, hlen, coord_zero]
  have hc : cols table = c := by simp only [cols, hlen, coord_one]
  refine ⟨table, hnew, hr, hc, ?_, ?_⟩
  · change table.data.val.length = (rows table).val * (cols table).val
    rw [hr, hc, hdata, List.length_replicate]
  · intro i j hi hj
    have hb : DiffSpec.offset c.val i j < r.val * c.val := by
      have h := Nat.mul_le_mul_right c.val (show i + 1 ≤ r.val by omega)
      rw [Nat.add_mul, Nat.one_mul] at h
      unfold DiffSpec.offset
      omega
    unfold entry
    rw [hc, hdata, List.getElem?_eq_getElem (by simpa using hb), List.getElem_replicate]

private theorem get_entry (table : diff.dp.Vec2 U32) (i j : Usize) (v : U32)
    (shape : shaped table) (hi : i.val < (rows table).val)
    (hj : j.val < (cols table).val)
    (read : entry table i.val j.val = some v) :
    table.get (coordinates i j) = ok v := by
  obtain ⟨got, hget, hval⟩ := vec2_get_spec table i j shape hi hj
  have : got = v := Option.some.inj (hval.symm.trans read)
  simpa [this] using hget

private theorem max_value (x y : U32) :
    (core.cmp.impls.OrdU32.max x y).val = max x.val y.val := by
  unfold core.cmp.impls.OrdU32.max
  split <;> rename_i h
  · rw [max_eq_left (by scalar_tac : y.val ≤ x.val)]
  · rw [max_eq_right (by scalar_tac : x.val ≤ y.val)]

theorem fill_cell_spec (table : diff.dp.Vec2 U32) (i j : Usize) (equal : Bool)
    (diag up left : U32) (shape : shaped table)
    (hi : i.val + 1 < (rows table).val) (hj : j.val + 1 < (cols table).val)
    (hd : entry table i.val j.val = some diag)
    (hu : entry table i.val (j.val + 1) = some up)
    (hl : entry table (i.val + 1) j.val = some left)
    (room : equal = true → diag.val + 1 ≤ U32.max) :
    ∃ out value, diff.dp.fill_cell table i j equal = ok out ∧
      out.len = table.len ∧
      out.data.val =
        table.data.val.set (DiffSpec.offset (cols table).val (i.val + 1) (j.val + 1)) value ∧
      value.val = DiffSpec.cell equal diag.val up.val left.val := by
  obtain ⟨nextI, hI, hIv⟩ := specResult
    (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  obtain ⟨nextJ, hJ, hJv⟩ := specResult
    (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
  have hIv' : nextI.val = i.val + 1 := by simpa using hIv
  have hJv' : nextJ.val = j.val + 1 := by simpa using hJv
  have hir : i.val < (rows table).val := by omega
  have hjc : j.val < (cols table).val := by omega
  have hi' : nextI.val < (rows table).val := by omega
  have hj' : nextJ.val < (cols table).val := by omega
  cases equal
  · let value := core.cmp.impls.OrdU32.max up left
    have readU := get_entry table i nextJ up shape hir hj' (by simpa [hJv'] using hu)
    have readL := get_entry table nextI j left shape hi' hjc (by simpa [hIv'] using hl)
    obtain ⟨out, hset, hlen, hdata⟩ := vec2_set_spec table nextI nextJ value shape hi' hj'
    refine ⟨out, value, ?_, hlen, ?_, max_value up left⟩
    · have hmax : (lift (core.cmp.impls.OrdU32.max up left) : Result U32) = ok value := rfl
      simpa only [diff.dp.fill_cell, hI, hJ, bind_ok, Bool.false_eq_true,
        ite_false, readU, readL, hmax] using hset
    · simpa only [hIv', hJv'] using hdata
  · have readD := get_entry table i j diag shape hir hjc hd
    have hadd := SharedUScalar.Insts.CoreOpsArithAddUScalarUScalar.add_spec
      (x := diag) (y := 1#u32) (by simpa using room rfl)
    obtain ⟨value, hval, hvalue⟩ := specResult hadd
    change SharedU32.Insts.CoreOpsArithAddU32U32.add diag 1#u32 = ok value at hval
    obtain ⟨out, hset, hlen, hdata⟩ := vec2_set_spec table nextI nextJ value shape hi' hj'
    refine ⟨out, value, ?_, hlen, ?_, ?_⟩
    · simpa only [diff.dp.fill_cell, hI, hJ, bind_ok, ite_true, readD, hval] using hset
    · simpa only [hIv', hJv'] using hdata
    · simpa [DiffSpec.cell] using hvalue

theorem fill_cell_optimal (table : diff.dp.Vec2 U32) (i j : Usize)
    (eq : Nat → Nat → Bool) (diag up left : U32) (shape : shaped table)
    (hi : i.val + 1 < (rows table).val) (hj : j.val + 1 < (cols table).val)
    (hd : entry table i.val j.val = some diag)
    (hu : entry table i.val (j.val + 1) = some up)
    (hl : entry table (i.val + 1) j.val = some left)
    (od : DiffSpec.Optimal eq i.val j.val diag.val)
    (ou : DiffSpec.Optimal eq i.val (j.val + 1) up.val)
    (ol : DiffSpec.Optimal eq (i.val + 1) j.val left.val)
    (width : i.val + 1 ≤ U32.max ∨ j.val + 1 ≤ U32.max) :
    ∃ out value, diff.dp.fill_cell table i j (eq i.val j.val) = ok out ∧
      shaped out ∧ entry out (i.val + 1) (j.val + 1) = some value ∧
      DiffSpec.Optimal eq (i.val + 1) (j.val + 1) value.val := by
  have room : diag.val + 1 ≤ U32.max := by
    have hb := od.1.bound
    omega
  obtain ⟨out, v, hout, hlen, hdata, hv⟩ :=
    fill_cell_spec table i j (eq i.val j.val) diag up left shape hi hj hd hu hl (fun _ => room)
  have hx : DiffSpec.offset (cols table).val (i.val + 1) (j.val + 1) < table.data.val.length := by
    have hmul := Nat.mul_le_mul_right (cols table).val
      (show (i.val + 1) + 1 ≤ (rows table).val by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    change table.data.val.length = (rows table).val * (cols table).val at shape
    unfold DiffSpec.offset
    omega
  refine ⟨out, v, hout, ?_, ?_, ?_⟩
  · change out.data.val.length = (rows out).val * (cols out).val
    simp only [hdata, List.length_set, rows, cols, hlen]
    exact shape
  · unfold entry cols
    rw [hlen, hdata]
    exact List.getElem?_set_self hx
  · rw [hv]
    exact DiffSpec.cell_optimal od ou ol


private theorem offset_inj {c p q i j : Nat} (hq : q < c) (hj : j < c)
    (h : DiffSpec.offset c p q = DiffSpec.offset c i j) : p = i ∧ q = j := by
  unfold DiffSpec.offset at h
  have aux : ∀ a b x y : Nat, a < b → x < c → a*c + x < b*c + y := by
    intro a b x y hab hx
    have hh := Nat.mul_le_mul_right c (show a+1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at hh
    omega
  have he : p = i := by
    rcases Nat.lt_trichotomy p i with hlt | hEq | hgt
    · have := aux p i q j hlt hq
      omega
    · exact hEq
    · have := aux i p j q hgt hj
      omega
  subst i
  exact ⟨rfl, by omega⟩

def Good (eq : Nat → Nat → Bool) (table : diff.dp.Vec2 U32) (i j : Nat) : Prop :=
  ∃ v, entry table i j = some v ∧ DiffSpec.Optimal eq i j v.val

/-- Records an application of the extracted Rust cell, in column order. -/
inductive Row (eq : Nat → Nat → Bool) (i : Nat) (start : diff.dp.Vec2 U32) :
    Nat → diff.dp.Vec2 U32 → Prop where
  | zero : Row eq i start 0 start
  | succ {j prev out} (prior : Row eq i start j prev) (a b : Usize)
      (ha : a.val = i) (hb : b.val = j)
      (step : diff.dp.fill_cell prev a b (eq i j) = ok out) :
      Row eq i start (j+1) out

/-- Records successive rows, each with the same number of updates. -/
inductive Rows (eq : Nat → Nat → Bool) (width : Nat) (start : diff.dp.Vec2 U32) :
    Nat → diff.dp.Vec2 U32 → Prop where
  | zero : Rows eq width start 0 start
  | succ {i prev out} (prior : Rows eq width start i prev) (row : Row eq i prev width out) :
      Rows eq width start (i+1) out

private theorem fill_cell_good (table : diff.dp.Vec2 U32) (eq : Nat → Nat → Bool)
    (i j : Nat) (shape : shaped table)
    (hi : i+1 < (rows table).val) (hj : j+1 < (cols table).val)
    (width : i+1 ≤ U32.max ∨ j+1 ≤ U32.max)
    (d : Good eq table i j) (u : Good eq table i (j+1)) (l : Good eq table (i+1) j) :
    ∃ out a b, a.val = i ∧ b.val = j ∧
      diff.dp.fill_cell table a b (eq i j) = ok out ∧
      out.len = table.len ∧ shaped out ∧ Good eq out (i+1) (j+1) ∧
      ∀ p q, q < (cols table).val → (p ≠ i+1 ∨ q ≠ j+1) → entry out p q = entry table p q := by
  have hA := (rows table).bv.isLt
  let a := Usize.ofNatCore i (by change i < 2^System.Platform.numBits; exact Nat.lt_trans (by omega : i < (rows table).val) hA)
  have hB := (cols table).bv.isLt
  let b := Usize.ofNatCore j (by change j < 2^System.Platform.numBits; exact Nat.lt_trans (by omega : j < (cols table).val) hB)
  have ha : a.val = i := by simp [a]
  have hb : b.val = j := by simp [b]
  obtain ⟨dv, hD, od⟩ := d
  obtain ⟨uv, hU, ou⟩ := u
  obtain ⟨lv, hL, ol⟩ := l
  have room : dv.val + 1 ≤ U32.max := by have := od.1.bound; omega
  obtain ⟨out, value, hout, hlen, hdata, hv⟩ :=
    fill_cell_spec table a b (eq i j) dv uv lv shape
      (by simpa only [ha] using hi) (by simpa only [hb] using hj) (by simpa [ha,hb]) (by simpa [ha,hb])
      (by simpa [ha,hb]) (fun _ => room)
  rw [ha, hb] at hdata
  have hx : DiffSpec.offset (cols table).val (i+1) (j+1) < table.data.val.length := by
    have hmul := Nat.mul_le_mul_right (cols table).val
      (show (i+1)+1 ≤ (rows table).val by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    change table.data.val.length = (rows table).val * (cols table).val at shape
    unfold DiffSpec.offset
    omega
  refine ⟨out, a, b, ha, hb, hout, hlen, ?_, ⟨value, ?_, ?_⟩, ?_⟩
  · change out.data.val.length = (rows out).val * (cols out).val
    simp only [hdata, List.length_set, rows, cols, hlen]
    exact shape
  · unfold entry cols
    rw [hlen, hdata]
    exact List.getElem?_set_self hx
  · rw [hv]
    exact DiffSpec.cell_optimal od ou ol
  · intro p q hq hne
    unfold entry cols
    rw [hlen, hdata, List.getElem?_set, ite_eq_right]
    intro he
    have := offset_inj hj hq he
    omega


private theorem build_row (eq : Nat → Nat → Bool) (start : diff.dp.Vec2 U32)
    (i j m n : Nat) (shape : shaped start)
    (hm : m < (rows start).val) (hn : n < (cols start).val)
    (hi : i < m) (hj : j ≤ n) (width : m ≤ U32.max ∨ n ≤ U32.max)
    (prev : ∀ p q, p ≤ m → q ≤ n → (p ≤ i ∨ q = 0) → Good eq start p q) :
    ∃ out, Row eq i start j out ∧ out.len = start.len ∧ shaped out ∧
      ∀ p q, p ≤ m → q ≤ n → (p ≤ i ∨ q = 0 ∨ (p = i+1 ∧ q ≤ j)) → Good eq out p q := by
  induction j with
  | zero =>
    refine ⟨start, .zero, rfl, shape, ?_⟩
    intro p q hp hq h
    exact prev p q hp hq (by omega)
  | succ j ih =>
    obtain ⟨mid, rMid, eMid, sMid, gMid⟩ := ih (by omega)
    have hi' : i+1 < (rows mid).val := by simpa only [rows,eMid] using (show i+1 < (rows start).val by omega)
    have hj' : j+1 < (cols mid).val := by simpa only [cols,eMid] using (show j+1 < (cols start).val by omega)
    have w' : i+1 ≤ U32.max ∨ j+1 ≤ U32.max := by omega
    obtain ⟨out, a, b, ha, hb, hfill, eOut, sOut, gOut, rest⟩ :=
      fill_cell_good mid eq i j sMid hi' hj' w'
        (gMid i j (by omega) (by omega) (by omega))
        (gMid i (j+1) (by omega) (by omega) (by omega))
        (gMid (i+1) j (by omega) (by omega) (by omega))
    refine ⟨out, .succ rMid a b ha hb hfill, eOut.trans eMid, sOut, ?_⟩
    intro p q hp hq hpast
    by_cases hcell : p = i+1 ∧ q = j+1
    · obtain ⟨rfl, rfl⟩ := hcell
      exact gOut
    · have hcols : q < (cols mid).val := by simpa only [cols,eMid] using (show q < (cols start).val by omega)
      obtain ⟨v, hv, hopt⟩ := gMid p q hp hq (by omega)
      exact ⟨v, (rest p q hcols (by omega)).trans hv, hopt⟩

private theorem build_rows (eq : Nat → Nat → Bool) (start : diff.dp.Vec2 U32)
    (i m n : Nat) (shape : shaped start)
    (hm : m < (rows start).val) (hn : n < (cols start).val) (hi : i ≤ m)
    (width : m ≤ U32.max ∨ n ≤ U32.max)
    (border : ∀ p q, p ≤ m → q ≤ n → (p = 0 ∨ q = 0) → Good eq start p q) :
    ∃ out, Rows eq n start i out ∧ out.len = start.len ∧ shaped out ∧
      ∀ p q, p ≤ m → q ≤ n → (p ≤ i ∨ q = 0) → Good eq out p q := by
  induction i with
  | zero =>
    refine ⟨start, .zero, rfl, shape, ?_⟩
    intro p q hp hq h
    exact border p q hp hq (by omega)
  | succ i ih =>
    obtain ⟨mid, rMid, eMid, sMid, gMid⟩ := ih (by omega)
    obtain ⟨out, rOut, eOut, sOut, gOut⟩ :=
      build_row eq mid i n m n sMid (by simpa only [rows, eMid] using hm)
        (by simpa only [cols, eMid] using hn) (by omega) (by omega) width gMid
    exact ⟨out, .succ rMid rOut, eOut.trans eMid, sOut,
      fun p q hp hq h => gOut p q hp hq (by omega)⟩

private theorem optimal_border (eq : Nat → Nat → Bool) (p q : Nat)
    (h : p = 0 ∨ q = 0) : DiffSpec.Optimal eq p q 0 := by
  constructor
  · rcases h with rfl | rfl
    · induction q with
      | zero => exact .empty
      | succ q ih => exact .right ih
    · induction p with
      | zero => exact .empty
      | succ p ih => exact .left ih
  · intro k a
    have := a.bound
    omega

theorem row_major_optimal (eq : Nat → Nat → Bool) (start : diff.dp.Vec2 U32)
    (m n : Nat) (shape : shaped start)
    (hm : m < (rows start).val) (hn : n < (cols start).val)
    (width : m ≤ U32.max ∨ n ≤ U32.max)
    (zero_border : ∀ p q, p ≤ m → q ≤ n → (p = 0 ∨ q = 0) → entry start p q = some 0#u32) :
    ∃ out, Rows eq n start m out ∧ out.len = start.len ∧ shaped out ∧
      ∀ p q, p ≤ m → q ≤ n → Good eq out p q := by
  have border : ∀ p q, p ≤ m → q ≤ n → (p = 0 ∨ q = 0) → Good eq start p q :=
    fun p q hp hq h => ⟨0#u32, zero_border p q hp hq h, by simpa using optimal_border eq p q h⟩
  obtain ⟨out, run, len, sh, good⟩ := build_rows eq start m m n shape hm hn (Nat.le_refl _) width border
  exact ⟨out, run, len, sh, fun p q hp hq => good p q hp hq (Or.inl hp)⟩

theorem row_major_from_new (eq : Nat → Nat → Bool) (r c : Usize) (m n : Nat)
    (hm : m < r.val) (hn : n < c.val) (size : r.val * c.val ≤ Usize.max)
    (width : m ≤ U32.max ∨ n ≤ U32.max) :
    ∃ start out, diff.dp.Vec2.new core.clone.CloneU32 0#u32 (coordinates r c) = ok start ∧
      Rows eq n start m out ∧ rows out = r ∧ cols out = c ∧ shaped out ∧
      ∀ p q, p ≤ m → q ≤ n → Good eq out p q := by
  obtain ⟨start, hnew, hr, hc, shape, zeros⟩ := vec2_new_zero r c size
  obtain ⟨out, run, len, sh, good⟩ :=
    row_major_optimal eq start m n shape (by simpa only [hr]) (by simpa only [hc]) width
      (fun p q hp hq _ => zeros p q (by omega) (by omega))
  exact ⟨start, out, hnew, run, by simpa only [rows, len] using hr,
    by simpa only [cols, len] using hc, sh, good⟩

end DiffDP
