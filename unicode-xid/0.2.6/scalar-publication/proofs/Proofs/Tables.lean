import Proofs.BinarySearch
import Spec.UnicodeXidSpec

/-! The generated chunked tables, read through `adapted.entry`, are exactly the
independent Unicode 16.0.0 range lists, and the generated table lookups decide
membership in them. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace unicode_xid.proofs

/-- Entry `i` of a row-major table of 64-entry rows. -/
def chunkEntry {n : Usize} (T : Array (Array (U32 × U32) 64#usize) n) (i : Nat) : U32 × U32 :=
  (T.val[i / 64]!).val[i % 64]!

/-- The first `len` entries of a chunked table. -/
def chunkList {n : Usize} (T : Array (Array (U32 × U32) 64#usize) n) (len : Nat) :
    List (U32 × U32) :=
  List.ofFn (fun i : Fin len => chunkEntry T i.val)

/-- Numeric view of a list of `u32` intervals. -/
def natList (L : List (U32 × U32)) : List (Nat × Nat) := L.map (fun p => (p.1.val, p.2.val))

theorem chunk_val : adapted.CHUNK = 64#usize := by unfold adapted.CHUNK; rfl

theorem entry_spec {n : Usize} (T : Array (Array (U32 × U32) 64#usize) n) (i : Usize)
    (hi : i.val < 64 * n.val) :
    adapted.entry (Array.to_slice T) i = .ok (chunkEntry T i.val) := by
  unfold adapted.entry
  rw [chunk_val]
  obtain ⟨q, hq, hqV⟩ := spec_result_ok (Usize.div_spec i (y := 64#usize) (by decide))
  obtain ⟨m, hm, hmV⟩ := spec_result_ok (Usize.rem_spec i (y := 64#usize) (by decide))
  have h64 : (64#usize).val = 64 := by decide
  rw [h64] at hqV hmV
  have hTlen : T.val.length = n.val := T.property
  have hqlt : q.val < (Array.to_slice T).length := by
    simp [Array.to_slice, Slice.length]
    omega
  obtain ⟨a, ha, haV⟩ := spec_result_ok (Slice.index_usize_spec (Array.to_slice T) q hqlt)
  have halen : a.val.length = 64 := a.property
  have hmlt : m.val < a.length := by
    simp only [Array.length, halen, hmV]
    exact Nat.mod_lt _ (by decide)
  obtain ⟨x, hx, hxV⟩ := spec_result_ok (Array.index_usize_spec a m hmlt)
  simp only [hq, hm, ha, hx, bind_ok]
  rw [hxV]
  unfold chunkEntry
  have hq' : i.val / 64 < T.val.length := by rw [hTlen]; omega
  have hm' : i.val % 64 < 64 := Nat.mod_lt _ (by decide)
  have haT : a = T.val[i.val / 64] := by
    rw [haV]
    simp [Array.to_slice, hqV]
  subst haT
  have e1 : (T.val)[i.val / 64]! = T.val[i.val / 64] := getElem!_pos T.val (i.val / 64) hq'
  have e2 : (T.val[i.val / 64]).val[i.val % 64]! =
      (T.val[i.val / 64]).val[i.val % 64]'(by rw [halen]; exact hm') :=
    getElem!_pos (T.val[i.val / 64]).val (i.val % 64) _
  simp only [e1, hmV, e2]

theorem chunkList_length {n : Usize} (T : Array (Array (U32 × U32) 64#usize) n) (len : Nat) :
    (chunkList T len).length = len := by simp [chunkList]

theorem chunkList_entryModel {n : Usize} (T : Array (Array (U32 × U32) 64#usize) n)
    (len : Nat) (hlen : len ≤ 64 * n.val) :
    EntryModel (Array.to_slice T) (chunkList T len) := by
  intro i hi
  rw [chunkList_length] at hi
  rw [entry_spec T i (by omega)]
  simp [chunkList]

/-- Index form of the specification's executable sortedness check. -/
theorem sortedFrom_index (lower : Nat) (l : List (Nat × Nat))
    (h : UnicodeXidSpec.SortedFrom lower l = true) :
    (∀ i (hi : i < l.length), lower ≤ l[i].1 ∧ l[i].1 ≤ l[i].2) ∧
    ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i].2 < l[j].1 := by
  induction l generalizing lower with
  | nil => simp
  | cons r rs ih =>
    simp only [UnicodeXidSpec.SortedFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2, _⟩, hrest⟩ := h
    obtain ⟨ihA, ihB⟩ := ih (r.2 + 2) hrest
    constructor
    · intro i hi
      cases i with
      | zero => simp; omega
      | succ k =>
        have := ihA k (by simpa using hi)
        simp only [List.getElem_cons_succ]
        omega
    · intro i j hi hj hij
      cases j with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          have := ihA k (by simpa using hj)
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          omega
        | succ m =>
          simp only [List.getElem_cons_succ]
          exact ihB m k (by simpa using hi) (by simpa using hj) (by omega)

theorem sortedRanges_of_natList (L : List (U32 × U32))
    (h : UnicodeXidSpec.SortedFrom 0 (natList L) = true) : SortedRanges L := by
  obtain ⟨hA, hB⟩ := sortedFrom_index 0 (natList L) h
  constructor
  · intro i hi
    have := hA i (by simpa [natList] using hi)
    simpa [natList] using this.2
  · intro i j hi hj hij
    have := hB i j (by simpa [natList] using hi) (by simpa [natList] using hj) hij
    simpa [natList] using this

theorem exists_hit_iff (L : List (U32 × U32)) (n : Nat) :
    (∃ i, Hit L n i) ↔ UnicodeXidSpec.InRanges (natList L) n := by
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨((L[i]).1.val, (L[i]).2.val),
      List.mem_map.mpr ⟨L[i], List.getElem_mem hi, rfl⟩, h1, h2⟩
  · rintro ⟨r, hr, h1, h2⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact ⟨i, hi, h1, h2⟩

/-- The generated `XID_Start` table, read through `entry`, is the UCD range list. -/
theorem xid_start_table_eq :
    natList (chunkList adapted.XID_Start_table 684) = UnicodeXidSpec.xidStartRanges := by
  unfold adapted.XID_Start_table
  decide +kernel

/-- The generated `XID_Continue` table, read through `entry`, is the UCD range list. -/
theorem xid_continue_table_eq :
    natList (chunkList adapted.XID_Continue_table 800) = UnicodeXidSpec.xidContinueRanges := by
  unfold adapted.XID_Continue_table
  decide +kernel

theorem lookup_spec {n : Usize} (T : Array (Array (U32 × U32) 64#usize) n) (len : Usize)
    (spec : List (Nat × Nat)) (hlen : len.val ≤ 64 * n.val)
    (heq : natList (chunkList T len.val) = spec)
    (hsorted : UnicodeXidSpec.SortedFrom 0 spec = true) (c : U32) :
    adapted.bsearch_range_table c (Array.to_slice T) len =
      .ok (UnicodeXidSpec.anyRange spec c.val) := by
  obtain ⟨b, hb, hiff⟩ := bsearch_range_table_spec c (Array.to_slice T) (chunkList T len.val) len
    (by rw [chunkList_length]) (chunkList_entryModel T len.val hlen)
    (sortedRanges_of_natList _ (heq ▸ hsorted))
  rw [hb]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [hiff, exists_hit_iff, heq, UnicodeXidSpec.anyRange_iff]

/-- The generated `XID_Start` lookup returns Unicode 16.0.0 `XID_Start`
membership for every `u32`. -/
theorem XID_Start_spec (c : U32) :
    adapted.XID_Start c = .ok (UnicodeXidSpec.xidStart c.val) := by
  unfold adapted.XID_Start
  have hlen : adapted.XID_Start_len = 684#usize := by unfold adapted.XID_Start_len; rfl
  simp only [lift, bind_ok, hlen]
  exact lookup_spec adapted.XID_Start_table 684#usize UnicodeXidSpec.xidStartRanges
    (by decide) xid_start_table_eq UnicodeXidSpec.xidStartRanges_sorted c

/-- The generated `XID_Continue` lookup returns Unicode 16.0.0 `XID_Continue`
membership for every `u32`. -/
theorem XID_Continue_spec (c : U32) :
    adapted.XID_Continue c = .ok (UnicodeXidSpec.xidContinue c.val) := by
  unfold adapted.XID_Continue
  have hlen : adapted.XID_Continue_len = 800#usize := by unfold adapted.XID_Continue_len; rfl
  simp only [lift, bind_ok, hlen]
  exact lookup_spec adapted.XID_Continue_table 800#usize UnicodeXidSpec.xidContinueRanges
    (by decide) xid_continue_table_eq UnicodeXidSpec.xidContinueRanges_sorted c

end unicode_xid.proofs
