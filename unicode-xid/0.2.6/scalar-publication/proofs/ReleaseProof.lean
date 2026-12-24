import Scalar.Funs
import Proofs.Classify

open Aeneas Aeneas.Std Result unicode_xid.proofs
open Release.tables Release.tables.derived_property

namespace UnicodeRelease

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

abbrev cmp :=
  Release.tables.bsearch_range_table.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairU32U32Ordering

def orderFor (c : U32) (p : U32 × U32) : Ordering :=
  if c.val < p.1.val then .gt else if p.2.val < c.val then .lt else .eq

theorem compare_eq (c : U32) (p : U32 × U32) :
    cmp.call_mut c p = .ok (orderFor c p, c) := by
  rcases p with ⟨lo, hi⟩
  change Release.tables.bsearch_range_table.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairU32U32Ordering.call_mut c (lo,hi) = _
  unfold Release.tables.bsearch_range_table.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairU32U32Ordering.call_mut orderFor
  change (if lo > c then ok (Ordering.gt, c) else if hi < c then ok (Ordering.lt, c) else ok (Ordering.eq, c)) = _
  split_ifs <;> first | rfl | scalar_tac

theorem domain (r : Slice (U32 × U32)) (c : U32) (hs : SortedRanges r.val) :
    searchDomain cmp r c := by
  refine ⟨orderFor c, compare_eq c, ?_⟩
  intro i j hi hj hij
  have := hs.2 i j hi hj hij
  have := hs.1 i hi
  unfold orderFor
  split_ifs <;> simp only [searchRank] <;> omega

theorem match_iff (r : Slice (U32 × U32)) (c : U32) :
    (∃ p ∈ r.val, cmp.call_mut c p = .ok (.eq, c)) ↔
      UnicodeXidSpec.InRanges (natList r.val) c.val := by
  constructor
  · rintro ⟨p, hp, h⟩
    refine ⟨_, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    rw [compare_eq, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨h, _⟩ := h
    simp only
    unfold orderFor at h
    split_ifs at h; exact ⟨by omega, by omega⟩
  · rintro ⟨q, hq, hlo, hhi⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    refine ⟨p, hp, ?_⟩
    simp only at hlo hhi
    rw [compare_eq]
    simp [orderFor, Nat.not_lt_of_le hlo, Nat.not_lt_of_le hhi]

theorem lookup (r : Slice (U32 × U32)) (c : U32)
    (hs : SortedRanges r.val) :
    Release.tables.bsearch_range_table c r =
      .ok (UnicodeXidSpec.anyRange (natList r.val) c.val) := by
  unfold Release.tables.bsearch_range_table core.slice.Slice.binary_search_by
  rw [ite_eq_left (domain r c hs)]
  split
  next h =>
    rw [(UnicodeXidSpec.anyRange_iff _ _).mpr ((match_iff r c).mp h)]
    simp only [bind_ok, core.result.Result.is_ok]
  next h =>
    have hn := mt (match_iff r c).mpr h
    rw [Bool.eq_false_iff.mpr (mt (UnicodeXidSpec.anyRange_iff _ _).mp hn)]
    simp only [bind_ok, core.result.Result.is_ok]

theorem tableStart : natList XID_Start_table.val = UnicodeXidSpec.xidStartRanges := by
  unfold XID_Start_table
  decide +kernel

theorem derivedStart (c : U32) :
    XID_Start c = .ok (UnicodeXidSpec.xidStart c.val) := by
  have hs := sortedRanges_of_natList XID_Start_table.val
    (by rw [tableStart]; exact UnicodeXidSpec.xidStartRanges_sorted)
  unfold XID_Start
  rw [lookup _ c hs, tableStart]
  rfl

theorem classifyStart : UnicodeXidContracts.IsXidStartContract
    Release.U32.Insts.Unicode_xidUnicodeXID.is_xid_start := by
  intro c
  unfold Release.U32.Insts.Unicode_xidUnicodeXID.is_xid_start
  have hA := ascii_xidStart c.val
  split_ifs <;> first
    | exact derivedStart c
    | (rw [hA (by scalar_tac)]; simp only [ok.injEq]
       first | (symm; simp only [decide_eq_true_eq]; scalar_tac)
             | (symm; simp only [decide_eq_false_iff_not]; scalar_tac))

theorem agreeStart (c : U32) :
    Release.U32.Insts.Unicode_xidUnicodeXID.is_xid_start c =
    unicode_xid.adapted.is_xid_start_u32 c :=
  (classifyStart c).trans (is_xid_start_u32_spec c).symm

theorem tableContinue : natList XID_Continue_table.val = UnicodeXidSpec.xidContinueRanges := by
  unfold XID_Continue_table
  decide +kernel

theorem derivedContinue (c : U32) :
    XID_Continue c = .ok (UnicodeXidSpec.xidContinue c.val) := by
  have hs := sortedRanges_of_natList XID_Continue_table.val
    (by rw [tableContinue]; exact UnicodeXidSpec.xidContinueRanges_sorted)
  unfold XID_Continue
  rw [lookup _ c hs, tableContinue]
  rfl

theorem classifyContinue : UnicodeXidContracts.IsXidContinueContract
    Release.U32.Insts.Unicode_xidUnicodeXID.is_xid_continue := by
  intro c
  unfold Release.U32.Insts.Unicode_xidUnicodeXID.is_xid_continue
  have hA := ascii_xidContinue c.val
  split_ifs <;> first
    | exact derivedContinue c
    | (rw [hA (by scalar_tac)]; simp only [ok.injEq]
       first | (symm; simp only [decide_eq_true_eq]; scalar_tac)
             | (symm; simp only [decide_eq_false_iff_not]; scalar_tac))

theorem agreeContinue (c : U32) :
    Release.U32.Insts.Unicode_xidUnicodeXID.is_xid_continue c =
    unicode_xid.adapted.is_xid_continue_u32 c :=
  (classifyContinue c).trans (is_xid_continue_u32_spec c).symm

/-- Scalar embedding used at the Rust char boundary. -/
def encode (c : Char) : U32 :=
  U32.ofNatCore c.toNat (UInt32.toNat_lt c.val)

theorem encode_val (c : Char) : (encode c).val = c.toNat :=
  U32.ofNatCore_val_eq _

theorem preserve_comparisons (a b : Char) :
    (encode a = encode b ↔ a = b) ∧
    (encode a ≤ encode b ↔ a ≤ b) ∧
    (encode a < encode b ↔ a < b) ∧
    (encode a > encode b ↔ a > b) := by
  refine ⟨⟨fun h => ?_, congrArg encode⟩, ?_, ?_, ?_⟩
  · apply Char.toNat_inj.mp
    rw [← encode_val a, ← encode_val b, h]
  · rw [UScalar.le_equiv, encode_val, encode_val]; rfl
  · rw [UScalar.lt_equiv, encode_val, encode_val]; rfl
  · change encode b < encode a ↔ b < a
    rw [UScalar.lt_equiv, encode_val, encode_val]; rfl

theorem startChar (c : Char) :
    Release.U32.Insts.Unicode_xidUnicodeXID.is_xid_start (encode c) =
      .ok (UnicodeXidSpec.xidStart c.toNat) := by
  rw [classifyStart, encode_val]

theorem continueChar (c : Char) :
    Release.U32.Insts.Unicode_xidUnicodeXID.is_xid_continue (encode c) =
      .ok (UnicodeXidSpec.xidContinue c.toNat) := by
  rw [classifyContinue, encode_val]

end UnicodeRelease

