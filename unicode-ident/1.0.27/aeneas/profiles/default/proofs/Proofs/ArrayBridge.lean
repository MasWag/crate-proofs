import Proofs.TableModel

open Aeneas Aeneas.Std

namespace UnicodeIdentModel

theorem bytes_size {n : Usize} (a : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n)
    (size : Nat) (h : size ≤ n.val * 64) : (bytes a size).size = size := by
  simp [bytes, Nat.min_eq_left h]

theorem bytes_get {n : Usize} (a : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n)
    (size i : Nat) (hsize : size ≤ n.val * 64) (hi : i < size) :
    (bytes a size)[i]! =
      ((a.val[i / 64]'(by rw [Aeneas.Std.Array.property]; omega)).val[i % 64]'(
        by rw [Aeneas.Std.Array.property]; scalar_tac)).val := by
  have h : i < (bytes a size).size := by rw [bytes_size a size hsize]; exact hi
  refine (getElem!_pos (bytes a size) i h).trans ?_
  simp only [bytes, Array.getElem_extract, Nat.zero_add, Vector.getElem_toArray, Vector.getElem_flatMap, Vector.getElem_map]
  rfl

theorem bytes_toList {n : Usize} (a : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n)
    (size : Nat) :
    (bytes a size).toList = (a.val.flatMap fun row => row.val.map (·.val)).take size := by
  simp [bytes, arrayVector]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem start_all : startTrie.toList.all (· ≤ 161) = true := by
  unfold startTrie
  rw [bytes_toList]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem continue_all : continueTrie.toList.all (· ≤ 154) = true := by
  unfold continueTrie
  rw [bytes_toList]
  decide +kernel

theorem start_chunk_bound (i : Nat) (hi : i < 511) : startTrie[i]! ≤ 161 := by
  have h : i < startTrie.size := by
    unfold startTrie
    rw [bytes_size _ _ (by decide)]
    exact hi
  rw [getElem!_pos startTrie i h]
  exact of_decide_eq_true (List.all_eq_true.mp start_all _ (Array.getElem_mem_toList h))

theorem continue_chunk_bound (i : Nat) (hi : i < 1793) : continueTrie[i]! ≤ 154 := by
  have h : i < continueTrie.size := by
    unfold continueTrie
    rw [bytes_size _ _ (by decide)]
    exact hi
  rw [getElem!_pos continueTrie i h]
  exact of_decide_eq_true (List.all_eq_true.mp continue_all _ (Array.getElem_mem_toList h))


end UnicodeIdentModel
