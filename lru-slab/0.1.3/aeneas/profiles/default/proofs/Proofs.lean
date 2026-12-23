import Core

open Aeneas Aeneas.Std
open lru_slab

namespace SlabProofs

def occupied {T : Type} (slab : LruSlab T) : List (Slot T) :=
  slab.slots.val.filter (fun slot => slot.value.isSome)

theorem len_spec {T : Type} (slab : LruSlab T)
    (hcount : slab.len.val = (occupied slab).length) :
    LruSlab.impl.len slab ⦃ n => n.val = (occupied slab).length ⦄ := by
  simpa [LruSlab.impl.len] using hcount

theorem is_empty_spec {T : Type} (slab : LruSlab T)
    (hcount : slab.len.val = (occupied slab).length) :
    LruSlab.is_empty slab = .ok (decide (occupied slab = [])) := by
  simp [LruSlab.is_empty, UScalar.eq_equiv, hcount]

theorem capacity_spec {T : Type} (slab : LruSlab T)
    (hcapacity : slab.slots.val.length ≤ U32.max) :
    LruSlab.capacity slab ⦃ n => n.val = slab.slots.val.length ⦄ := by
  unfold LruSlab.capacity
  simp only [WP.spec_ok, UScalar.cast_val_eq]
  change slab.slots.val.length % 4294967296 = _
  rw [U32.max_eq] at hcapacity
  rw [Nat.mod_eq_of_lt (by omega)]

theorem lru_spec {T : Type} (slab : LruSlab T) (order : List U32)
    (hhead : slab.head = order.head?.getD NONE)
    (htail : slab.tail = order.getLast?.getD NONE)
    (hkeys : ∀ key ∈ order, key ≠ NONE) :
    LruSlab.lru slab = .ok order.getLast? := by
  unfold LruSlab.lru
  cases order with
  | nil => simp_all [massert]
  | cons key rest =>
    have hsome := List.getLast?_eq_some_getLast (l := key :: rest) (by simp)
    have hkey := hkeys _ (List.getLast_mem (l := key :: rest) (by simp))
    simp_all [massert]

private theorem none_eq : NONE = 4294967295#u32 := by
  rw [NONE]
  rfl

theorem vacant_key_spec {T : Type} (slab : LruSlab T) (free : List U32)
    (hfree : slab.free = free.head?.getD NONE)
    (hcapacity : slab.slots.val.length ≤ U32.max)
    (hkeys : ∀ key ∈ free, key ≠ NONE) :
    LruSlab.vacant_key slab ⦃ n =>
      n.val = free.head?.elim slab.slots.val.length (·.val) ⦄ := by
  unfold LruSlab.vacant_key
  cases free with
  | nil =>
    simp only [List.head?_nil, Option.getD_none] at hfree
    rw [hfree, none_eq]
    change LruSlab.capacity slab ⦃ n => n.val = slab.slots.val.length ⦄
    exact capacity_spec slab hcapacity
  | cons key rest =>
    have hk := by simpa only [none_eq] using hkeys key (by simp)
    have hn : key ≠ 4294967295#u32 := by simpa only [none_eq] using hk
    simp only [List.head?_cons, Option.getD_some] at hfree
    rw [hfree]
    split
    · exact (hn rfl).elim
    · simp

theorem alloc_spec {T : Type} (slab : LruSlab T)
    (hfree : slab.free ≠ NONE → slab.free.val < slab.slots.val.length) :
    LruSlab.alloc slab ⦃ out =>
      if slab.free = NONE then out = (none, slab) else
      ∃ slot, slab.slots.val[slab.free.val]? = some slot ∧
        out = (some slab.free, { slab with free := slot.next }) ⦄ := by
  unfold LruSlab.alloc
  split
  · simp_all
  · rename_i hs
    have hbound := hfree hs
    have hcast : (UScalar.cast .Usize slab.free).val = slab.free.val :=
      by simpa only [lift, WP.spec_ok] using
        UScalar.cast_inBounds_spec .Usize slab.free (by scalar_tac)
    simp only [lift, bind_ok]
    step*
    simp_all

theorem link_at_head_spec {T : Type} (slab : LruSlab T) (key : U32)
    (hkey : key.val < slab.slots.val.length)
    (hhead : slab.head ≠ NONE → slab.head.val < slab.slots.val.length ∧ key ≠ slab.head) :
    LruSlab.link_at_head slab key ⦃ out =>
      let newEntry := { slab.slots.val[key.val] with prev := NONE, next := slab.head }
      out.head = key ∧ out.free = slab.free ∧ out.len = slab.len ∧
      (if h : slab.head = NONE then
        out.tail = key ∧ out.slots.val = slab.slots.val.set key.val newEntry
      else
        let oldHead := { slab.slots.val[slab.head.val]'((hhead h).1) with prev := key }
        out.tail = slab.tail ∧
          out.slots.val = (slab.slots.val.set slab.head.val oldHead).set key.val newEntry) ⦄ := by
  have hcast (x : U32) : (UScalar.cast .Usize x).val = x.val := by
    simpa only [lift, WP.spec_ok] using
      UScalar.cast_inBounds_spec .Usize x (by scalar_tac)
  unfold LruSlab.link_at_head
  simp only [lift, bind_ok]
  split
  · rename_i hs
    step as ⟨first⟩
    rcases first with ⟨slot, back⟩
    simp only [Prod.fst, Prod.snd] at *
    step*
    all_goals simp_all [Slice.set_val_eq, List.set_set]
  · rename_i hs
    have ⟨hbounded, hdistinct⟩ := hhead hs
    have hne : key.val ≠ slab.head.val := by simpa [UScalar.eq_equiv] using hdistinct
    step as ⟨first⟩
    rcases first with ⟨slot, back⟩
    simp only [Prod.fst, Prod.snd] at *
    step*
    all_goals simp_all [Slice.set_val_eq, Ne.symm hne]
    expose_names
    rcases x with ⟨headSlot, headBack⟩
    simp only [Prod.fst, Prod.snd] at *
    step*
    all_goals simp_all [Slice.set_val_eq, Ne.symm hne]
    rw [List.set_comm _ _ hne, List.set_set]

end SlabProofs
