module
public import Bounds6
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow
noncomputable section
namespace Aggregate6
abbrev V := alloc.vec.Vec Interval
abbrev Iter := alloc.vec.into_iter.IntoIter Interval
abbrev body := ipnet.ipnet.Ipv6Net.aggregate_loop0.body
abbrev merge := ipnet.ipnet.Ipv6Net.aggregate_loop0

def insert (xs : List Interval) (p : Interval) : List Interval :=
  match xs.getLast? with
  | none => [p]
  | some q =>
    if p.1.val ≤ q.2.val + 1 then
      xs.dropLast ++ [(q.1, core.cmp.impls.OrdU128.max q.2 p.2)]
    else xs ++ [p]

theorem push (v : V) (p : Interval) (h : v.val.length < Usize.max) :
    ∃ w, v.push p = ok w ∧ w.val = v.val ++ [p] := by
  unfold alloc.vec.Vec.push
  simp only [show v.val.length + 1 ≤ Usize.max from h, decide_true, Bool.or_true, _root_.dite_true]
  exact ⟨_, rfl, by simp⟩

theorem step (it : Iter) (v : V) (p : Interval) (xs : List Interval)
    (hi : (it : V).val = p :: xs) (hv : v.val.length < Usize.max) :
    ∃ it' w, body it v = ok (cont (it',w)) ∧ (it' : V).val = xs ∧
      w.val = insert v.val p := by
  have hn : ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some p,it') ∧
      (it' : V).val = xs := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rename_i h; rw [hi] at h; contradiction
    rename_i a rest h
    rw [hi] at h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    exact ⟨_,rfl,alloc.vec.Vec.from_val _ _⟩
  obtain ⟨it', hi', ht⟩ := hn
  obtain ⟨w, hw, hw'⟩ := push v p hv
  rcases p with ⟨start, stop⟩
  unfold body ipnet.ipnet.Ipv6Net.aggregate_loop0.body
  simp only [Aeneas.Std.uncurry, hi', bind_ok, Aeneas.Std.lift, alloc.vec.Vec.deref_mut]
  refine ⟨it', ?_⟩
  cases hl : v.val.getLast? with
  | none =>
    have h := List.getLast?_eq_none_iff.mp hl
    obtain ⟨b,hb,hback⟩ := last_empty v.slice h
    refine ⟨w, ?_, ht, ?_⟩
    · simp only [Aeneas.Std.uncurry, hb, bind_ok, hback, hw]
    · simp [hw', insert, h]
  | some q =>
    obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp hl
    obtain ⟨b,hb,hback,hwrite⟩ := last_some v.slice ys q hy
    have hc : start ≤ core.num.U128.saturating_add q.2 1#u128 ↔ start.val ≤ q.2.val + 1 := by
      rw [UScalar.le_equiv, core.num.U128.saturating_add_val]
      have hm : start.val < 2^128 := start.hmax
      change start.val ≤ min (q.2.val + 1) (2^128-1) ↔ _
      omega
    rcases q with ⟨lo, high⟩
    simp only [Aeneas.Std.uncurry, hb, bind_ok, hc, insert, hl]
    split
    · refine ⟨_, rfl, ht, ?_⟩
      rw [hy, List.dropLast_concat]
      exact (hwrite _).1
    · refine ⟨w, ?_, ht, hw'⟩
      simp only [hback, hw, bind_ok]

theorem insert_bound (ys : List Interval) (p : Interval) :
    (insert ys p).length ≤ ys.length + 1 := by
  unfold insert
  split
  · simp
  · split <;> simp

theorem merge_fold (xs : List Interval) (it : Iter) (v : V)
    (hi : (it : V).val = xs) (hb : v.val.length + xs.length ≤ Usize.max) :
    ∃ w, merge it v = ok w ∧ w.val = xs.foldl insert v.val := by
  induction xs generalizing it v with
  | nil =>
    have hn : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      rename_i h
      rw [hi] at h
      contradiction
    refine ⟨v, ?_, rfl⟩
    unfold merge ipnet.ipnet.Ipv6Net.aggregate_loop0
    rw [loop.eq_1]
    simp only [ipnet.ipnet.Ipv6Net.aggregate_loop0.body, hn, bind_ok, Aeneas.Std.uncurry]
  | cons x xs ih =>
    rw [List.length_cons] at hb
    obtain ⟨it', v', hstep, hit, hv⟩ := step it v x xs hi (by omega)
    have hbound := insert_bound v.val x
    obtain ⟨w, hm, hw⟩ := ih it' v' hit (by rw [hv]; omega)
    refine ⟨w, ?_, by rw [hw, hv, List.foldl_cons]⟩
    unfold merge ipnet.ipnet.Ipv6Net.aggregate_loop0
    rw [loop.eq_1]
    unfold body at hstep
    simp only [hstep, bind_ok]
    exact hm

def covers (xs : List Interval) (a : Nat) : Prop :=
  ∃ x ∈ xs, x.1.val ≤ a ∧ a ≤ x.2.val
def valid (xs : List Interval) : Prop := ∀ x ∈ xs, x.1.val ≤ x.2.val
def gap (x y : Interval) : Prop := x.2.val + 1 < y.1.val
def before (xs ys : List Interval) : Prop := ∀ x ∈ xs, ∀ y ∈ ys, x.1.val ≤ y.1.val

theorem covers_snoc (xs : List Interval) (p : Interval) (a : Nat) :
    covers (xs ++ [p]) a ↔ covers xs a ∨ p.1.val ≤ a ∧ a ≤ p.2.val := by
  simp only [covers, List.mem_append, List.mem_singleton, or_and_right,
    exists_or, exists_eq_left]

theorem insert_ok (ys : List Interval) (p : Interval) (xs : List Interval)
    (hv : valid ys) (hg : ys.Pairwise gap) (hp : p.1.val ≤ p.2.val)
    (hb : before ys (p :: xs)) (hs : ∀ y ∈ xs, p.1.val ≤ y.1.val) :
    valid (insert ys p) ∧ (insert ys p).Pairwise gap ∧ before (insert ys p) xs ∧
      ∀ a, covers (insert ys p) a ↔ covers ys a ∨ (p.1.val ≤ a ∧ a ≤ p.2.val) := by
  cases he : ys.getLast? with
  | none =>
    have h := List.getLast?_eq_none_iff.mp he
    subst ys
    simp [insert, valid, hp, before, covers]
    exact fun a b => hs (a,b)
  | some q =>
    obtain ⟨zs,rfl⟩ := List.getLast?_eq_some_iff.mp he
    simp only [valid, before, List.pairwise_append, List.pairwise_singleton,
      List.forall_mem_append, List.forall_mem_singleton, List.forall_mem_cons,
      true_and, gap] at hv hg hb
    have hmax : (core.cmp.impls.OrdU128.max q.2 p.2).val = max q.2.val p.2.val := by
      exact core.cmp.impls.OrdU128.max_val _ _
    simp only [insert, List.getLast?_concat, List.dropLast_concat]
    split
    · simp only [valid, before, List.pairwise_append, List.pairwise_singleton,
        List.forall_mem_append, List.forall_mem_singleton, true_and, gap, hmax]
      refine ⟨⟨hv.1, by omega⟩, hg, ⟨fun x hx => (hb.1 x hx).2, hb.2.2⟩, ?_⟩
      intro a
      rw [covers_snoc, covers_snoc]
      simp only [hmax]
      have := hb.2.1
      by_cases hz : covers zs a
      · simp [hz]
      · simp only [hz, false_or]; omega
    · simp only [valid, before, List.pairwise_append, List.pairwise_singleton,
        List.forall_mem_append, List.forall_mem_singleton, true_and, gap]
      refine ⟨⟨hv, hp⟩, ⟨hg, ?_, by omega⟩, ⟨⟨fun x hx => (hb.1 x hx).2, hb.2.2⟩,hs⟩, ?_⟩
      · intro x hx
        have := hg.2 x hx
        omega
      · exact covers_snoc _ _

theorem fold_ok (xs ys : List Interval) (hv : valid ys) (hg : ys.Pairwise gap)
    (hb : before ys xs) (hx : valid xs) (hs : xs.Pairwise lex) :
    valid (xs.foldl insert ys) ∧ (xs.foldl insert ys).Pairwise gap ∧
      ∀ a, covers (xs.foldl insert ys) a ↔ covers ys a ∨ covers xs a := by
  induction xs generalizing ys with
  | nil => exact ⟨hv,hg,by simp [covers]⟩
  | cons p xs ih =>
    rw [List.pairwise_cons] at hs
    rw [valid, List.forall_mem_cons] at hx
    obtain ⟨hv', hg', hb', hc⟩ := insert_ok ys p xs hv hg hx.1 hb (by
      intro y hy
      have h := hs.1 y hy
      unfold lex at h
      omega)
    obtain ⟨v,g,c⟩ := ih _ hv' hg' hb' hx.2 hs.2
    refine ⟨v,g,fun a => ?_⟩
    rw [List.foldl_cons, c, hc, or_assoc]
    simp only [covers, List.mem_cons, or_and_right, exists_or, exists_eq_left]

theorem merge_sorted (it : Iter) (v : V) (he : v.val = [])
    (hv : valid (it : V).val) (hs : (it : V).val.Pairwise lex) :
    ∃ w, merge it v = ok w ∧ valid w.val ∧ w.val.Pairwise gap ∧
      ∀ a, covers w.val a ↔ covers (it : V).val a := by
  obtain ⟨w,hm,hw⟩ := merge_fold (it : V).val it v rfl (by
    rw [he, List.length_nil, Nat.zero_add]
    exact (it : V).slice.property)
  rw [he] at hw
  obtain ⟨h1,h2,h3⟩ := fold_ok _ [] (by simp [valid]) (by simp) (by simp [before]) hv hs
  refine ⟨w, hm, ?_⟩
  rw [hw]
  exact ⟨h1,h2,fun a => (h3 a).trans (by simp [covers])⟩

end Aggregate6
