import UnicodeXidAdapted

/-! Generated binary search over a sorted table of closed `u32` intervals. -/

open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace unicode_xid.proofs

theorem spec_result_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ out, m = .ok out ∧ p out := by
  cases m using Result.cases with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp h⟩
  | vis effect k => exact False.elim ((WP.spec_vis effect k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

theorem usize_add_ok (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, (x + y) = Result.ok z ∧ z.val = x.val + y.val :=
  spec_result_ok (Usize.add_spec h)

theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, (x - y) = Result.ok z ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, _⟩ := spec_result_ok (Usize.sub_spec h)
  exact ⟨z, hz, hv⟩

theorem usize_div_two_ok (x : Usize) :
    ∃ z : Usize, (x / 2#usize) = Result.ok z ∧ z.val = x.val / 2 := by
  obtain ⟨z, hz, hv⟩ := spec_result_ok (Usize.div_spec x (y := 2#usize) (by decide))
  exact ⟨z, hz, by simpa using hv⟩

/-- Entry `i` of the table is a closed interval containing `c`. -/
def Hit (l : List (U32 × U32)) (c : Nat) (i : Nat) : Prop :=
  ∃ h : i < l.length, (l[i].1).val ≤ c ∧ c ≤ (l[i].2).val

/-- Every entry is a nonempty closed interval and earlier entries lie strictly
below later ones. -/
def SortedRanges (l : List (U32 × U32)) : Prop :=
  (∀ i (h : i < l.length), (l[i].1).val ≤ (l[i].2).val) ∧
  ∀ i j (hi : i < l.length) (hj : j < l.length), i < j → (l[i].2).val < (l[j].1).val

theorem range_cmp_eq (c lo hi : U32) :
    adapted.range_cmp c lo hi =
      .ok (if c.val < lo.val then Ordering.gt else if hi.val < c.val then Ordering.lt
           else Ordering.eq) := by
  unfold adapted.range_cmp
  by_cases h1 : c.val < lo.val
  · have : lo > c := by scalar_tac
    simp [this, h1]
  · have : ¬ lo > c := by scalar_tac
    by_cases h2 : hi.val < c.val
    · have : hi < c := by scalar_tac
      simp [*]
    · have : ¬ hi < c := by scalar_tac
      simp [*]

/-- The table read through `adapted.entry` is the list `L`. -/
def EntryModel (r : Slice (Array (U32 × U32) 64#usize)) (L : List (U32 × U32)) : Prop :=
  ∀ (i : Usize) (h : i.val < L.length), adapted.entry r i = .ok (L[i.val]'h)

/-- Loop state invariant: the window `[base, base + size)` is nonempty, lies in
the table, and contains every hit. -/
def LoopInv (l : List (U32 × U32)) (c : Nat) (p : Usize × Usize) : Prop :=
  1 ≤ p.1.val ∧ p.2.val + p.1.val ≤ l.length ∧
    ∀ i, Hit l c i → p.2.val ≤ i ∧ i < p.2.val + p.1.val

theorem binary_search_range_loop_spec (c : U32) (r : Slice (Array (U32 × U32) 64#usize))
    (L : List (U32 × U32)) (hL : L.length ≤ Usize.max) (he : EntryModel r L)
    (hs : SortedRanges L) (size base : Usize) (hinv : LoopInv L c.val (size, base)) :
    ∃ b : Usize, adapted.binary_search_range_loop c r size base = .ok b ∧
      b.val < L.length ∧ ∀ i, Hit L c.val i → i = b.val := by
  apply spec_result_ok
  unfold adapted.binary_search_range_loop
  apply loop.spec_decr_nat (measure := fun p => p.1.val) (inv := LoopInv L c.val)
  · rintro ⟨sz, bs⟩ ⟨h1, hb, hhit⟩
    change 1 ≤ sz.val at h1
    change bs.val + sz.val ≤ L.length at hb
    change ∀ i, Hit L c.val i → bs.val ≤ i ∧ i < bs.val + sz.val at hhit
    simp only [adapted.binary_search_range_loop.body]
    by_cases hgt : sz.val > 1
    · have hgt' : sz > 1#usize := by scalar_tac
      obtain ⟨half, hhalf, hhalfV⟩ := usize_div_two_ok sz
      obtain ⟨mid, hmid, hmidV⟩ := usize_add_ok bs half (by scalar_tac)
      have hmidlt : mid.val < L.length := by omega
      obtain ⟨szn, hszn, hsznV⟩ := usize_sub_ok sz half (by omega)
      have hlo := hs.1 mid.val hmidlt
      have hord : ∀ i (hi : i < L.length), mid.val < i →
          (L[mid.val]'hmidlt).2.val < (L[i]'hi).1.val :=
        fun i hi hlt => hs.2 mid.val i hmidlt hi hlt
      have hord' : ∀ i (hi : i < L.length), i < mid.val →
          (L[i]'hi).2.val < (L[mid.val]'hmidlt).1.val :=
        fun i hi hlt => hs.2 i mid.val hi hmidlt hlt
      simp only [hgt', ite_true, hhalf, hmid, he mid hmidlt, bind_ok]
      generalize hp : (L[mid.val]'hmidlt) = p at hlo hord hord' ⊢
      obtain ⟨lo, hi⟩ := p
      simp only at hlo hord hord'
      simp only [uncurry_apply_pair, range_cmp_eq, bind_ok]
      by_cases hc1 : c.val < lo.val
      · simp only [hc1, ite_true, hszn, bind_ok, WP.spec_ok, LoopInv]
        refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
        intro i hit
        obtain ⟨hil, hi1, hi2⟩ := hit
        have := hhit i ⟨hil, hi1, hi2⟩
        refine ⟨this.1, ?_⟩
        by_contra hge
        simp only [not_lt] at hge
        rcases Nat.lt_or_ge mid.val i with hlt | hle
        · have := hord i hil hlt
          omega
        · have hieq : i = mid.val := by omega
          subst hieq
          rw [hp] at hi1
          simp only at hi1
          omega
      · by_cases hc2 : hi.val < c.val
        · simp only [hc1, hc2, ite_true, ite_false, hszn, bind_ok, WP.spec_ok, LoopInv]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro i hit
          obtain ⟨hil, hi1, hi2⟩ := hit
          have := hhit i ⟨hil, hi1, hi2⟩
          refine ⟨?_, by omega⟩
          by_contra hlt
          simp only [not_le] at hlt
          have := hord' i hil hlt
          omega
        · simp only [hc1, hc2, ite_false, hszn, bind_ok, WP.spec_ok, LoopInv]
          refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
          intro i hit
          obtain ⟨hil, hi1, hi2⟩ := hit
          have := hhit i ⟨hil, hi1, hi2⟩
          refine ⟨?_, by omega⟩
          by_contra hlt
          simp only [not_le] at hlt
          have := hord' i hil hlt
          omega
    · have hle : ¬ sz > 1#usize := by scalar_tac
      simp only [hle, ite_false, WP.spec_ok]
      refine ⟨by omega, ?_⟩
      intro i hit
      have := hhit i hit
      omega
  · exact hinv

/-- The generated search succeeds and reports `true` exactly when some entry of
the sorted table contains `c`. -/
theorem bsearch_range_table_spec (c : U32) (r : Slice (Array (U32 × U32) 64#usize))
    (L : List (U32 × U32)) (len : Usize) (hlen : len.val = L.length) (he : EntryModel r L)
    (hs : SortedRanges L) :
    ∃ b, adapted.bsearch_range_table c r len = .ok b ∧ (b = true ↔ ∃ i, Hit L c.val i) := by
  have hL : L.length ≤ Usize.max := by have := len.hBounds; scalar_tac
  unfold adapted.bsearch_range_table adapted.binary_search_range
  by_cases h0 : len.val = 0
  · have : len = 0#usize := by scalar_tac
    have hnone : ¬ ∃ i, Hit L c.val i := by
      rintro ⟨i, hi, _⟩
      omega
    simp [this, hnone]
  · have hne : ¬ len = 0#usize := by scalar_tac
    obtain ⟨b, hb, hblt, hbhit⟩ := binary_search_range_loop_spec c r L hL he hs len 0#usize
      ⟨by scalar_tac, by simp; omega, fun i hi => by obtain ⟨hil, _⟩ := hi; simp; omega⟩
    simp only [hne, ite_false, hb, he b hblt, bind_ok]
    have hbit : ∀ i, Hit L c.val i ↔ i = b.val ∧
        (L[b.val]'hblt).1.val ≤ c.val ∧ c.val ≤ (L[b.val]'hblt).2.val := by
      intro i
      constructor
      · intro hit
        have := hbhit i hit
        subst this
        obtain ⟨_, h1, h2⟩ := hit
        exact ⟨rfl, h1, h2⟩
      · rintro ⟨rfl, h1, h2⟩
        exact ⟨hblt, h1, h2⟩
    generalize hp : (L[b.val]'hblt) = p at hbit ⊢
    obtain ⟨lo, hi⟩ := p
    simp only [uncurry_apply_pair]
    simp only [range_cmp_eq, bind_ok]
    by_cases hc1 : c.val < lo.val
    · have hnone : ¬ ∃ i, Hit L c.val i := by
        rintro ⟨i, hit⟩
        have := (hbit i).mp hit
        simp only at this
        omega
      simp [hc1, hnone]
    · by_cases hc2 : hi.val < c.val
      · have hnone : ¬ ∃ i, Hit L c.val i := by
          rintro ⟨i, hit⟩
          have := (hbit i).mp hit
          simp only at this
          omega
        obtain ⟨b1, hb1, _⟩ := usize_add_ok b 1#usize (by scalar_tac)
        simp [hc1, hc2, hnone, hb1]
      · have hsome : ∃ i, Hit L c.val i :=
          ⟨b.val, (hbit b.val).mpr ⟨rfl, by simp only; omega, by simp only; omega⟩⟩
        simp [hc1, hc2, hsome]

end unicode_xid.proofs
