import Proofs.Validators

open Aeneas Aeneas.Std utf8_iter
open utf8_iter.utf_types.utf8

namespace Utf8Iter

def utf8Payloads : PayloadViews :=
  ⟨asciiView, twoView, threeView, fourView⟩

private theorem ascii_checked (a : U8) :
    Ascii.try_new a
      ⦃ out => rustOkWith (standardChecks.ascii a)
          (fun x => utf8Payloads.ascii x a) out ⦄ := by
  apply WP.spec_mono (ascii_try_spec a)
  intro out hout
  cases out <;> simpa [rustOkWith, standardChecks, utf8Payloads] using hout

private theorem two_checked (a b : U8) :
    TwoByteSequence.try_new a b
      ⦃ out => rustOkWith (standardChecks.two a b)
          (fun x => utf8Payloads.two x a b) out ⦄ := by
  apply WP.spec_mono (two_try_spec a b)
  intro out hout
  cases out <;> simpa [rustOkWith, standardChecks, utf8Payloads] using hout

private theorem three_checked (a b d : U8) :
    ThreeByteSequence.try_new_with_prepared (preparedThree a b d)
      ⦃ out => rustOkWith (standardChecks.three a b d)
          (fun x => utf8Payloads.three x a b d) out ⦄ := by
  apply WP.spec_mono (three_try_spec a b d)
  intro out hout
  cases out <;> simpa [rustOkWith, standardChecks, utf8Payloads] using hout

private theorem four_checked (a b d e : U8) :
    FourByteSequence.try_new_with_prepared (preparedThree a b d) e
      ⦃ out => rustOkWith (standardChecks.four a b d e)
          (fun x => utf8Payloads.four x a b d e) out ⦄ := by
  apply WP.spec_mono (four_try_spec a b d e)
  intro out hout
  cases out <;> simpa [rustOkWith, standardChecks, utf8Payloads] using hout

private theorem standard_checks : CheckFacts standardChecks utf8Payloads where
  ascii a := ascii_checked a
  two a b := two_checked a b
  prep2 a b := by
    apply WP.spec_mono (prepared_two_spec a b)
    rintro p rfl
    refine ⟨rfl, rfl, prefix_two_spec a b, ?_⟩
    intro d
    apply WP.spec_mono (prepared_three_with_spec a b d)
    rintro q rfl
    exact ⟨three_checked a b d, prefix_four_spec a b d⟩
  prep3 a b d := by
    apply WP.spec_mono (prepared_three_spec a b d)
    rintro q rfl
    exact ⟨three_checked a b d, fun e => four_checked a b d e⟩
  four_disjoint a b d e h := by
    simp only [standardChecks, decide_eq_true_eq] at h
    have hlo := h.1.1
    simp only [standardChecks, decide_eq_false_iff_not]
    exact ⟨by omega, fun h => by have := h.2.1; omega, fun h => by have := h.2.1; omega⟩

private theorem standard_back_checks : BackCheckFacts standardChecks utf8Payloads where
  ascii a := ascii_checked a
  two a b := two_checked a b
  three a b d := by
    simp only [ThreeByteSequence.try_new, ThreeByteSequence.is]
    step with prepared_three_spec as ⟨q, hq⟩
    subst q
    simpa only [ThreeByteSequence.try_new_with_prepared, preparedThree] using three_checked a b d
  four a b d e := by
    simp only [FourByteSequence.try_new, FourByteSequence.is]
    step with prepared_three_spec as ⟨q, hq⟩
    subst q
    simpa only [FourByteSequence.try_new_with_prepared, preparedThree] using four_checked a b d e
  prep2 a b := by
    apply WP.spec_mono (prepared_two_spec a b)
    rintro p rfl
    exact ⟨rfl, rfl, prefix_two_spec a b⟩
  prep3 a b d := by
    apply WP.spec_mono (prepared_three_spec a b d)
    rintro q rfl
    exact ⟨three_checked a b d, prefix_four_spec a b d⟩
  four_disjoint a b d e h := by
    simp only [standardChecks, decide_eq_true_eq] at h
    have ha := h.2.1
    have hb := h.1.2.2.2.2
    have hd := (allowedSecond_cont h.1.2.2.1.2.2).2
    simp only [standardChecks, decide_eq_false_iff_not]
    exact ⟨by omega, fun h => by have := h.1; omega, fun h => by have := h.1; omega⟩

def tokenShape (t : Spec.Token) : Nat × Option (List UInt8) :=
  (t.bytes.length, t.scalar.map (fun _ => t.bytes))

def partitionHeadShape (pos : Nat) (bytes : List U8) : Nat × Option (List UInt8) :=
  (((Spec.partitionFrom pos (bytes.map asByte)).head?).map tokenShape).getD (0, none)

def partitionLastShape (pos : Nat) (bytes : List U8) : Nat × Option (List UInt8) :=
  (((Spec.partitionFrom pos (bytes.map asByte)).getLast?).map tokenShape).getD (0, none)

theorem forward_plan_partition (pos : Nat) (bytes : List U8) :
    mapShape (forwardPlan standardChecks bytes) = partitionHeadShape pos bytes := by
  rw [front_plan_correct]
  cases bytes with
  | nil => simp [mapShape, canonicalFirst, partitionHeadShape, Spec.partitionFrom]
  | cons a rest =>
    have hb := (Spec.first_bounds (asByte a) (rest.map asByte)).2.2
    simp only [List.length_map, Nat.add_comm 1] at hb
    simp [canonicalFirst, mapShape, partitionHeadShape, Spec.partitionFrom_cons, tokenShape,
      List.length_take, List.map_take, Nat.min_eq_left hb, Function.comp_def]

theorem backward_plan_partition (pos : Nat) (bytes : List U8) :
    mapShape (backwardPlan standardChecks bytes.reverse) = partitionLastShape pos bytes := by
  rw [back_plan_correct, List.map_reverse]
  exact Spec.lastShape_partition pos (bytes.map asByte)

def decodeShape {O : Type} (decode : Option (List UInt8) → O)
    (shape : Nat × Option (List UInt8)) : Option O :=
  if shape.1 = 0 then none else some (decode shape.2)

theorem next_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : State H O) (decode : Option (List UInt8) → O)
    (ht : HandlerTotal utf8Payloads h self.handler (fun bs => decode (bs.map (List.map asByte))))
    (pos : Nat) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.next h self
      ⦃ item after => let token := partitionHeadShape pos self.remaining.val
        after.handler = self.handler ∧
        after.remaining.val = self.remaining.val.drop token.1 ∧
        item = decodeShape decode token ⦄ := by
  apply WP.spec_mono (forward_fast standardChecks standard_checks h self
    (fun bs => decode (bs.map (List.map asByte))) ht)
  rintro ⟨item, after⟩ hout
  rw [← forward_plan_partition]
  exact hout

theorem next_back_spec {H O : Type} (h : handler.Utf8Handler H O)
    (self : State H O) (decode : Option (List UInt8) → O)
    (ht : HandlerTotal utf8Payloads h self.handler (fun bs => decode (bs.map (List.map asByte))))
    (pos : Nat) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back h self
      ⦃ item after => let token := partitionLastShape pos self.remaining.val
        after.handler = self.handler ∧
        after.remaining.val = self.remaining.val.take (self.remaining.val.length - token.1) ∧
        item = decodeShape decode token ⦄ := by
  apply WP.spec_mono (backward_fast standardChecks standard_back_checks h self
    (fun bs => decode (bs.map (List.map asByte))) ht)
  rintro ⟨item, after⟩ hout
  rw [← backward_plan_partition]
  obtain ⟨hh, hs, ho⟩ := hout
  rw [List.drop_reverse] at hs
  exact ⟨hh, List.reverse_inj.mp hs, ho⟩

/-- The partition tracks the current offset after a front step. -/
theorem partition_after_front (pos : Nat) (bytes : List U8) :
    let width := (partitionHeadShape pos bytes).1
    Spec.partitionFrom (pos + width) ((bytes.drop width).map asByte) =
      (Spec.partitionFrom pos (bytes.map asByte)).drop 1 := by
  cases bytes with
  | nil => simp [partitionHeadShape, Spec.partitionFrom]
  | cons a rest =>
    have hb := (Spec.first_bounds (asByte a) (rest.map asByte)).2.2
    have hlen : (Spec.first (asByte a) (rest.map asByte)).1 ≤
        (asByte a :: rest.map asByte).length := by
      simp only [List.length_cons]
      omega
    simp only [partitionHeadShape, List.map_cons, Spec.partitionFrom_cons, List.head?_cons,
      Option.map_some, Option.getD_some, tokenShape, List.length_take, Nat.min_eq_left hlen,
      List.drop_succ_cons, List.drop_zero, List.map_drop]

/-- The partition continues to use the same front offset after a back step. -/
theorem partition_after_back (pos : Nat) (bytes : List U8) :
    let width := (partitionLastShape pos bytes).1
    Spec.partitionFrom pos ((bytes.take (bytes.length - width)).map asByte) =
      (Spec.partitionFrom pos (bytes.map asByte)).dropLast := by
  have hs : partitionLastShape pos bytes = Spec.lastShape (bytes.map asByte) :=
    (Spec.lastShape_partition pos (bytes.map asByte)).symm
  simpa only [hs, List.map_take, List.length_map] using
    Spec.partitionFrom_back pos (bytes.map asByte)

theorem next_empty {H O : Type} (h : handler.Utf8Handler H O)
    (self : State H O) (empty : self.remaining.val = []) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.next h self =
      .ok (none, self) := by
  have hz : Slice.len self.remaining = 0#usize := by scalar_tac
  simp [handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.next,
    handler.Utf8CharsWithHandler.next_fallback, handler.split_first, hz]

theorem next_back_empty {H O : Type} (h : handler.Utf8Handler H O)
    (self : State H O) (empty : self.remaining.val = []) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back h self =
      .ok (none, self) := by
  have hz : Slice.len self.remaining = 0#usize := by scalar_tac
  simp [handler.Utf8CharsWithHandler.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back,
    handler.Utf8CharsWithHandler.next_back_fallback, handler.split_last, hz]

end Utf8Iter
