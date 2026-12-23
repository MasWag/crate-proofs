import Proofs.Slices

open Aeneas Aeneas.Std
namespace utf8_iter
open utf_types.utf8

abbrev State := handler.Utf8CharsWithHandler

def rustOkWith {α β : Type} (check : Bool) (payload : α → Prop)
    (out : core.result.Result α β) : Prop :=
  match out with
  | .Ok x => check = true ∧ payload x
  | .Err _ => check = false

/-- Correspondence between checked callback arguments and their original bytes. -/
structure PayloadViews where
  ascii : Ascii → U8 → Prop
  two : TwoByteSequence → U8 → U8 → Prop
  three : ThreeByteSequence → U8 → U8 → U8 → Prop
  four : FourByteSequence → U8 → U8 → U8 → U8 → Prop

structure StepChecks where
  ascii : U8 → Bool
  two : U8 → U8 → Bool
  three : U8 → U8 → U8 → Bool
  four : U8 → U8 → U8 → U8 → Bool
  prefix2 : U8 → U8 → Bool
  prefix3 : U8 → U8 → U8 → Bool

def forwardFallbackPlan (c : StepChecks) (bytes : List U8) :
    Nat × Option (List U8) :=
  match bytes with
  | [] => (0, none)
  | a :: rest =>
    if c.ascii a then (1, some [a]) else
      match rest with
      | [] => (1, none)
      | b :: rest =>
        if c.two a b then (2, some [a, b]) else
          match rest with
          | d :: _ =>
            if c.three a b d then (3, some [a, b, d])
            else if c.prefix3 a b d then (3, none)
            else if c.prefix2 a b then (2, none) else (1, none)
          | [] => if c.prefix2 a b then (2, none) else (1, none)

/-- The number of consumed bytes and, for a valid word, its original bytes.
Consumption of zero bytes represents exhaustion. A positive count paired with
`none` represents an error callback. -/
def forwardPlan (c : StepChecks) (bytes : List U8) : Nat × Option (List U8) :=
  match bytes with
  | a :: b :: d :: e :: _ => if c.four a b d e then (4, some [a, b, d, e]) else forwardFallbackPlan c bytes
  | _ => forwardFallbackPlan c bytes

structure CheckFacts (c : StepChecks) (v : PayloadViews) where
  ascii : ∀ a, Ascii.try_new a ⦃ o => rustOkWith (c.ascii a) (fun x => v.ascii x a) o ⦄
  two : ∀ a b, TwoByteSequence.try_new a b ⦃ o => rustOkWith (c.two a b) (fun x => v.two x a b) o ⦄
  prep2 : ∀ a b, PreparedTwoBytes.new a b
    ⦃ p => p.first = a ∧ p.second = b ∧
      PreparedTwoBytes.sequence_prefix p ⦃ t => t = c.prefix2 a b ⦄ ∧
      ∀ d, PreparedThreeBytes.new_with_prepared p d
        ⦃ q => ThreeByteSequence.try_new_with_prepared q ⦃ o => rustOkWith (c.three a b d) (fun x => v.three x a b d) o ⦄ ∧
          PreparedThreeBytes.prefix_of_four_byte q ⦃ t => t = c.prefix3 a b d ⦄ ⦄ ⦄
  prep3 : ∀ a b d, PreparedThreeBytes.new a b d
    ⦃ q => ThreeByteSequence.try_new_with_prepared q ⦃ o => rustOkWith (c.three a b d) (fun x => v.three x a b d) o ⦄ ∧
      ∀ e, FourByteSequence.try_new_with_prepared q e ⦃ o => rustOkWith (c.four a b d e) (fun x => v.four x a b d e) o ⦄ ⦄
  four_disjoint : ∀ a b d e, c.four a b d e = true →
    c.ascii a = false ∧ c.two a b = false ∧ c.three a b d = false

/-- Callback success and output are conditional on the handler's interpretation
of the exact payload. An error and a valid encoded U+FFFD have distinct inputs
to that interpretation. -/
structure HandlerTotal {H O : Type} (v : PayloadViews)
    (h : handler.Utf8Handler H O) (s : H) (decode : Option (List U8) → O) where
  ascii : ∀ x a, v.ascii x a → h.single_byte s x ⦃ r => r = decode (some [a]) ⦄
  two : ∀ x a b, v.two x a b → h.two_byte s x ⦃ r => r = decode (some [a, b]) ⦄
  three : ∀ x a b d, v.three x a b d → h.three_byte s x ⦃ r => r = decode (some [a, b, d]) ⦄
  four : ∀ x a b d e, v.four x a b d e → h.four_byte s x ⦃ r => r = decode (some [a, b, d, e]) ⦄
  error : h.error s ⦃ r => r = decode none ⦄

def forwardPost {H O : Type} (self : State H O) (decode : Option (List U8) → O)
    (decision : Nat × Option (List U8)) (out : Option O × State H O) : Prop :=
  out.2.handler = self.handler ∧
    out.2.remaining.val = self.remaining.val.drop decision.1 ∧
    out.1 = (if decision.1 = 0 then none else some (decode decision.2))

set_option maxHeartbeats 2000000 in
theorem forward_fallback {H O : Type} (c : StepChecks) {v : PayloadViews} (hc : CheckFacts c v)
    (h : handler.Utf8Handler H O) (self : State H O) (decode : Option (List U8) → O)
    (ht : HandlerTotal v h self.handler decode) :
    handler.Utf8CharsWithHandler.next_fallback h self
      ⦃ out => forwardPost self decode (forwardFallbackPlan c self.remaining.val) out ⦄ := by
  have ha := hc.ascii
  have hb := hc.two
  have hp := hc.prep2
  have hsa := ht.ascii
  have hsb := ht.two
  have hsc := ht.three
  have hse := ht.error
  dsimp only [handler.Utf8CharsWithHandler.next_fallback, handler.Utf8CharsWithHandler.error]
  step as ⟨split1, hs1⟩
  cases split1 with
  | none => simp [forwardPost, forwardFallbackPlan, hs1]
  | some split1 =>
    obtain ⟨a, rest1⟩ := split1
    simp only at hs1
    step with ha as ⟨ok1, h1⟩
    cases ok1 with
    | Ok a' =>
      obtain ⟨h1, hv1⟩ := h1
      step with (hsa a' a hv1) as ⟨_, hout⟩
      simp [forwardPost, forwardFallbackPlan, hs1, h1, hout]
    | Err e1 =>
      change _ = false at h1
      step as ⟨split2, hs2⟩
      cases split2 with
      | none =>
        step with hse as ⟨_, hout⟩
        simp [forwardPost, forwardFallbackPlan, hs1, hs2, h1, hout]
      | some split2 =>
        obtain ⟨b, rest2⟩ := split2
        simp only at hs2
        step with hb as ⟨ok2, h2⟩
        cases ok2 with
        | Ok b' =>
          obtain ⟨h2, hv2⟩ := h2
          step with (hsb b' a b hv2) as ⟨_, hout⟩
          simp [forwardPost, forwardFallbackPlan, hs1, hs2, h1, h2, hout]
        | Err e2 =>
          change _ = false at h2
          step with hp as ⟨p, _, _, hprefix2, hprep3⟩
          step as ⟨split3, hs3⟩
          cases split3 with
          | none =>
            step with hprefix2 as ⟨isPrefix2, hpe2⟩
            cases isPrefix2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> step with hse
            all_goals simp_all [forwardPost, forwardFallbackPlan]
          | some split3 =>
            obtain ⟨d, rest3⟩ := split3
            simp only at hs3
            step with hprep3 as ⟨q, htry3, hprefix3⟩
            step with htry3 as ⟨ok3, h3⟩
            cases ok3 with
            | Ok d' =>
              obtain ⟨h3, hv3⟩ := h3
              step with (hsc d' a b d hv3) as ⟨_, hout⟩
              simp [forwardPost, forwardFallbackPlan, hs1, hs2, hs3, h1, h2, h3, hout]
            | Err e3 =>
              change _ = false at h3
              step with hprefix3 as ⟨isPrefix3, hpe3⟩
              cases isPrefix3
              all_goals simp only [Bool.false_eq_true, ite_false, ite_true]
              · step with hprefix2 as ⟨isPrefix2, hpe2⟩
                cases isPrefix2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> step with hse
                all_goals simp_all [forwardPost, forwardFallbackPlan]
              · step with hse
                simp_all [forwardPost, forwardFallbackPlan]

private theorem plan_eq_fallback_of_short (c : StepChecks) (xs : List U8) (hs : xs.length < 4) :
    forwardPlan c xs = forwardFallbackPlan c xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, xs⟩⟩⟩⟩ <;> simp [forwardPlan] at *
  omega

private theorem plan_eq_fallback_of_first (c : StepChecks) {v : PayloadViews} (hc : CheckFacts c v)
    (a : U8) (xs : List U8) (h : c.ascii a = true) :
    forwardPlan c (a :: xs) = forwardFallbackPlan c (a :: xs) := by
  rcases xs with _ | ⟨b, _ | ⟨d, _ | ⟨e, xs⟩⟩⟩ <;> simp only [forwardPlan]
  split
  · rename_i he
    have := (hc.four_disjoint a b d e he).1
    simp_all
  · rfl

private theorem plan_eq_fallback_of_two (c : StepChecks) {v : PayloadViews} (hc : CheckFacts c v)
    (a b : U8) (xs : List U8) (h : c.two a b = true) :
    forwardPlan c (a :: b :: xs) = forwardFallbackPlan c (a :: b :: xs) := by
  rcases xs with _ | ⟨d, _ | ⟨e, xs⟩⟩ <;> simp only [forwardPlan]
  split
  · rename_i he
    have := (hc.four_disjoint a b d e he).2.1
    simp_all
  · rfl

private theorem plan_eq_fallback_of_three (c : StepChecks) {v : PayloadViews} (hc : CheckFacts c v)
    (a b d : U8) (xs : List U8) (h : c.three a b d = true) :
    forwardPlan c (a :: b :: d :: xs) = forwardFallbackPlan c (a :: b :: d :: xs) := by
  rcases xs with _ | ⟨e, xs⟩ <;> simp only [forwardPlan]
  split
  · rename_i he
    have := (hc.four_disjoint a b d e he).2.2
    simp_all
  · rfl

set_option maxHeartbeats 2000000 in
theorem forward_fast {H O : Type} (c : StepChecks) {v : PayloadViews} (hc : CheckFacts c v)
    (h : handler.Utf8Handler H O) (self : State H O) (decode : Option (List U8) → O)
    (ht : HandlerTotal v h self.handler decode) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.next h self
      ⦃ out => forwardPost self decode (forwardPlan c self.remaining.val) out ⦄ := by
  have ha := hc.ascii
  have hb := hc.two
  have hp := hc.prep3
  have hsa := ht.ascii
  have hsb := ht.two
  have hsc := ht.three
  have hsd := ht.four
  dsimp only [handler.Utf8CharsWithHandler.Insts.CoreIterTraitsIteratorIterator.next]
  split
  rotate_left
  · rename_i hm
    rw [plan_eq_fallback_of_short c _ (by scalar_tac)]
    exact forward_fallback c hc h self decode ht
  rename_i hm
  have hlen : 4 ≤ self.remaining.val.length := by scalar_tac
  step as ⟨split1, hs1⟩
  cases split1 with
  | none => simp_all
  | some split1 =>
    obtain ⟨a, rest1⟩ := split1
    simp only [core.option.Option.unwrap, Result.ofOption]
    simp only at hs1
    step with ha as ⟨ok1, h1⟩
    cases ok1 with
    | Ok a' =>
      obtain ⟨h1, hv1⟩ := h1
      step with (hsa a' a hv1) as ⟨_, hout⟩
      simp [forwardPost, hs1, plan_eq_fallback_of_first c hc a rest1.val h1, forwardFallbackPlan, h1, hout]
    | Err e1 =>
      change _ = false at h1
      step as ⟨split2, hs2⟩
      cases split2 with
      | none => simp_all
      | some split2 =>
        obtain ⟨b, rest2⟩ := split2
        simp only at hs2
        step with hb as ⟨ok2, h2⟩
        cases ok2 with
        | Ok b' =>
          obtain ⟨h2, hv2⟩ := h2
          step with (hsb b' a b hv2) as ⟨_, hout⟩
          simp [forwardPost, hs1, hs2, plan_eq_fallback_of_two c hc a b rest2.val h2, forwardFallbackPlan, h1, h2, hout]
        | Err e2 =>
          change _ = false at h2
          step as ⟨split3, hs3⟩
          cases split3 with
          | none => simp_all
          | some split3 =>
            obtain ⟨d, rest3⟩ := split3
            simp only at hs3
            step with hp as ⟨q, htry3, htry4⟩
            step with htry3 as ⟨ok3, h3⟩
            cases ok3 with
            | Ok d' =>
              obtain ⟨h3, hv3⟩ := h3
              step with (hsc d' a b d hv3) as ⟨_, hout⟩
              simp [forwardPost, hs1, hs2, hs3, plan_eq_fallback_of_three c hc a b d rest3.val h3,
                forwardFallbackPlan, h1, h2, h3, hout]
            | Err e3 =>
              change _ = false at h3
              step as ⟨split4, hs4⟩
              cases split4 with
              | none => simp_all
              | some split4 =>
                obtain ⟨e, rest4⟩ := split4
                simp only at hs4
                step with htry4 as ⟨ok4, h4⟩
                cases ok4 with
                | Ok e' =>
                  obtain ⟨h4, hv4⟩ := h4
                  step with (hsd e' a b d e hv4) as ⟨_, hout⟩
                  simp [forwardPost, forwardPlan, hs1, hs2, hs3, hs4, h4, hout]
                | Err e4 =>
                  change _ = false at h4
                  have hp : forwardPlan c self.remaining.val = forwardFallbackPlan c self.remaining.val := by
                    simp [forwardPlan, hs1, hs2, hs3, hs4, h4]
                  rw [hp]
                  exact forward_fallback c hc h self decode ht

def backwardFallbackPlan (c : StepChecks) (bytes : List U8) :
    Nat × Option (List U8) :=
  match bytes with
  | [] => (0, none)
  | a :: rest =>
    if c.ascii a then (1, some [a]) else
      match rest with
      | [] => (1, none)
      | b :: rest =>
        if c.two b a then (2, some [b, a]) else
          match rest with
          | d :: _ =>
            if c.three d b a then (3, some [d, b, a])
            else if c.prefix3 d b a then (3, none)
            else if c.prefix2 b a then (2, none) else (1, none)
          | [] => if c.prefix2 b a then (2, none) else (1, none)

/-- Reverse step plan on bytes in reverse input order. Callback payloads retain input order. -/
def backwardPlan (c : StepChecks) (bytes : List U8) : Nat × Option (List U8) :=
  match bytes with
  | a :: b :: d :: e :: _ => if c.four e d b a then (4, some [e, d, b, a]) else backwardFallbackPlan c bytes
  | _ => backwardFallbackPlan c bytes

structure BackCheckFacts (c : StepChecks) (v : PayloadViews) where
  ascii : ∀ a, Ascii.try_new a ⦃ o => rustOkWith (c.ascii a) (fun x => v.ascii x a) o ⦄
  two : ∀ a b, TwoByteSequence.try_new a b ⦃ o => rustOkWith (c.two a b) (fun x => v.two x a b) o ⦄
  three : ∀ a b d, ThreeByteSequence.try_new a b d
    ⦃ o => rustOkWith (c.three a b d) (fun x => v.three x a b d) o ⦄
  four : ∀ a b d e, FourByteSequence.try_new a b d e
    ⦃ o => rustOkWith (c.four a b d e) (fun x => v.four x a b d e) o ⦄
  prep2 : ∀ a b, PreparedTwoBytes.new a b
    ⦃ p => p.first = a ∧ p.second = b ∧
      PreparedTwoBytes.sequence_prefix p ⦃ t => t = c.prefix2 a b ⦄ ⦄
  prep3 : ∀ a b d, PreparedThreeBytes.new a b d
    ⦃ q => ThreeByteSequence.try_new_with_prepared q
        ⦃ o => rustOkWith (c.three a b d) (fun x => v.three x a b d) o ⦄ ∧
      PreparedThreeBytes.prefix_of_four_byte q ⦃ t => t = c.prefix3 a b d ⦄ ⦄
  four_disjoint : ∀ a b d e, c.four e d b a = true →
    c.ascii a = false ∧ c.two b a = false ∧ c.three d b a = false

private theorem split_last_reverse_spec (bytes : Slice U8) :
    handler.split_last bytes ⦃ out =>
      match out with
      | none => bytes.val.reverse = []
      | some (byte, init) => bytes.val.reverse = byte :: init.val.reverse ⦄ := by
  apply WP.spec_mono (split_last_spec bytes)
  rintro (_ | ⟨a, init⟩) h <;> simp [h]

def backwardPost {H O : Type} (self : State H O) (decode : Option (List U8) → O)
    (decision : Nat × Option (List U8)) (out : Option O × State H O) : Prop :=
  out.2.handler = self.handler ∧
    out.2.remaining.val.reverse = self.remaining.val.reverse.drop decision.1 ∧
    out.1 = (if decision.1 = 0 then none else some (decode decision.2))

set_option maxHeartbeats 2000000 in
theorem backward_fallback {H O : Type} (c : StepChecks) {v : PayloadViews} (hc : BackCheckFacts c v)
    (h : handler.Utf8Handler H O) (self : State H O) (decode : Option (List U8) → O)
    (ht : HandlerTotal v h self.handler decode) :
    handler.Utf8CharsWithHandler.next_back_fallback h self
      ⦃ out => backwardPost self decode (backwardFallbackPlan c self.remaining.val.reverse) out ⦄ := by
  have ha := hc.ascii
  have hb := hc.two
  have hp := hc.prep2
  have hprep3 := hc.prep3
  have hsa := ht.ascii
  have hsb := ht.two
  have hsc := ht.three
  have hse := ht.error
  dsimp only [handler.Utf8CharsWithHandler.next_back_fallback, handler.Utf8CharsWithHandler.error]
  step with split_last_reverse_spec as ⟨split1, hs1⟩
  cases split1 with
  | none =>
    have he : self.remaining.val = [] := List.reverse_eq_nil_iff.mp hs1
    simp [backwardPost, backwardFallbackPlan, he]
  | some split1 =>
    obtain ⟨a, rest1⟩ := split1
    simp only at hs1
    step with ha as ⟨ok1, h1⟩
    cases ok1 with
    | Ok a' =>
      obtain ⟨h1, hv1⟩ := h1
      step with (hsa a' a hv1) as ⟨_, hout⟩
      simp [backwardPost, backwardFallbackPlan, hs1, h1, hout]
    | Err e1 =>
      change _ = false at h1
      step with split_last_reverse_spec as ⟨split2, hs2⟩
      cases split2 with
      | none =>
        step with hse as ⟨_, hout⟩
        simp [backwardPost, backwardFallbackPlan, hs1, hs2, h1, hout]
      | some split2 =>
        obtain ⟨b, rest2⟩ := split2
        simp only at hs2
        step with hb as ⟨ok2, h2⟩
        cases ok2 with
        | Ok b' =>
          obtain ⟨h2, hv2⟩ := h2
          step with (hsb b' b a hv2) as ⟨_, hout⟩
          simp [backwardPost, backwardFallbackPlan, hs1, hs2, h1, h2, hout]
        | Err e2 =>
          change _ = false at h2
          step with hp as ⟨p, _, _, hprefix2⟩
          step with split_last_reverse_spec as ⟨split3, hs3⟩
          cases split3 with
          | none =>
            step with hprefix2 as ⟨isPrefix2, hpe2⟩
            cases isPrefix2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> step with hse
            all_goals simp_all [backwardPost, backwardFallbackPlan]
          | some split3 =>
            obtain ⟨d, rest3⟩ := split3
            simp only at hs3
            step with hprep3 as ⟨q, htry3, hprefix3⟩
            step with htry3 as ⟨ok3, h3⟩
            cases ok3 with
            | Ok d' =>
              obtain ⟨h3, hv3⟩ := h3
              step with (hsc d' d b a hv3) as ⟨_, hout⟩
              simp [backwardPost, backwardFallbackPlan, hs1, hs2, hs3, h1, h2, h3, hout]
            | Err e3 =>
              change _ = false at h3
              step with hprefix3 as ⟨isPrefix3, hpe3⟩
              cases isPrefix3
              all_goals simp only [Bool.false_eq_true, ite_false, ite_true]
              · step with hprefix2 as ⟨isPrefix2, hpe2⟩
                cases isPrefix2 <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> step with hse
                all_goals simp_all [backwardPost, backwardFallbackPlan]
              · step with hse
                simp_all [backwardPost, backwardFallbackPlan]

private theorem backward_plan_eq_fallback_of_short (c : StepChecks) (xs : List U8) (hs : xs.length < 4) :
    backwardPlan c xs = backwardFallbackPlan c xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨d, _ | ⟨e, xs⟩⟩⟩⟩ <;> simp [backwardPlan] at *
  omega

private theorem backward_plan_eq_fallback_of_first (c : StepChecks) {v : PayloadViews} (hc : BackCheckFacts c v)
    (a : U8) (xs : List U8) (h : c.ascii a = true) :
    backwardPlan c (a :: xs) = backwardFallbackPlan c (a :: xs) := by
  rcases xs with _ | ⟨b, _ | ⟨d, _ | ⟨e, xs⟩⟩⟩ <;> simp only [backwardPlan]
  split
  · rename_i he
    have := (hc.four_disjoint a b d e he).1
    simp_all
  · rfl

private theorem backward_plan_eq_fallback_of_two (c : StepChecks) {v : PayloadViews} (hc : BackCheckFacts c v)
    (a b : U8) (xs : List U8) (h : c.two b a = true) :
    backwardPlan c (a :: b :: xs) = backwardFallbackPlan c (a :: b :: xs) := by
  rcases xs with _ | ⟨d, _ | ⟨e, xs⟩⟩ <;> simp only [backwardPlan]
  split
  · rename_i he
    have := (hc.four_disjoint a b d e he).2.1
    simp_all
  · rfl

private theorem backward_plan_eq_fallback_of_three (c : StepChecks) {v : PayloadViews} (hc : BackCheckFacts c v)
    (a b d : U8) (xs : List U8) (h : c.three d b a = true) :
    backwardPlan c (a :: b :: d :: xs) = backwardFallbackPlan c (a :: b :: d :: xs) := by
  rcases xs with _ | ⟨e, xs⟩ <;> simp only [backwardPlan]
  split
  · rename_i he
    have := (hc.four_disjoint a b d e he).2.2
    simp_all
  · rfl

set_option maxHeartbeats 2000000 in
theorem backward_fast {H O : Type} (c : StepChecks) {v : PayloadViews} (hc : BackCheckFacts c v)
    (h : handler.Utf8Handler H O) (self : State H O) (decode : Option (List U8) → O)
    (ht : HandlerTotal v h self.handler decode) :
    handler.Utf8CharsWithHandler.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back h self
      ⦃ out => backwardPost self decode (backwardPlan c self.remaining.val.reverse) out ⦄ := by
  have ha := hc.ascii
  have hb := hc.two
  have htry3 := hc.three
  have htry4 := hc.four
  have hsa := ht.ascii
  have hsb := ht.two
  have hsc := ht.three
  have hsd := ht.four
  dsimp only [handler.Utf8CharsWithHandler.Insts.CoreIterTraitsDouble_endedDoubleEndedIterator.next_back]
  split
  rotate_left
  · rename_i hm
    rw [backward_plan_eq_fallback_of_short c _ (by simpa using (show self.remaining.val.length < 4 by scalar_tac))]
    exact backward_fallback c hc h self decode ht
  rename_i hm
  have hlen : 4 ≤ self.remaining.val.reverse.length := by
    simpa using (show 4 ≤ self.remaining.val.length by scalar_tac)
  step with split_last_reverse_spec as ⟨split1, hs1⟩
  cases split1 with
  | none => simp_all
  | some split1 =>
    obtain ⟨a, rest1⟩ := split1
    simp only [core.option.Option.unwrap, Result.ofOption]
    simp only at hs1
    step with ha as ⟨ok1, h1⟩
    cases ok1 with
    | Ok a' =>
      obtain ⟨h1, hv1⟩ := h1
      step with (hsa a' a hv1) as ⟨_, hout⟩
      simp [backwardPost, hs1, backward_plan_eq_fallback_of_first c hc a rest1.val.reverse h1, backwardFallbackPlan, h1, hout]
    | Err e1 =>
      change _ = false at h1
      step with split_last_reverse_spec as ⟨split2, hs2⟩
      cases split2 with
      | none => simp_all
      | some split2 =>
        obtain ⟨b, rest2⟩ := split2
        simp only at hs2
        step with hb as ⟨ok2, h2⟩
        cases ok2 with
        | Ok b' =>
          obtain ⟨h2, hv2⟩ := h2
          step with (hsb b' b a hv2) as ⟨_, hout⟩
          simp [backwardPost, hs1, hs2, backward_plan_eq_fallback_of_two c hc a b rest2.val.reverse h2, backwardFallbackPlan, h1, h2, hout]
        | Err e2 =>
          change _ = false at h2
          step with split_last_reverse_spec as ⟨split3, hs3⟩
          cases split3 with
          | none => simp_all
          | some split3 =>
            obtain ⟨d, rest3⟩ := split3
            simp only at hs3
            step with htry3 as ⟨ok3, h3⟩
            cases ok3 with
            | Ok d' =>
              obtain ⟨h3, hv3⟩ := h3
              step with (hsc d' d b a hv3) as ⟨_, hout⟩
              simp [backwardPost, hs1, hs2, hs3, backward_plan_eq_fallback_of_three c hc a b d rest3.val.reverse h3,
                backwardFallbackPlan, h1, h2, h3, hout]
            | Err e3 =>
              change _ = false at h3
              step with split_last_reverse_spec as ⟨split4, hs4⟩
              cases split4 with
              | none => simp_all
              | some split4 =>
                obtain ⟨e, rest4⟩ := split4
                simp only at hs4
                step with htry4 as ⟨ok4, h4⟩
                cases ok4 with
                | Ok e' =>
                  obtain ⟨h4, hv4⟩ := h4
                  step with (hsd e' e d b a hv4) as ⟨_, hout⟩
                  simp [backwardPost, backwardPlan, hs1, hs2, hs3, hs4, h4, hout]
                | Err e4 =>
                  change _ = false at h4
                  have hp : backwardPlan c self.remaining.val.reverse = backwardFallbackPlan c self.remaining.val.reverse := by
                    simp [backwardPlan, hs1, hs2, hs3, hs4, h4]
                  rw [hp]
                  exact backward_fallback c hc h self decode ht

end utf8_iter
