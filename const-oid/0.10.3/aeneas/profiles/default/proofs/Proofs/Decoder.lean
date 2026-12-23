import OidCore
import Specs.Oid

open Aeneas Aeneas.Std Result ControlFlow
open const_oid

namespace OidProofs

unseal Result in
private theorem result_success {α : Type} {m : Result α} {p : α → Prop}
    (h : m ⦃ out => p out ⦄) : ∃ out, m = .ok out ∧ p out := by
  unfold Aeneas.Std.WP.spec at h
  exact h.induction (P := fun t _ => ∃ out, t = Result.ok out ∧ p out)
    (fun v _ hp => ⟨v, rfl, hp⟩)
    (fun _ _ _ hfalse => False.elim hfalse)

@[step]
theorem root_first_arc (b : U8) :
    arcs.RootArcs.first_arc b ⦃ first => first.val = b.val / 40 ⦄ := by
  unfold arcs.RootArcs.first_arc
  simp only [arcs.ARC_MAX_SECOND]
  step*

@[step]
theorem root_second_arc (b : U8) :
    arcs.RootArcs.second_arc b ⦃ second => second.val = b.val % 40 ⦄ := by
  unfold arcs.RootArcs.second_arc
  simp only [arcs.ARC_MAX_SECOND]
  step*

@[step]
theorem root_new (first second : U32) :
    arcs.RootArcs.new first second ⦃ out =>
      if first.val > 2 then out = .Err (.ArcInvalid first)
      else if second.val > 39 then out = .Err (.ArcInvalid second)
      else ∃ b, out = .Ok b ∧ b.val = OidSpec.packRoot first.val second.val ⦄ := by
  unfold arcs.RootArcs.new
  simp only [arcs.ARC_MAX_FIRST, arcs.ARC_MAX_SECOND]
  split_ifs
  all_goals step*
  simp_all [OidSpec.packRoot]
  omega

@[step]
theorem root_try_from (b : U8) :
    arcs.RootArcs.Insts.CoreConvertTryFromU8Error.try_from b ⦃ out =>
      if b.val < 120 then out = .Ok b
      else ∃ first, first.val = b.val / 40 ∧ out = .Err (.ArcInvalid first) ⦄ := by
  unfold arcs.RootArcs.Insts.CoreConvertTryFromU8Error.try_from
  simp only [arcs.ARC_MAX_SECOND]
  step as ⟨n, hn⟩
  step as ⟨radix, hr⟩
  step as ⟨first, hf⟩
  step as ⟨n', hn'⟩
  step as ⟨second, hs⟩
  have hfirst : first.val = b.val / 40 := by scalar_tac
  have hsecond : second.val = b.val % 40 := by scalar_tac
  step as ⟨r, hroot⟩
  by_cases hh : b.val < 120
  · have hf' : ¬ first.val > 2 := by omega
    have hs' : ¬ second.val > 39 := by omega
    simp only [hf', hs', ite_false] at hroot
    obtain ⟨packed, rfl, hpacked⟩ := hroot
    have heq : b = packed := by
      apply UScalar.eq_of_val_eq
      simp only [OidSpec.packRoot] at hpacked
      omega
    subst packed
    simp [core.result.Result.Insts.CoreOpsTry.branch, hh]
  · have hf' : first.val > 2 := by omega
    simp only [hf', ite_true] at hroot
    subst r
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, hh, hfirst]

/-- The release accepts any continuation run whose base-128 fold fits in u32. -/
inductive TailResult where
  | exhausted
  | unterminated
  | tooBig
  | item (value consumed : Nat)

def scanTail : List Nat → Nat → Nat → TailResult
  | [], _, consumed => if consumed = 0 then .exhausted else .unterminated
  | b :: bs, acc, consumed =>
      let value := OidSpec.foldDigit acc b
      if value ≥ 2^32 then .tooBig
      else if b < 128 then .item value (consumed + 1)
      else scanTail bs value (consumed + 1)

def tailAgrees (offset : Nat)
    (out : core.result.Result (Option U32) error.Error × Usize) : TailResult → Prop
  | .exhausted => out.1 = .Ok none ∧ out.2.val = offset
  | .unterminated => out.1 = .Err .Base128 ∧ out.2.val = offset
  | .tooBig => out.1 = .Err .ArcTooBig ∧ out.2.val = offset
  | .item n consumed => (∃ arc, out.1 = .Ok (some arc) ∧ arc.val = n) ∧
      out.2.val = offset + consumed

private theorem low_digit (b : U8) : (b &&& 127#u8).val = b.val % 128 := by
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

private theorem final_digit (b : U8) : (b &&& 128#u8) = 0#u8 ↔ b.val < 128 := by
  have hb : b.val < 256 := by scalar_tac
  have hdiv : (b.val &&& 128) / 128 = (b.val / 128) % 2 := by
    have h := Nat.and_div_two_pow (a := b.val) (b := 128) (n := 7)
    simpa [Nat.and_one_is_mod] using h
  have hmod : (b.val &&& 128) % 128 = 0 := by
    have h := Nat.and_mod_two_pow (a := b.val) (b := 128) (n := 7)
    simpa using h
  constructor
  · intro h
    have hz := congrArg (fun x : U8 => x.val) h
    change b.val &&& 128 = 0 at hz
    omega
  · intro h
    apply UScalar.eq_of_val_eq
    change b.val &&& 128 = 0
    omega

theorem try_next_tail_loop (s : Slice U8) (offset : Usize) :
    arcs.Arcs.try_next_loop 0#usize s offset offset 0#u32 ⦃ out =>
      tailAgrees offset.val out
        (scanTail ((s.val.drop offset.val).map UScalar.val) 0 0) ⦄ := by
  generalize ht : scanTail ((s.val.drop offset.val).map UScalar.val) 0 0 = target
  unfold arcs.Arcs.try_next_loop
  apply loop.spec_decr_nat
    (measure := fun (x : Usize × U32) => s.val.length - (offset.val + x.1.val))
    (inv := fun x => offset.val + x.1.val ≤ Usize.max ∧
      scanTail ((s.val.drop (offset.val + x.1.val)).map UScalar.val) x.2.val x.1.val = target)
  · intro x hx
    rcases x with ⟨count, acc⟩
    obtain ⟨hbound, htarget⟩ := hx
    dsimp only
    unfold arcs.Arcs.try_next_loop.body
    have hadd := Usize.checked_add_bv_spec offset count
    cases ha : Usize.checked_add offset count with
    | none =>
      simp only [ha] at hadd
      exact (Nat.not_lt_of_ge hbound hadd).elim
    | some idx =>
      simp only [ha] at hadd
      simp only [lift, bind_ok, core.slice.Slice.get,
        core.slice.index.Usize.get, Slice.getElem?_Usize_eq, hadd.2.1]
      rw [← htarget]
      by_cases hi : offset.val + count.val < s.val.length
      · rw [List.getElem?_eq_getElem hi, List.drop_eq_getElem_cons hi]
        simp only [List.map_cons, scanTail]
        have hinc := Usize.checked_add_bv_spec count 1#usize
        have hslice : s.val.length ≤ Usize.max := s.property
        cases hc : Usize.checked_add count 1#usize with
        | none =>
          simp only [hc] at hinc
          change Usize.max < count.val + 1 at hinc
          omega
        | some count' =>
          simp only [hc] at hinc
          have hmul := U32.checked_mul_bv_spec acc 128#u32
          cases hm : U32.checked_mul acc 128#u32 with
          | none =>
            simp only [hm] at hmul
            change U32.max < acc.val * 128 at hmul
            have hbad : 2^32 ≤ OidSpec.foldDigit acc s.val[offset.val + count.val].val := by
              rw [U32.max_eq] at hmul
              unfold OidSpec.foldDigit
              omega
            change 4294967296 ≤ _ at hbad
            simp [hbad, tailAgrees, WP.spec_ok]
          | some product =>
            simp only [hm] at hmul
            let byte := s.val[offset.val + count.val]
            let digit : U32 := UScalar.cast .U32 (byte &&& 127#u8)
            have hcast : digit.val = byte.val % 128 := by
              have hb := low_digit byte
              dsimp only [digit]
              scalar_tac
            have hp : product.val = 128 * acc.val := by
              have hp' := hmul.2.1
              change product.val = acc.val * 128 at hp'
              omega
            have hvalue : product.val + digit.val = OidSpec.foldDigit acc.val byte.val := by
              simp [hp, hcast, OidSpec.foldDigit]
            change (match U32.checked_add product digit with | none => _ | some _ => _) ⦃ _ ⦄
            have hsum := U32.checked_add_bv_spec product digit
            cases hs : U32.checked_add product digit with
            | none =>
              simp only [hs] at hsum
              have hbad : 4294967296 ≤ OidSpec.foldDigit acc.val byte.val := by
                rw [U32.max_eq, hvalue] at hsum
                omega
              simp [hbad, tailAgrees, WP.spec_ok, byte]
            | some value =>
              simp only [hs] at hsum
              have hgood : ¬ 4294967296 ≤ OidSpec.foldDigit acc.val byte.val := by
                have hv := hsum.1
                rw [U32.max_eq, hvalue] at hv
                omega
              have hval := hsum.2.1.trans hvalue
              have hcount : count'.val = count.val + 1 := hinc.2.1
              have hnext : offset.val + count'.val ≤ Usize.max := by omega
              have hgood' : ¬ OidSpec.foldDigit acc.val s.val[offset.val + count.val].val ≥ 2^32 :=
                hgood
              simp only [final_digit, hgood', ite_false]
              by_cases hlast : byte.val < 128
              · have hlast' : s.val[offset.val + count.val].val < 128 := hlast
                simp only [hlast', ite_true]
                have hcurs := Usize.checked_add_bv_spec offset count'
                cases ha' : Usize.checked_add offset count' with
                | none =>
                  simp only [ha'] at hcurs
                  omega
                | some cursor =>
                  simp only [ha'] at hcurs
                  simp [tailAgrees, WP.spec_ok, hcurs.2.1, hcount, hval, byte]
              · have hlast' : ¬ s.val[offset.val + count.val].val < 128 := hlast
                simp only [hlast', ite_false, WP.spec_ok]
                refine ⟨⟨hnext, ?_⟩, ?_⟩
                · simp only [hcount, hval, ← Nat.add_assoc, byte]
                · omega
      · have hend : s.val.length ≤ offset.val + count.val := by omega
        simp only [List.getElem?_eq_none hend, List.drop_eq_nil_iff.mpr hend, List.map_nil, scanTail]
        by_cases hc : count = 0#usize
        · subst count
          simp [tailAgrees, WP.spec_ok]
        · have hcn : count.val ≠ 0 := fun h => hc (UScalar.eq_of_val_eq h)
          simp [hc, hcn, tailAgrees, WP.spec_ok]
  · constructor
    · scalar_tac
    · simpa using ht

/-- Both root phases use the release's one-octet root grammar. -/
def rootAgrees (first : Bool) (b : Nat) (r : core.result.Result (Option U32) error.Error) : Prop :=
  if b < 120 then ∃ n, r = .Ok (some n) ∧ n.val = (if first then b / 40 else b % 40)
  else ∃ invalid, r = .Err (.ArcInvalid invalid) ∧ invalid.val = b / 40

private theorem index_zero (s : Slice U8) (b : U8) (hb : s.val[0]? = some b) :
    Slice.index_usize s 0#usize = .ok b := by
  simp [Slice.index_usize, hb]

theorem try_next_empty (s : Slice U8) (hs : s.val = []) :
    arcs.Arcs.try_next ⟨s, none⟩ = .ok (.Err .Empty, ⟨s, none⟩) := by
  simp [arcs.Arcs.try_next, core.slice.Slice.is_empty, Slice.length, hs]

theorem try_next_root_first (s : Slice U8) (b : U8) (hb : s.val[0]? = some b) :
    arcs.Arcs.try_next ⟨s, none⟩ ⦃ out =>
      rootAgrees true b.val out.1 ∧ out.2.bytes = s ∧
        out.2.cursor = if b.val < 120 then some 0#usize else none ⦄ := by
  have hn : s.val ≠ [] := by intro h; simp [h] at hb
  simp only [arcs.Arcs.try_next, core.slice.Slice.is_empty, Slice.length,
    List.length_eq_zero_iff, hn, decide_false, bind_ok, Bool.false_eq_true, ite_false,
    index_zero s b hb]
  step as ⟨r, hr⟩
  by_cases h : b.val < 120
  · simp only [h, ite_true] at hr
    subst r
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step
    simp_all [rootAgrees]
  · simp only [h, ite_false] at hr
    obtain ⟨first, hfirst, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, rootAgrees, h, hfirst]

theorem try_next_root_second (s : Slice U8) (b : U8) (hb : s.val[0]? = some b) :
    arcs.Arcs.try_next ⟨s, some 0#usize⟩ ⦃ out =>
      rootAgrees false b.val out.1 ∧ out.2.bytes = s ∧
        out.2.cursor = if b.val < 120 then some 1#usize else some 0#usize ⦄ := by
  simp only [arcs.Arcs.try_next, show (0#usize : Usize).val = 0 by rfl,
    index_zero s b hb, bind_ok]
  step as ⟨r, hr⟩
  by_cases h : b.val < 120
  · simp only [h, ite_true] at hr
    subst r
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step
    simp_all [rootAgrees]
  · simp only [h, ite_false] at hr
    obtain ⟨first, hfirst, rfl⟩ := hr
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, rootAgrees, h, hfirst]

theorem try_next_tail (s : Slice U8) (offset : Usize) (h : offset.val ≠ 0) :
    ∃ out, arcs.Arcs.try_next ⟨s, some offset⟩ = .ok out ∧ out.2.bytes = s ∧
      ∃ cursor, out.2.cursor = some cursor ∧
        tailAgrees offset.val (out.1, cursor)
          (scanTail ((s.val.drop offset.val).map UScalar.val) 0 0) := by
  obtain ⟨⟨r, cursor⟩, hr, hagree⟩ := result_success (try_next_tail_loop s offset)
  unfold arcs.Arcs.try_next
  cases hn : offset.val with
  | zero => exact (h hn).elim
  | succ n =>
    simp only [hr, bind_ok]
    refine ⟨_, rfl, rfl, cursor, rfl, ?_⟩
    simpa only [hn] using hagree


/-- A cursor at the second root phase presupposes a byte, as ensured by the first phase. -/
theorem try_next_root_second_empty (s : Slice U8) (hs : s.val = []) :
    arcs.Arcs.try_next ⟨s, some 0#usize⟩ = .fail .arrayOutOfBounds := by
  simp [arcs.Arcs.try_next, show (0#usize : Usize).val = 0 by rfl,
    Slice.index_usize, hs, bind_fail]

private theorem foldDigit_le (xs : List Nat) (acc : Nat) :
    acc ≤ xs.foldl OidSpec.foldDigit acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by unfold OidSpec.foldDigit; omega) (ih _)

private theorem scanTail_fields (bytes : List Nat) (acc count value consumed : Nat)
    (bounded : ∀ b ∈ bytes, b < 256) :
    scanTail bytes acc count = .item value consumed ↔
      ∃ leading last rest, bytes = (leading ++ [last]) ++ rest ∧
        (∀ b ∈ leading, 128 ≤ b ∧ b < 256) ∧ last < 128 ∧
        (leading ++ [last]).foldl OidSpec.foldDigit acc = value ∧
        value < 2^32 ∧ consumed = count + leading.length + 1 := by
  induction bytes generalizing acc count with
  | nil =>
    constructor
    · simp only [scanTail]
      split <;> simp
    · rintro ⟨leading, last, rest, heq, _⟩
      cases leading <;> simp at heq
  | cons b bs ih =>
    have hb := bounded b (by simp)
    have hbs : ∀ byte ∈ bs, byte < 256 := by
      intro byte hbyte
      exact bounded byte (by simp [hbyte])
    constructor
    · simp only [scanTail]
      split
      · simp
      · rename_i hfit
        split
        · intro h
          obtain ⟨rfl, rfl⟩ := TailResult.item.inj h
          exact ⟨[], b, bs, rfl, by simp, by assumption, rfl, by omega, by simp⟩
        · rename_i hhigh
          intro h
          obtain ⟨leading, last, rest, heq, hleading, hlast, hvalue, hfit, hconsumed⟩ :=
            (ih _ _ hbs).mp h
          refine ⟨b :: leading, last, rest, by simp [heq], ?_, hlast, hvalue, hfit, ?_⟩
          · simp only [List.mem_cons, forall_eq_or_imp]
            exact ⟨⟨by omega, hb⟩, hleading⟩
          · simp at hconsumed ⊢
            omega
    · rintro ⟨leading, last, rest, heq, hleading, hlast, hvalue, hfit, hconsumed⟩
      cases leading with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hv : OidSpec.foldDigit acc b = value := hvalue
        have hcount : consumed = count + 1 := by simpa using hconsumed
        simp [scanTail, hv, hlast, hcount]
        exact hfit
      | cons lead leading =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, heq⟩ := heq
        have hhigh : ¬ b < 128 := by
          have h := hleading b (by simp)
          omega
        have hv : (leading ++ [last]).foldl OidSpec.foldDigit (OidSpec.foldDigit acc b) = value := hvalue
        have hacc : ¬ OidSpec.foldDigit acc b ≥ 2^32 := by
          have h := foldDigit_le (leading ++ [last]) (OidSpec.foldDigit acc b)
          rw [hv] at h
          omega
        simp only [scanTail, hacc, hhigh, ite_false]
        apply (ih _ _ hbs).mpr
        refine ⟨leading, last, rest, heq, ?_, hlast, hv, hfit, ?_⟩
        · intro byte hbyte
          exact hleading byte (by simp [hbyte])
        · simp at hconsumed
          omega

/-- An item is returned exactly when a release-accepted tail prefix is present. -/
theorem scanTail_item_iff (bytes : List Nat) (value consumed : Nat)
    (bounded : ∀ b ∈ bytes, b < 256) :
    scanTail bytes 0 0 = .item value consumed ↔
      ∃ consumedBytes suffix, bytes = consumedBytes ++ suffix ∧ consumedBytes.length = consumed ∧
        OidSpec.AcceptedTail value consumedBytes := by
  rw [scanTail_fields _ _ _ _ _ bounded]
  constructor
  · rintro ⟨leading, last, rest, heq, hleading, hlast, hvalue, hfit, hconsumed⟩
    exact ⟨leading ++ [last], rest, heq, by simp [hconsumed],
      leading, last, rfl, hleading, hlast, hvalue, hfit⟩
  · rintro ⟨consumedBytes, suffix, heq, hlen, leading, last, rfl, hleading, hlast, hvalue, hfit⟩
    exact ⟨leading, last, suffix, heq, hleading, hlast, hvalue, hfit, by simpa using hlen.symm⟩


/-- Observable result and next state for a decoder step. -/
def nextAgrees (self : arcs.Arcs)
    (out : core.result.Result (Option U32) error.Error × arcs.Arcs) : Prop :=
  out.2.bytes = self.bytes ∧
    match self.cursor with
    | none =>
      match self.bytes.val with
      | [] => out.1 = .Err .Empty ∧ out.2.cursor = none
      | b :: _ => rootAgrees true b.val out.1 ∧
          out.2.cursor = if b.val < 120 then some 0#usize else none
    | some offset =>
      if offset.val = 0 then
        match self.bytes.val with
        | [] => False
        | b :: _ => rootAgrees false b.val out.1 ∧
            out.2.cursor = if b.val < 120 then some 1#usize else some 0#usize
      else
        ∃ cursor, out.2.cursor = some cursor ∧
          tailAgrees offset.val (out.1, cursor)
            (scanTail ((self.bytes.val.drop offset.val).map UScalar.val) 0 0)

/-- Exact step semantics, including the extracted failure for an inconsistent raw state. -/
theorem try_next (self : arcs.Arcs) :
    if self.cursor = some 0#usize ∧ self.bytes.val = [] then
      arcs.Arcs.try_next self = .fail .arrayOutOfBounds
    else ∃ out, arcs.Arcs.try_next self = .ok out ∧ nextAgrees self out := by
  rcases self with ⟨s, cursor⟩
  cases cursor with
  | none =>
    cases hs : s.val with
    | nil =>
      simp only [reduceCtorEq, false_and, ite_false]
      exact ⟨_, try_next_empty s hs, by simp [nextAgrees, hs]⟩
    | cons b bs =>
      have hb : s.val[0]? = some b := by simp [hs]
      obtain ⟨out, hout, hroot, hbytes, hcursor⟩ :=
        result_success (try_next_root_first s b hb)
      simp only [reduceCtorEq, false_and, ite_false]
      exact ⟨out, hout, by simpa [nextAgrees, hs] using ⟨hbytes, hroot, hcursor⟩⟩
  | some offset =>
    by_cases ho : offset.val = 0
    · have hz : offset = 0#usize := UScalar.eq_of_val_eq ho
      subst offset
      cases hs : s.val with
      | nil => simpa [hs] using try_next_root_second_empty s hs
      | cons b bs =>
        have hb : s.val[0]? = some b := by simp [hs]
        obtain ⟨out, hout, hroot, hbytes, hcursor⟩ :=
          result_success (try_next_root_second s b hb)
        simp only [List.cons_ne_nil, and_false, ite_false]
        exact ⟨out, hout, by
          simpa [nextAgrees, hs, show (0#usize : Usize).val = 0 by rfl]
            using ⟨hbytes, hroot, hcursor⟩⟩
    · have hn : offset ≠ 0#usize := fun hz => ho (hz ▸ rfl)
      obtain ⟨out, hout, hbytes, htail⟩ := try_next_tail s offset ho
      simp only [Option.some.injEq, hn, false_and, ite_false]
      refine ⟨out, hout, hbytes, ?_⟩
      simpa [ho] using htail


/-- The nonminimal tail bytes 0x80 0x00 decode as zero and consume two octets. -/
theorem try_next_nonminimal_zero (s : Slice U8) (offset : Usize) (hoffset : offset.val ≠ 0)
    (rest : List U8) (hbytes : s.val.drop offset.val = 128#u8 :: 0#u8 :: rest) :
    ∃ cursor, arcs.Arcs.try_next ⟨s, some offset⟩ =
      .ok (.Ok (some 0#u32), ⟨s, some cursor⟩) ∧ cursor.val = offset.val + 2 := by
  obtain ⟨⟨r, ⟨bytes, next⟩⟩, hcall, hsame, cursor, hcursor, htail⟩ :=
    try_next_tail s offset hoffset
  change bytes = s at hsame
  change next = some cursor at hcursor
  subst bytes next
  have hscan : scanTail ((s.val.drop offset.val).map UScalar.val) 0 0 = .item 0 2 := by
    rw [hbytes]
    rfl
  rw [hscan] at htail
  obtain ⟨⟨arc, hr, hzero⟩, hpos⟩ := htail
  have haz : arc = 0#u32 := UScalar.eq_of_val_eq hzero
  change r = .Ok (some arc) at hr
  subst r arc
  exact ⟨cursor, hcall, hpos⟩


/-- The extracted tail decoder returns an arc exactly for a release-accepted prefix. -/
theorem try_next_tail_item_iff (s : Slice U8) (offset : Usize) (hoffset : offset.val ≠ 0)
    (value consumed : Nat) :
    (∃ arc cursor, arcs.Arcs.try_next ⟨s, some offset⟩ =
      .ok (.Ok (some arc), ⟨s, some cursor⟩) ∧ arc.val = value ∧
      cursor.val = offset.val + consumed) ↔
    ∃ consumedBytes suffix, (s.val.drop offset.val).map UScalar.val = consumedBytes ++ suffix ∧
      consumedBytes.length = consumed ∧ OidSpec.AcceptedTail value consumedBytes := by
  have hbounded : ∀ b ∈ (s.val.drop offset.val).map UScalar.val, b < 256 := by
    intro b hb
    obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hb
    scalar_tac
  rw [← scanTail_item_iff _ _ _ hbounded]
  obtain ⟨⟨r, ⟨bytes, next⟩⟩, hcall, hsame, cursor, hcursor, htail⟩ :=
    try_next_tail s offset hoffset
  change bytes = s at hsame
  change next = some cursor at hcursor
  subst bytes next
  constructor
  · rintro ⟨arc, cursor', hcall', hvalue, hpos⟩
    have heq := Result.ok_injective (hcall.symm.trans hcall')
    have hr : r = .Ok (some arc) := congrArg Prod.fst heq
    have hc : cursor = cursor' :=
      Option.some.inj (congrArg (fun x => x.2.cursor) heq)
    subst r cursor'
    cases hscan : scanTail ((s.val.drop offset.val).map UScalar.val) 0 0
    all_goals rw [hscan] at htail
    all_goals simp [tailAgrees] at htail
    exact congrArg₂ TailResult.item (by omega) (by omega)
  · intro hscan
    rw [hscan] at htail
    obtain ⟨⟨arc, hr, hvalue⟩, hpos⟩ := htail
    change r = .Ok (some arc) at hr
    subst r
    exact ⟨arc, cursor, hcall, hvalue, hpos⟩

/-- Public iterator step returns the decoded option, and malformed bytes raise an outer panic. -/
theorem arcs_next (self : arcs.Arcs) :
    if self.cursor = some 0#usize ∧ self.bytes.val = [] then
      arcs.Arcs.Insts.CoreIterTraitsIteratorIteratorU32.next self = .fail .arrayOutOfBounds
    else
      ∃ out, arcs.Arcs.try_next self = .ok out ∧ nextAgrees self out ∧
        arcs.Arcs.Insts.CoreIterTraitsIteratorIteratorU32.next self =
          match out.1 with
          | .Ok value => .ok (value, out.2)
          | .Err _ => .fail .panic := by
  have h := try_next self
  unfold arcs.Arcs.Insts.CoreIterTraitsIteratorIteratorU32.next
  split <;> rename_i hstate
  · rw [ite_eq_left hstate] at h
    simp only [h, bind_fail]
  · simp only [hstate, ite_false] at h
    obtain ⟨⟨r, next⟩, hcall, hagree⟩ := h
    refine ⟨_, hcall, hagree, ?_⟩
    cases r <;> simp [hcall]

end OidProofs
