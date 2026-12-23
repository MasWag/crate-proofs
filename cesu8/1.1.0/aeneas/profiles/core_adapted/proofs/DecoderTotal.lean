import GrammarProofs

open Aeneas Aeneas.Std Result
open Cesu8.IndexedSpec

namespace Cesu8.Indexed

open cesu8 (CONT_MASK TAG_CONT_U8 dec_surrogates)
open ControlFlow (done cont)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

private abbrev DecodeVec := alloc.vec.Vec Aeneas.Std.U8
private abbrev DecodeStep := ControlFlow (DecodeVec × Usize) (Bool × DecodeVec)

/- The definitions below share repeated branches of the generated body. The
   equation `decode_factored_eq` checks the factoring for every machine state. -/
private def reject (decoded : DecodeVec) : Result DecodeStep :=
  ok (done (false, decoded))

private def readNext (bytes : Slice Aeneas.Std.U8) (decoded : DecodeVec) (index : Usize)
    (next : Aeneas.Std.U8 → Usize → Result DecodeStep) : Result DecodeStep := do
  if index = bytes.len then reject decoded
  else
    let byte ← bytes.index_usize index
    let index' ← index + 1#usize
    next byte index'

private def emit (output : List Aeneas.Std.U8) (decoded : DecodeVec) (index : Usize) :
    Result DecodeStep := do
  match output with
  | [] => ok (ControlFlow.cont (decoded, index))
  | b :: tail =>
    let decoded' ← decoded.push b
    emit tail decoded' index

private def emitPair (decoded : DecodeVec) (byte1 byte2 byte4 byte5 : Aeneas.Std.U8)
    (index6 : Usize) : Result DecodeStep := do
  let s ← dec_surrogates byte1 byte2 byte4 byte5
  let a ← s.index_usize 0#usize
  let decoded1 ← decoded.push a
  let b ← s.index_usize 1#usize
  let decoded2 ← decoded1.push b
  let c ← s.index_usize 2#usize
  let decoded3 ← decoded2.push c
  let d ← s.index_usize 3#usize
  let decoded4 ← decoded3.push d
  ok (ControlFlow.cont (decoded4, index6))

private def finishPair (bytes : Slice Aeneas.Std.U8) (decoded : DecodeVec)
    (second third : Aeneas.Std.U8) (index3 : Usize) : Result DecodeStep := do
  if 160#u8 ≤ second then
    if second ≤ 175#u8 then
      readNext bytes decoded index3 fun fourth index4 => do
        if fourth != 237#u8 then reject decoded
        else
          readNext bytes decoded index4 fun fifth index5 => do
            let mask ← lift (~~~ CONT_MASK)
            let tagged ← lift (fifth &&& mask)
            if tagged = TAG_CONT_U8 then
              if fifth < 176#u8 then reject decoded
              else if 191#u8 < fifth then reject decoded
              else
                readNext bytes decoded index5 fun sixth index6 => do
                  let mask ← lift (~~~ CONT_MASK)
                  let tagged ← lift (sixth &&& mask)
                  if tagged = TAG_CONT_U8 then
                    emitPair decoded second third fifth sixth index6
                  else reject decoded
            else reject decoded
    else reject decoded
  else reject decoded

private def finishThree (bytes : Slice Aeneas.Std.U8) (decoded : DecodeVec)
    (first second third : Aeneas.Std.U8) (index3 : Usize) : Result DecodeStep := do
  match first with
  | 224#uscalar =>
    if 160#u8 ≤ second then
      if second ≤ 191#u8 then emit [first, second, third] decoded index3
      else reject decoded
    else reject decoded
  | 237#uscalar =>
    if 128#u8 ≤ second then
      if second ≤ 159#u8 then emit [first, second, third] decoded index3
      else finishPair bytes decoded second third index3
    else finishPair bytes decoded second third index3
  | _ =>
    if 225#u8 ≤ first then
      if first ≤ 236#u8 then
        if 128#u8 ≤ second then
          if second ≤ 191#u8 then emit [first, second, third] decoded index3
          else reject decoded
        else reject decoded
      else
        if 238#u8 ≤ first then
          if first ≤ 239#u8 then
            if 128#u8 ≤ second then
              if second ≤ 191#u8 then emit [first, second, third] decoded index3
              else reject decoded
            else reject decoded
          else reject decoded
        else reject decoded
    else
      if 238#u8 ≤ first then
        if first ≤ 239#u8 then
          if 128#u8 ≤ second then
            if second ≤ 191#u8 then emit [first, second, third] decoded index3
            else reject decoded
          else reject decoded
        else reject decoded
      else reject decoded

private def decodeWide (bytes : Slice Aeneas.Std.U8) (decoded : DecodeVec)
    (first : Aeneas.Std.U8) (index1 : Usize) : Result DecodeStep := do
  let w ← cesu8.unicode.utf8_char_width first
  readNext bytes decoded index1 fun second index2 => do
    let mask ← lift (~~~ CONT_MASK)
    let tagged ← lift (second &&& mask)
    if tagged = TAG_CONT_U8 then
      match w.val with
      | 2 => emit [first, second] decoded index2
      | 3 =>
        readNext bytes decoded index2 fun third index3 => do
          let mask ← lift (~~~ CONT_MASK)
          let tagged ← lift (third &&& mask)
          if tagged = TAG_CONT_U8 then
            finishThree bytes decoded first second third index3
          else reject decoded
      | _ => reject decoded
    else reject decoded

private def decodeNul (bytes : Slice Aeneas.Std.U8) (decoded : DecodeVec)
    (index1 : Usize) : Result DecodeStep := do
  readNext bytes decoded index1 fun second index2 => do
    match second with
    | 128#uscalar => emit [0#u8] decoded index2
    | _ => reject decoded

private def decodeFactored (bytes : Slice Aeneas.Std.U8) (variant : cesu8.Variant)
    (decoded : DecodeVec) (index : Usize) : Result DecodeStep := do
  if index = bytes.len then ok (done (true, decoded))
  else
    let byte ← bytes.index_usize index
    let index1 ← index + 1#usize
    let isJava := decide (rustVariant variant = .java)
    if isJava then
      if byte = 0#u8 then reject decoded
      else if byte < 128#u8 then emit [byte] decoded index1
      else if byte = 192#u8 then decodeNul bytes decoded index1
      else decodeWide bytes decoded byte index1
    else
      if byte < 128#u8 then emit [byte] decoded index1
      else decodeWide bytes decoded byte index1

private theorem compareVariant (variant : cesu8.Variant) :
    cesu8.Variant.Insts.CoreCmpPartialEqVariant.eq variant .Java =
      ok (decide (rustVariant variant = .java)) := by
  cases variant <;>
    simp [cesu8.Variant.Insts.CoreCmpPartialEqVariant.eq, rustVariant,
      cesu8.Variant.read_discriminant]

private theorem decode_factored_eq (bytes : Slice Aeneas.Std.U8) (variant : cesu8.Variant)
    (decoded : DecodeVec) (index : Usize) :
    cesu8.decode_from_iter_loop.body bytes variant decoded index =
      decodeFactored bytes variant decoded index := by
  unfold cesu8.decode_from_iter_loop.body
  change (do
    if index = bytes.len then ok (done (true, decoded))
    else if index = bytes.len then ok (done (false, decoded))
    else
      let byte ← bytes.index_usize index
      let index1 ← index + 1#usize
      let b ← cesu8.Variant.Insts.CoreCmpPartialEqVariant.eq variant .Java
      if b then
        if byte = 0#u8 then ok (done (false, decoded))
        else if byte < 128#u8 then
          let out ← decoded.push byte
          ok (cont (out, index1))
        else if byte = 192#u8 then
          if b then decodeNul bytes decoded index1
          else decodeWide bytes decoded byte index1
        else decodeWide bytes decoded byte index1
      else
        if byte < 128#u8 then
          let out ← decoded.push byte
          ok (cont (out, index1))
        else if byte = 192#u8 then
          if b then decodeNul bytes decoded index1
          else decodeWide bytes decoded byte index1
        else decodeWide bytes decoded byte index1) = _
  unfold decodeFactored
  by_cases atEnd : index = bytes.len
  · simp only [ite_eq_left atEnd]
  simp only [ite_eq_right atEnd]
  congr 1
  funext byte
  congr 1
  funext index1
  cases variant
  · rw [compareVariant]
    have h : decide (rustVariant cesu8.Variant.Standard = .java) = false := by decide
    simp only [h, Aeneas.Std.bind_tc_ok, Bool.false_eq_true, ite_false, ite_self]
    rfl
  · rw [compareVariant]
    have h : decide (rustVariant cesu8.Variant.Java = .java) = true := by decide
    simp only [h, Aeneas.Std.bind_tc_ok, ite_true]
    rfl


private def rawBytes (bytes : Slice Aeneas.Std.U8) : List Nat :=
  bytes.val.map UScalar.val

/-- The bytes already read in this iteration form exactly the prefix between
the start and current cursors. -/
private structure ReadPrefix (bytes : Slice Aeneas.Std.U8) (start : Usize)
    (seen : List Nat) (current : Usize) : Prop where
  within : current.val ≤ bytes.val.length
  position : current.val = start.val + seen.length
  split : (rawBytes bytes).drop start.val = seen ++ (rawBytes bytes).drop current.val

private def stepPost (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start : Usize) : DecodeStep → Prop
  | done (true, out) => start.val = bytes.val.length ∧ out.val = acc.val
  | done (false, _) => True
  | ControlFlow.cont (out, j) => ∃ input rendered rest,
    CanonicalChunk (rustVariant variant) input rendered ∧
    (rawBytes bytes).drop start.val = input ++ rest ∧
    out.val.map UScalar.val = acc.val.map UScalar.val ++ rendered ∧
    j.val = start.val + input.length

private theorem reject_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start : Usize) :
    reject acc ⦃ r => stepPost variant bytes acc start r ⦄ :=
  (WP.spec_ok _).mpr True.intro

private theorem extend_prefix (bytes : Slice Aeneas.Std.U8) (start cur next : Usize)
    (seen : List Nat) (h : ReadPrefix bytes start seen cur)
    (pos : cur.val < bytes.val.length) (b : Aeneas.Std.U8)
    (read : b = bytes.val[cur.val]'pos) (advance : next.val = cur.val + 1) :
    ReadPrefix bytes start (seen ++ [b.val]) next := by
  have remain : cur.val < (rawBytes bytes).length := by simpa [rawBytes] using pos
  have head : (rawBytes bytes)[cur.val]'remain = b.val := by
    simp only [rawBytes, List.getElem_map, read]
  have rest := List.drop_eq_getElem_cons remain
  rw [head] at rest
  have current := h.position
  refine ⟨by omega, by simp only [List.length_append, List.length_singleton]; omega, ?_⟩
  rw [h.split, rest, advance, List.append_assoc, List.singleton_append]

private theorem readNext_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start cur : Usize) (seen : List Nat)
    (state : ReadPrefix bytes start seen cur)
    (next : Aeneas.Std.U8 → Usize → Result DecodeStep)
    (nextSound : ∀ b j, ReadPrefix bytes start (seen ++ [b.val]) j →
      next b j ⦃ r => stepPost variant bytes acc start r ⦄) :
    readNext bytes acc cur next ⦃ r => stepPost variant bytes acc start r ⦄ := by
  unfold readNext
  by_cases exhausted : cur = bytes.len
  · rw [ite_eq_left exhausted]
    exact reject_sound variant bytes acc start
  · rw [ite_eq_right exhausted]
    have bound := state.within
    have available : cur.val < bytes.val.length := by scalar_tac
    step as ⟨b, read⟩
    step as ⟨j, advance⟩
    exact nextSound b j (extend_prefix bytes start cur j seen state available b read advance)

private theorem emit_observes (output : List Aeneas.Std.U8) (acc : DecodeVec) (cur : Usize)
    (room : acc.val.length + output.length ≤ Usize.max) :
    emit output acc cur ⦃ r => ∃ out, r = ControlFlow.cont (out, cur) ∧ out.val = acc.val ++ output ⦄ := by
  induction output generalizing acc with
  | nil =>
    exact (WP.spec_ok _).mpr ⟨acc, rfl, by simp⟩
  | cons b tail ih =>
    simp only [emit]
    have hpush : acc.val.length + 1 ≤ Usize.max := by
      simp only [List.length_cons] at room
      omega
    step as ⟨acc', appended⟩
    apply WP.spec_mono (ih acc' (by
      simp only [appended, List.length_append, List.length_nil, List.length_cons] at *
      omega))
    intro _ ⟨out, result, bytes⟩
    exact ⟨out, result, by rw [bytes, appended, List.append_assoc]; rfl⟩

private theorem chunk_length_le {variant : Variant} {input output : List Nat}
    (token : CanonicalChunk variant input output) : output.length ≤ input.length := by
  cases token <;> simp [utf8Four]

private theorem emit_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start cur : Usize) (seen : List Nat) (output : List Aeneas.Std.U8)
    (state : ReadPrefix bytes start seen cur)
    (capacity : acc.val.length + (bytes.val.length - start.val) ≤ Usize.max)
    (token : CanonicalChunk (rustVariant variant) seen (output.map UScalar.val)) :
    emit output acc cur ⦃ r => stepPost variant bytes acc start r ⦄ := by
  have size : output.length ≤ seen.length := by simpa using chunk_length_le token
  have whereNow := state.position
  have within := state.within
  apply WP.spec_mono (emit_observes output acc cur (by omega))
  intro r ⟨out, result, contents⟩
  subst r
  exact ⟨seen, output.map UScalar.val, (rawBytes bytes).drop cur.val, token, state.split,
    by rw [contents, List.map_append], whereNow⟩


private theorem taggedContinuation (b : Aeneas.Std.U8)
    (tag : b &&& ~~~cesu8.CONT_MASK = cesu8.TAG_CONT_U8) :
    128 ≤ b.val ∧ b.val ≤ 191 := by
  have test : ∀ n : Fin 256, U8.ofNatCore n.val n.isLt &&& ~~~cesu8.CONT_MASK =
      cesu8.TAG_CONT_U8 → 128 ≤ n.val ∧ n.val ≤ 191 := by
    simp only [cesu8.CONT_MASK, cesu8.TAG_CONT_U8]
    decide +revert
  have eq : U8.ofNatCore b.val (by scalar_tac) = b := by scalar_tac
  exact test ⟨b.val, by scalar_tac⟩ (by rwa [eq])

private theorem emitPair_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start cur : Usize) (second third fifth sixth : Aeneas.Std.U8)
    (state : ReadPrefix bytes start [237, second.val, third.val, 237, fifth.val, sixth.val] cur)
    (capacity : acc.val.length + (bytes.val.length - start.val) ≤ Usize.max)
    (secondRange : 160 ≤ second.val ∧ second.val ≤ 175)
    (thirdRange : 128 ≤ third.val ∧ third.val ≤ 191)
    (fifthRange : 176 ≤ fifth.val ∧ fifth.val ≤ 191)
    (sixthRange : 128 ≤ sixth.val ∧ sixth.val ≤ 191) :
    emitPair acc second third fifth sixth cur ⦃ r => stepPost variant bytes acc start r ⦄ := by
  unfold emitPair
  have cursor := state.position
  simp only [List.length_cons, List.length_nil] at cursor
  have within := state.within
  have room : acc.val.length + 4 ≤ Usize.max := by omega
  step with dec_surrogates_spec second third fifth sixth secondRange.1 secondRange.2
    thirdRange.1 thirdRange.2 fifthRange.1 fifthRange.2 sixthRange.1 sixthRange.2
      as ⟨surrogateBytes, rendered⟩
  step as ⟨out0, out0Eq⟩
  step as ⟨acc1, acc1Eq⟩
  step as ⟨out1, out1Eq⟩
  have bound2 : acc1.val.length + 1 ≤ Usize.max := by
    simp only [acc1Eq, List.length_append, List.length_singleton]
    omega
  step as ⟨acc2, acc2Eq⟩
  step as ⟨out2, out2Eq⟩
  have bound3 : acc2.val.length + 1 ≤ Usize.max := by
    simp only [acc2Eq, acc1Eq, List.length_append, List.length_singleton]
    omega
  step as ⟨acc3, acc3Eq⟩
  step as ⟨out3, out3Eq⟩
  have bound4 : acc3.val.length + 1 ≤ Usize.max := by
    simp only [acc3Eq, acc2Eq, acc1Eq, List.length_append, List.length_singleton]
    omega
  step as ⟨acc4, acc4Eq⟩
  have allBytes : [out0, out1, out2, out3] = surrogateBytes.val := by
    apply List.ext_getElem
    · simp
    · intro n hn _
      simp only [List.length_cons, List.length_nil] at hn
      have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> assumption
  have appended : acc4.val = acc.val ++ [out0, out1, out2, out3] := by
    simp [acc4Eq, acc3Eq, acc2Eq, acc1Eq, List.append_assoc]
  refine ⟨_, _, _, CanonicalChunk.pair _ _ _ _ secondRange thirdRange fifthRange sixthRange,
    state.split, ?_, state.position⟩
  rw [appended, allBytes, List.map_append, rendered]

private theorem finishPair_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start cur : Usize) (second third : Aeneas.Std.U8)
    (state : ReadPrefix bytes start [237, second.val, third.val] cur)
    (capacity : acc.val.length + (bytes.val.length - start.val) ≤ Usize.max)
    (thirdRange : 128 ≤ third.val ∧ third.val ≤ 191) :
    finishPair bytes acc second third cur ⦃ r => stepPost variant bytes acc start r ⦄ := by
  unfold finishPair
  by_cases secondLo : 160#u8 ≤ second
  · rw [ite_eq_left secondLo]
    by_cases secondHi : second ≤ 175#u8
    · rw [ite_eq_left secondHi]
      apply readNext_sound variant bytes acc start cur _ state
      intro fourth index4 atFour
      by_cases fourthEq : fourth = 237#u8
      · subst fourth
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        apply readNext_sound variant bytes acc start index4 _ atFour
        intro fifth index5 atFive
        simp only [lift, bind_ok]
        by_cases fifthTag : fifth &&& ~~~CONT_MASK = TAG_CONT_U8
        · rw [ite_eq_left fifthTag]
          by_cases fifthLo : fifth < 176#u8
          · rw [ite_eq_left fifthLo]
            exact reject_sound variant bytes acc start
          rw [ite_eq_right fifthLo]
          by_cases fifthHi : 191#u8 < fifth
          · rw [ite_eq_left fifthHi]
            exact reject_sound variant bytes acc start
          rw [ite_eq_right fifthHi]
          apply readNext_sound variant bytes acc start index5 _ atFive
          intro sixth index6 atSix
          by_cases sixthTag : sixth &&& ~~~CONT_MASK = TAG_CONT_U8
          · rw [ite_eq_left sixthTag]
            exact emitPair_sound variant bytes acc start index6 second third fifth sixth atSix
              capacity ⟨by scalar_tac, by scalar_tac⟩ thirdRange
              ⟨by scalar_tac, by scalar_tac⟩ (taggedContinuation _ sixthTag)
          · rw [ite_eq_right sixthTag]
            exact reject_sound variant bytes acc start
        · rw [ite_eq_right fifthTag]
          exact reject_sound variant bytes acc start
      · have mismatch : (fourth != 237#u8) = true := by simpa using fourthEq
        rw [ite_eq_left mismatch]
        exact reject_sound variant bytes acc start
    · rw [ite_eq_right secondHi]
      exact reject_sound variant bytes acc start
  · rw [ite_eq_right secondLo]
    exact reject_sound variant bytes acc start


private theorem finishThree_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start cur : Usize) (first second third : Aeneas.Std.U8)
    (state : ReadPrefix bytes start [first.val, second.val, third.val] cur)
    (capacity : acc.val.length + (bytes.val.length - start.val) ≤ Usize.max)
    (secondRange : 128 ≤ second.val ∧ second.val ≤ 191)
    (thirdRange : 128 ≤ third.val ∧ third.val ≤ 191) :
    finishThree bytes acc first second third cur ⦃ r => stepPost variant bytes acc start r ⦄ := by
  have copySound (lead :
      (first.val = 224 ∧ 160 ≤ second.val) ∨ (225 ≤ first.val ∧ first.val ≤ 236) ∨
      (first.val = 237 ∧ second.val ≤ 159) ∨ (238 ≤ first.val ∧ first.val ≤ 239)) :
      emit [first, second, third] acc cur ⦃ r => stepPost variant bytes acc start r ⦄ :=
    emit_sound variant bytes acc start cur _ _ state capacity
      (CanonicalChunk.three _ _ _ secondRange thirdRange lead)
  have secondLo : 128#u8 ≤ second := by scalar_tac
  have secondHi : second ≤ 191#u8 := by scalar_tac
  unfold finishThree
  split
  · by_cases startOk : 160#u8 ≤ second
    · simp only [ite_eq_left startOk, ite_eq_left secondHi]
      exact copySound (Or.inl ⟨rfl, by scalar_tac⟩)
    · rw [ite_eq_right startOk]
      exact reject_sound variant bytes acc start
  · simp only [ite_eq_left secondLo]
    by_cases startOk : second ≤ 159#u8
    · rw [ite_eq_left startOk]
      exact copySound (Or.inr (Or.inr (Or.inl ⟨rfl, by scalar_tac⟩)))
    · rw [ite_eq_right startOk]
      exact finishPair_sound variant bytes acc start cur second third state capacity thirdRange
  · simp only [ite_eq_left secondLo, ite_eq_left secondHi]
    have highSound :
        (if 238#u8 ≤ first then
          if first ≤ 239#u8 then emit [first, second, third] acc cur else reject acc
          else reject acc) ⦃ r => stepPost variant bytes acc start r ⦄ := by
      by_cases firstLo : 238#u8 ≤ first
      · rw [ite_eq_left firstLo]
        by_cases firstHi : first ≤ 239#u8
        · rw [ite_eq_left firstHi]
          exact copySound (Or.inr (Or.inr (Or.inr ⟨by scalar_tac, by scalar_tac⟩)))
        · rw [ite_eq_right firstHi]
          exact reject_sound variant bytes acc start
      · rw [ite_eq_right firstLo]
        exact reject_sound variant bytes acc start
    by_cases firstLo : 225#u8 ≤ first
    · rw [ite_eq_left firstLo]
      by_cases firstHi : first ≤ 236#u8
      · rw [ite_eq_left firstHi]
        exact copySound (Or.inr (Or.inl ⟨by scalar_tac, by scalar_tac⟩))
      · rw [ite_eq_right firstHi]
        exact highSound
    · rw [ite_eq_right firstLo]
      exact highSound

private theorem twoWidth (first : Nat) (w : width first = 2) :
    194 ≤ first ∧ first ≤ 223 := by
  unfold width at w
  split at w <;> try contradiction
  split at w
  · assumption
  · split at w <;> try contradiction
    split at w <;> contradiction

private theorem decodeWide_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start cur : Usize) (first : Aeneas.Std.U8)
    (state : ReadPrefix bytes start [first.val] cur)
    (capacity : acc.val.length + (bytes.val.length - start.val) ≤ Usize.max) :
    decodeWide bytes acc first cur ⦃ r => stepPost variant bytes acc start r ⦄ := by
  unfold decodeWide
  step with width_spec as ⟨w, wEq⟩
  apply readNext_sound variant bytes acc start cur _ state
  intro second index2 atTwo
  simp only [lift, bind_ok]
  by_cases secondTag : second &&& ~~~CONT_MASK = TAG_CONT_U8
  · rw [ite_eq_left secondTag]
    have secondRange := taggedContinuation second secondTag
    split
    · have widthTwo : width first.val = 2 := by rename_i h; omega
      exact emit_sound variant bytes acc start index2 _ _ atTwo capacity
        (CanonicalChunk.two _ _ (twoWidth _ widthTwo) secondRange)
    · apply readNext_sound variant bytes acc start index2 _ atTwo
      intro third index3 atThree
      by_cases thirdTag : third &&& ~~~CONT_MASK = TAG_CONT_U8
      · rw [ite_eq_left thirdTag]
        exact finishThree_sound variant bytes acc start index3 first second third atThree
          capacity secondRange (taggedContinuation third thirdTag)
      · rw [ite_eq_right thirdTag]
        exact reject_sound variant bytes acc start
    · exact reject_sound variant bytes acc start
  · rw [ite_eq_right secondTag]
    exact reject_sound variant bytes acc start


private theorem decodeNul_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start cur : Usize)
    (state : ReadPrefix bytes start [192] cur)
    (capacity : acc.val.length + (bytes.val.length - start.val) ≤ Usize.max)
    (isJava : rustVariant variant = .java) :
    decodeNul bytes acc cur ⦃ r => stepPost variant bytes acc start r ⦄ := by
  unfold decodeNul
  apply readNext_sound variant bytes acc start cur _ state
  intro second next atTwo
  split
  · exact emit_sound variant bytes acc start next _ _ atTwo capacity
      (CanonicalChunk.javaNul isJava)
  · exact reject_sound variant bytes acc start

private theorem decodeFactored_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start : Usize)
    (within : start.val ≤ bytes.val.length)
    (capacity : acc.val.length + (bytes.val.length - start.val) ≤ Usize.max) :
    decodeFactored bytes variant acc start ⦃ r => stepPost variant bytes acc start r ⦄ := by
  unfold decodeFactored
  by_cases exhausted : start = bytes.len
  · rw [ite_eq_left exhausted]
    exact (WP.spec_ok _).mpr ⟨by scalar_tac, rfl⟩
  · rw [ite_eq_right exhausted]
    have available : start.val < bytes.val.length := by scalar_tac
    step as ⟨first, read⟩
    step as ⟨next, index⟩
    have atStart : ReadPrefix bytes start [] start := ⟨within, by simp, by simp⟩
    have atOne : ReadPrefix bytes start [first.val] next :=
      extend_prefix bytes start start next [] atStart available first read index
    have copySound (ascii : first < 128#u8) (permitted : rustVariant variant = .java →
        first.val ≠ 0) :
        emit [first] acc next ⦃ r => stepPost variant bytes acc start r ⦄ :=
      emit_sound variant bytes acc start next _ _ atOne capacity
        (CanonicalChunk.ascii _ (by scalar_tac) permitted)
    by_cases isJava : rustVariant variant = .java
    · simp only [isJava, decide_true, ite_true]
      by_cases isZero : first = 0#u8
      · rw [ite_eq_left isZero]
        exact reject_sound variant bytes acc start
      rw [ite_eq_right isZero]
      by_cases ascii : first < 128#u8
      · rw [ite_eq_left ascii]
        exact copySound ascii (by intro _; scalar_tac)
      rw [ite_eq_right ascii]
      by_cases nullLead : first = 192#u8
      · rw [ite_eq_left nullLead]
        have nulState : ReadPrefix bytes start [192] next := by rw [nullLead] at atOne; exact atOne
        exact decodeNul_sound variant bytes acc start next nulState capacity isJava
      · rw [ite_eq_right nullLead]
        exact decodeWide_sound variant bytes acc start next first atOne capacity
    · simp only [isJava, decide_false, Bool.false_eq_true, ite_false]
      by_cases ascii : first < 128#u8
      · rw [ite_eq_left ascii]
        exact copySound ascii (fun h => (isJava h).elim)
      · rw [ite_eq_right ascii]
        exact decodeWide_sound variant bytes acc start next first atOne capacity

private theorem decoder_body_sound (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (acc : DecodeVec) (start : Usize)
    (within : start.val ≤ bytes.val.length)
    (capacity : acc.val.length + (bytes.val.length - start.val) ≤ Usize.max) :
    cesu8.decode_from_iter_loop.body bytes variant acc start ⦃ r =>
      stepPost variant bytes acc start r ⦄ := by
  rw [decode_factored_eq]
  exact decodeFactored_sound variant bytes acc start within capacity

private theorem append_token {variant : Variant} {seen rendered input output : List Nat}
    (donePrefix : CanonicalDecode variant seen rendered)
    (token : CanonicalChunk variant input output) :
    CanonicalDecode variant (seen ++ input) (rendered ++ output) := by
  induction donePrefix with
  | nil => simpa using CanonicalDecode.cons token CanonicalDecode.nil
  | cons head _ ih => simpa [List.append_assoc] using CanonicalDecode.cons head ih

private theorem canonical_loop_sound
    (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (initial : alloc.vec.Vec Aeneas.Std.U8)
    (capacity : initial.val.length + bytes.val.length ≤ Usize.max) :
    cesu8.decode_from_iter initial bytes variant ⦃ result =>
      result.1 = true → ∃ rendered,
        CanonicalDecode (rustVariant variant) (bytes.val.map UScalar.val) rendered ∧
        result.2.val.map UScalar.val = initial.val.map UScalar.val ++ rendered ⦄ := by
  unfold cesu8.decode_from_iter cesu8.decode_from_iter_loop
  apply loop.spec_decr_nat (measure := fun state => bytes.val.length - state.2.val)
    (inv := fun (acc, idx) => ∃ rendered : List Nat,
      idx.val ≤ bytes.val.length ∧
      acc.val.length + (bytes.val.length - idx.val) ≤ Usize.max ∧
      CanonicalDecode (rustVariant variant) ((bytes.val.map UScalar.val).take idx.val) rendered ∧
      acc.val.map UScalar.val = initial.val.map UScalar.val ++ rendered)
  · rintro ⟨acc, idx⟩ ⟨rendered, within, room, consumed, contents⟩
    dsimp only at *
    apply WP.spec_mono (decoder_body_sound variant bytes acc idx within room)
    intro result h
    cases result with
    | done answer =>
      rcases answer with ⟨status, out⟩
      cases status
      · simp
      · rcases h with ⟨atEnd, equal⟩
        intro _
        refine ⟨rendered, ?_, by rw [equal, contents]⟩
        have complete : (bytes.val.map UScalar.val).take idx.val = bytes.val.map UScalar.val :=
          List.take_of_length_le (by simp [atEnd])
        rw [complete] at consumed
        exact consumed
    | cont progress =>
      rcases progress with ⟨out, next⟩
      rcases h with ⟨tokenBytes, tokenText, rest, token, split, added, advance⟩
      have pos : 0 < tokenBytes.length := by cases token <;> simp
      have size : tokenText.length ≤ tokenBytes.length := by cases token <;> simp [utf8Four]
      unfold rawBytes at split
      have available := congrArg List.length split
      simp only [List.length_drop, List.length_map, List.length_append] at available
      have outLength := congrArg List.length added
      simp only [List.length_map, List.length_append] at outLength
      have nextWithin : next.val ≤ bytes.val.length := by omega
      have nextRoom : out.val.length + (bytes.val.length - next.val) ≤ Usize.max := by omega
      refine ⟨⟨rendered ++ tokenText, nextWithin, nextRoom, ?_, ?_⟩, by dsimp only; omega⟩
      · rw [advance, List.take_add, split, List.take_append_length]
        exact append_token consumed token
      · rw [added, contents, List.append_assoc]
  · exact ⟨[], by simp, by simpa using capacity, by simpa using CanonicalDecode.nil, by simp⟩

theorem decode_arbitrary_spec
    (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (initial : alloc.vec.Vec Aeneas.Std.U8)
    (capacity : initial.val.length + bytes.val.length ≤ Usize.max) :
    ∃ accepted out, cesu8.decode_from_iter initial bytes variant = ok (accepted, out) ∧
      fallbackResult (rustVariant variant) (bytes.val.map UScalar.val)
        (initial.val.map UScalar.val) (out.val.map UScalar.val) accepted := by
  have h := canonical_loop_sound variant bytes initial capacity
  generalize actual : cesu8.decode_from_iter initial bytes variant = result at h
  cases result using Result.cases with
  | ret answer =>
    rcases answer with ⟨accepted, out⟩
    rw [WP.spec_ok] at h
    refine ⟨accepted, out, rfl, ?_⟩
    cases accepted
    · simp only [fallbackResult, Bool.false_eq_true, ite_false]
      intro rendered canonical
      obtain ⟨good, successful, _⟩ :=
        decode_canonical_input_spec variant bytes initial rendered canonical capacity
      rw [successful] at actual
      simp [Result.ok.injEq] at actual
    · exact h rfl
  | vis effect k => simp only [WP.spec_vis] at h
  | div => simp only [WP.spec_div] at h

theorem decode_arbitrary_text_spec
    (variant : cesu8.Variant) (bytes : Slice Aeneas.Std.U8)
    (initial : alloc.vec.Vec Aeneas.Std.U8)
    (capacity : initial.val.length + bytes.val.length ≤ Usize.max) :
    ∃ accepted out, cesu8.decode_from_iter initial bytes variant = ok (accepted, out) ∧
      fallbackTextResult (rustVariant variant) (bytes.val.map UScalar.val)
        (initial.val.map UScalar.val) (out.val.map UScalar.val) accepted := by
  obtain ⟨accepted, out, run, behavior⟩ := decode_arbitrary_spec variant bytes initial capacity
  exact ⟨accepted, out, run, (fallbackResult_iff_text _ _ _ _ _).mp behavior⟩

end Cesu8.Indexed
