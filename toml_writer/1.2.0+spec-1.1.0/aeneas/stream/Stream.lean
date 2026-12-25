import Proofs.ShortEscape

open Aeneas Aeneas.Std toml_writer WriterSpec WriterStringProof
namespace WriterStream

def bytes (s : String) : List Nat := s.toByteArray.data.toList.map UInt8.toNat

@[simp] theorem length_bytes (s : String) : (bytes s).length = s.utf8ByteSize := by
  simp [bytes]

/-- The representation bound is the only size condition on the source. -/
def source (s : String) (bound : s.utf8ByteSize ≤ Usize.max) : Str :=
  Slice.from (s.toByteArray.data.toList.map fun b => (⟨b.toNat, by
    simp only [UScalarTy.U8_numBits_eq, Nat.reducePow]
    exact b.toNat_lt_size⟩ : U8)) (by simpa using bound)

@[simp] theorem source_bytes (s : String) (h) :
    (show Slice U8 from source s h).val.map UScalar.val = bytes s := by
  simp only [source, Slice.from_val, List.map_map, bytes]
  rfl

theorem new_key (s : String) (h) :
    ∃ m, string.TomlKeyBuilder.new (source s h) = .ok ⟨source s h, m⟩ ∧
      (⟨m.unquoted, m.single_quotes, m.double_quotes, m.escape_codes, m.escape⟩ : KeyInfo)
        = keyInfo (bytes s) := by
  obtain ⟨m, hm, he⟩ := key_calculate_bytes (source s h)
  refine ⟨m, ?_, he.trans (congrArg keyInfo (source_bytes s h))⟩
  have hc : string.KeyMetrics.calculate (source s h) = .ok m := by
    exact (bind_ok (α := Slice U8) (source s h) _).trans hm
  simp [string.TomlKeyBuilder.new, hc]

theorem new_value (s : String) (h) :
    ∃ m, string.TomlStringBuilder.new (source s h) = .ok ⟨source s h, m⟩ ∧
      (⟨m.subset, m.max_seq_single_quotes.val, m.max_seq_double_quotes.val,
        m.escape_codes, m.escape, m.newline⟩ : ValueInfo) = valueInfo (bytes s) := by
  obtain ⟨m, hm, he⟩ := value_calculate_bytes (source s h)
  refine ⟨m, ?_, he.trans (congrArg valueInfo (source_bytes s h))⟩
  have hc : string.ValueMetrics.calculate (source s h) = .ok m := by
    exact (bind_ok (α := Slice U8) (source s h) _).trans hm
  simp [string.TomlStringBuilder.new, hc]

abbrev Cut (s : String) (i : Nat) := String.Pos.Raw.IsValid s ⟨i⟩

private theorem ascii_cuts (s : String) (i : Nat) (hi : i < s.utf8ByteSize)
    (hb : (bytes s)[i]'(by simpa) < 128) : Cut s i ∧ Cut s (i + 1) := by
  let off : String.Pos.Raw := ⟨i⟩
  have lt : off < s.rawEndPos := by simpa [String.Pos.Raw.lt_iff, off]
  have hn : (s.getUTF8Byte off lt).toNat < 128 := by
    simpa [bytes, off, String.getUTF8Byte, ByteArray.getElem_eq_getElem_data] using hb
  have band : ∀ b : UInt8, b.toNat < 128 → b &&& 0x80 = 0 := by
    intro b h
    have hb : ∀ n : Fin 128, n.val &&& 128 = 0 := by decide +kernel
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_and]
    exact hb ⟨_, h⟩
  have hv : off.IsValid s := String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr
    (.inr ⟨lt, .inl (band _ hn)⟩)
  let pos : s.Pos := ⟨off, hv⟩
  have he : pos ≠ s.endPos := by
    intro eq
    have := congrArg (fun p : s.Pos => p.offset.byteIdx) eq
    simp [pos, off] at this
    omega
  have hbyte : pos.byte he &&& 0x80 = 0 := by
    apply band
    simpa [String.Pos.byte, String.Slice.Pos.byte, String.Slice.getUTF8Byte,
      String.Pos.toSlice, String.getUTF8Byte, pos] using hn
  have hs : (pos.get he).utf8Size = 1 := by
    rw [← String.Pos.utf8ByteSize_byte]
    simp [UInt8.utf8ByteSize, hbyte]
  have hnxt : (pos.next he).offset = ⟨i + 1⟩ := by
    ext
    rw [String.Pos.byteIdx_offset_next, hs]
  refine ⟨hv, ?_⟩
  unfold Cut
  rw [← hnxt]
  exact (pos.next he).isValid

private theorem nonplain_ascii (b run : Nat) (ml : Bool)
    (h : escapeByte b run ml ≠ .plain) : b < 128 := by
  by_contra hn
  have a : b ≠ 34 := by omega
  have c : b ≠ 8 := by omega
  have d : b ≠ 9 := by omega
  have e : b ≠ 10 := by omega
  have f : b ≠ 12 := by omega
  have g : b ≠ 13 := by omega
  have i : b ≠ 92 := by omega
  have j : ¬b ≤ 31 := by omega
  have k : b ≠ 127 := by omega
  simp [escapeByte, a, c, d, e, f, g, i, j, k] at h

def suffix (s : String) (h : s.utf8ByteSize ≤ Usize.max) (p : Nat) : Slice U8 :=
  let all : Slice U8 := source s h
  Slice.from (all.val.drop p) (Nat.le_trans (by simp) all.property)

theorem suffix_bytes (s : String) (h p) :
    (suffix s h p).val.map UScalar.val = (bytes s).drop p := by
  simp only [suffix, Slice.from_val, List.map_drop, source_bytes]

def advance (s : String) (i : Nat) : Nat := min (i + 1) s.utf8ByteSize

theorem scan_cuts (s : String) (p : Nat) (ml : Bool) (n : Nat) (e : Escape)
    (hp : p < s.utf8ByteSize) (hm : maximalChunk ((bytes s).drop p) ml (n,e)) :
    Cut s (p+n) ∧ Cut s (advance s (p+n)) ∧ p < advance s (p+n) ∧
    (e = .plain ↔ p+n = s.utf8ByteSize) := by
  obtain ⟨hlen, _, eq, iffend⟩ := hm
  simp only [List.length_drop, length_bytes] at hlen iffend
  unfold advance
  by_cases he : e = .plain
  · have hend := iffend.mp he
    have hcut : Cut s (p+n) := by
      apply String.Pos.Raw.isValid_iff_isUTF8FirstByte.mpr
      left
      ext
      simp
      omega
    rw [show min (p+n+1) s.utf8ByteSize = p+n by omega]
    exact ⟨hcut,hcut,by omega,iff_of_true he (by omega)⟩
  · have hn := mt iffend.mpr he
    have hlt : p+n < s.utf8ByteSize := by omega
    have ha : (bytes s)[p+n]'(by simpa) < 128 := by
      simp only [escapeAt, List.getElem?_drop,
        List.getElem?_eq_getElem (show p+n < (bytes s).length by simpa)] at eq
      exact nonplain_ascii _ _ _ (eq ▸ he)
    rw [Nat.min_eq_left (by omega)]
    obtain ⟨h1,h2⟩ := ascii_cuts s (p+n) hlt ha
    exact ⟨h1,h2,by omega,iff_of_false he (by omega)⟩

/-- Writer-level requests. The formatted Unicode request carries the exact byte. -/
inductive Request where
  | text (payload : List Nat)
  | unicode (byte : Nat)
  | newline

/-- A declarative partition by maximal plain runs. Every consuming step includes
    both text writes, including any empty strings, and possibly a format call. -/
inductive Body (s : String) (ml : Bool) : Nat → List Request → Prop where
  | done : Body s ml s.utf8ByteSize []
  | step {p n : Nat} {e : Escape} {tail : List Request}
      (start : Cut s p) (stop : Cut s (p+n))
      (nonempty : p < s.utf8ByteSize)
      (maximal : maximalChunk ((bytes s).drop p) ml (n,e))
      (progress : p < advance s (p+n))
      (after : Cut s (advance s (p+n)))
      (rest : Body s ml (advance s (p+n)) tail) :
      Body s ml p (.text (((bytes s).drop p).take n) ::
        .text ((shortEscapeBytes e).getD []) ::
        (if e = .unicode then .unicode ((bytes s)[p+n]?.getD 0) :: tail else tail))

/-- A Lean driver over the extracted scanner and short-escape function.
    The guard on fuel and both UTF-8 cuts represent observable failures. -/
def loopBody (s : String) (bound : s.utf8ByteSize ≤ Usize.max) (ml : Bool)
    (p fuel : Nat) : Result (List Request) :=
  if p = s.utf8ByteSize then .ok [] else
  match fuel with
  | 0 => .fail .panic
  | k+1 => do
    let chunk ← string.scan_escaped_chunk (suffix s bound p) ml
    let arr ← string.short_escape chunk.2
    let short := arr.map (fun a => a.val.map UScalar.val)
    let stop := p + chunk.1.val
    let last := stop + if short.isSome then 1 else 0
    let fmt := short.isNone && decide (last < s.utf8ByteSize)
    let next := last + if fmt then 1 else 0
    if !(String.Pos.Raw.isValid s ⟨stop⟩ && String.Pos.Raw.isValid s ⟨last⟩ &&
        String.Pos.Raw.isValid s ⟨next⟩) then .fail .panic else do
      let tail ← loopBody s bound ml next k
      .ok (.text (((bytes s).drop p).take chunk.1.val) :: .text (short.getD []) ::
        (if fmt then .unicode ((bytes s)[last]?.getD 0) :: tail else tail))

private theorem indices (s : String) (i : Nat) (e : Escape)
    (stop : Cut s i) (after : Cut s (advance s i))
    (hend : e = .plain ↔ i = s.utf8ByteSize) :
    let sh := shortEscapeBytes e
    let last := i + if sh.isSome then 1 else 0
    let fmt := sh.isNone && decide (last < s.utf8ByteSize)
    Cut s last ∧ (last + if fmt then 1 else 0) = advance s i ∧
    (fmt = true ↔ e = .unicode) ∧ (fmt = true → last = i) := by
  have hi : i ≤ s.utf8ByteSize := stop.le_utf8ByteSize
  by_cases he : e = .plain
  · have hi := hend.mp he
    subst i
    simp [he, shortEscapeBytes, advance, stop]
  · have lt : i < s.utf8ByteSize := Nat.lt_of_le_of_ne hi (mt hend.mpr he)
    have eq : advance s i = i+1 := Nat.min_eq_left lt
    rw [eq] at after
    cases e <;> simp_all [shortEscapeBytes]

theorem body_total (s : String) (bound) (ml : Bool) (p fuel : Nat)
    (hp : Cut s p) (hf : s.utf8ByteSize - p ≤ fuel) :
    ∃ trace, loopBody s bound ml p fuel = .ok trace ∧ Body s ml p trace := by
  induction fuel generalizing p with
  | zero =>
    have hp' : p ≤ s.utf8ByteSize := hp.le_utf8ByteSize
    have eq : p = s.utf8ByteSize := by omega
    subst p
    exact ⟨[], by simp [loopBody], .done⟩
  | succ k ih =>
    by_cases h : p = s.utf8ByteSize
    · subst p
      exact ⟨[], by simp [loopBody], .done⟩
    have hl : p < s.utf8ByteSize := Nat.lt_of_le_of_ne hp.le_utf8ByteSize h
    obtain ⟨⟨n,e⟩, hs, _, hm⟩ := scan_escaped_chunk (suffix s bound p) ml
    simp only [suffix_bytes] at hm
    obtain ⟨a, ha, hav⟩ := short_escape_correct e
    obtain ⟨stop, after, progress, hend⟩ := scan_cuts s p ml n.val (observeEscape e) hl hm
    obtain ⟨last, next, fmt, ix⟩ := indices s _ _ stop after hend
    obtain ⟨tail, htail, spec⟩ := ih _ after (by omega)
    refine ⟨_, ?_, Body.step hp stop hl hm progress after spec⟩
    rw [loopBody]
    simp only [h, ite_false, hs, bind_ok, ha, hav, next]
    simp only [String.Pos.Raw.isValid_eq_true_iff.mpr stop,
      String.Pos.Raw.isValid_eq_true_iff.mpr last, String.Pos.Raw.isValid_eq_true_iff.mpr after,
      Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false, htail, bind_ok]
    by_cases hu : observeEscape e = .unicode
    · rw [ite_eq_left (fmt.mpr hu), ite_eq_left hu, ix (fmt.mpr hu)]
    · simp only [fmt, hu, ite_false]

theorem full_body (s : String) (bound) (ml : Bool) :
    ∃ trace, loopBody s bound ml 0 s.utf8ByteSize = .ok trace ∧ Body s ml 0 trace :=
  body_total s bound ml _ _ String.Pos.Raw.isValid_zero (by omega)

/-- All high-level calls in the writer, including delimiter and newline requests. -/
def requests (s : String) (style : Style) (subset newline : Bool)
    (body : List Request) : List Request :=
  let delimiter := Request.text (match style with
    | .bare => [] | .basic => [34] | .literal => [39]
    | .mlBasic => [34,34,34] | .mlLiteral => [39,39,39])
  let ml := style == .mlBasic || style == .mlLiteral
  let escaped := style == .basic || style == .mlBasic
  if subset then [delimiter, .text (bytes s), delimiter]
  else delimiter :: ((if ml && newline then [.newline] else []) ++
    (if escaped then body else [.text (bytes s)]) ++ [delimiter])

variable {State Err : Type}
variable (write : State → Request → State × Option Err)

/-- Independent successful execution relation for the committed prefix. -/
inductive Success : State → List Request → State → Prop where
  | nil (st) : Success st [] st
  | cons {st mid fin q qs} (head : write st q = (mid, none))
      (tail : Success mid qs fin) : Success st (q::qs) fin

structure Outcome (State Err : Type) where
  attempts : List Request
  state : State
  error : Option Err

def execute (st : State) : List Request → Outcome State Err
  | [] => ⟨[], st, none⟩
  | q::qs =>
    let (mid, status) := write st q
    match status with
    | some err => ⟨[q], mid, some err⟩
    | none =>
      let rest := execute mid qs
      ⟨q::rest.attempts, rest.state, rest.error⟩

def Contract (st : State) (qs : List Request) (out : Outcome State Err) : Prop :=
  match out.error with
  | none => out.attempts = qs ∧ Success write st qs out.state
  | some err => ∃ pre q post mid, qs = pre ++ q::post ∧
      out.attempts = pre ++ [q] ∧ Success write st pre mid ∧
      write mid q = (out.state, some err)

theorem first_error (st : State) (qs : List Request) :
    Contract write st qs (execute write st qs) := by
  induction qs generalizing st with
  | nil => exact ⟨rfl, .nil _⟩
  | cons q qs ih =>
    obtain ⟨mid, status, head⟩ : ∃ mid status, write st q = (mid, status) := ⟨_, _, rfl⟩
    cases status with
    | some err =>
      simp only [Contract, execute, head]
      exact ⟨[], q, qs, st, rfl, rfl, .nil _, head⟩
    | none =>
      specialize ih mid
      simp only [Contract, execute, head] at ih ⊢
      cases h : (execute write mid qs).error with
      | none =>
        rw [h] at ih
        exact ⟨congrArg (List.cons q) ih.1, .cons head ih.2⟩
      | some err =>
        rw [h] at ih
        obtain ⟨pre, x, post, prior, eq, trace, ok, fail⟩ := ih
        exact ⟨q::pre, x, post, prior, congrArg (List.cons q) eq,
          congrArg (List.cons q) trace, .cons head ok, fail⟩

/-- The default 0 in the total list lookup is unreachable for a format call. -/
theorem unicode_source (s : String) (p n : Nat) (ml : Bool)
    (hm : maximalChunk ((bytes s).drop p) ml (n, .unicode)) :
    ∃ b, (bytes s)[p+n]? = some b ∧ (b ≤ 31 ∨ b = 127) := by
  have eq := hm.2.2.1
  simp only [escapeAt, List.getElem?_drop] at eq
  cases h : (bytes s)[p+n]? with
  | none => simp [h] at eq
  | some b =>
    refine ⟨b, rfl, ?_⟩
    simp only [h, escapeByte] at eq
    split at eq <;> try contradiction
    repeat' first | contradiction | split at eq
    assumption

def basic (style : Style) : Bool := style == .basic || style == .mlBasic

/-- Execute only the requested branch. At this boundary callbacks are total
    state transitions that can individually report a writer error. -/
def render (st : State) (s : String) (bound : s.utf8ByteSize ≤ Usize.max)
    (style : Style) (subset newline : Bool) : Result (Outcome State Err) := do
  let body ← if !subset && basic style then
      loopBody s bound (style == .mlBasic) 0 s.utf8ByteSize
    else .ok []
  .ok (execute write st (requests s style subset newline body))

theorem writer_contract (st : State) (s : String) (bound)
    (style : Style) (subset newline : Bool) :
    ∃ body out, render write st s bound style subset newline = .ok out ∧
      (if !subset && basic style then Body s (style == .mlBasic) 0 body else body = []) ∧
      Contract write st (requests s style subset newline body) out := by
  by_cases h : (!subset && basic style) = true
  · obtain ⟨trace, ht, spec⟩ := full_body s bound (style == .mlBasic)
    refine ⟨trace, _, ?_, by simpa only [h, ite_true] using spec, first_error write st _⟩
    simp only [render, h, ite_true, ht, bind_ok]
  · refine ⟨[], _, ?_, by simp only [h, Bool.false_eq_true, ite_false], first_error write st _⟩
    simp only [render, h, Bool.false_eq_true, ite_false, bind_ok]

end WriterStream
