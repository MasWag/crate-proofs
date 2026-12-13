import WriterCore
import Specs.Writer

open Aeneas Aeneas.Std Result toml_writer WriterSpec
namespace WriterStringProof

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private def stringWith (b : string.TomlStringBuilder) (e : string.Encoding) : string.TomlString :=
  ⟨b.decoded, e, b.metrics.subset, b.metrics.newline⟩

private def keyWith (b : string.TomlKeyBuilder) (e : Option string.Encoding) : string.TomlKey :=
  ⟨b.decoded, e⟩

private def encoding (s : Style) : string.Encoding :=
  match s with
  | .bare | .basic => .BasicString
  | .literal => .LiteralString
  | .mlBasic => .MlBasicString
  | .mlLiteral => .MlLiteralString

private def keyEncoding (s : Style) : Option string.Encoding :=
  if s = .bare then none else some (encoding s)

theorem string_as_basic (b : string.TomlStringBuilder) :
    b.as_basic = .ok (stringWith b .BasicString) := rfl

theorem string_as_ml_basic (b : string.TomlStringBuilder) :
    b.as_ml_basic = .ok (stringWith b .MlBasicString) := rfl

theorem string_as_literal (b : string.TomlStringBuilder) :
    b.as_literal = .ok (if b.metrics.escape_codes || decide (0 < b.metrics.max_seq_single_quotes.val) ||
      b.metrics.newline then none else some (stringWith b .LiteralString)) := by
  simp [string.TomlStringBuilder.as_literal, stringWith]
  split <;> split <;> simp_all <;> split <;> simp_all

theorem string_as_ml_literal (b : string.TomlStringBuilder) :
    b.as_ml_literal = .ok (if b.metrics.escape_codes || decide (2 < b.metrics.max_seq_single_quotes.val)
      then none else some (stringWith b .MlLiteralString)) := by
  simp [string.TomlStringBuilder.as_ml_literal, stringWith]
  split <;> split <;> simp_all <;> split <;> simp_all

theorem string_as_basic_pretty (b : string.TomlStringBuilder) :
    b.as_basic_pretty = .ok (if b.metrics.escape_codes || b.metrics.escape ||
      decide (0 < b.metrics.max_seq_double_quotes.val) || b.metrics.newline
      then none else some (stringWith b .BasicString)) := by
  simp [string.TomlStringBuilder.as_basic_pretty, string.TomlStringBuilder.as_basic, stringWith]
  split <;> split <;> simp_all <;> split <;> simp_all <;> split <;> simp_all

theorem string_as_ml_basic_pretty (b : string.TomlStringBuilder) :
    b.as_ml_basic_pretty = .ok (if b.metrics.escape_codes || b.metrics.escape ||
      decide (2 < b.metrics.max_seq_double_quotes.val)
      then none else some (stringWith b .MlBasicString)) := by
  simp [string.TomlStringBuilder.as_ml_basic_pretty, string.TomlStringBuilder.as_ml_basic, stringWith]
  split <;> split <;> simp_all <;> split <;> simp_all

theorem string_as_default (b : string.TomlStringBuilder) :
    b.as_default = .ok (stringWith b (encoding (valueDefault b.metrics.max_seq_single_quotes.val
      b.metrics.max_seq_double_quotes.val b.metrics.escape_codes b.metrics.escape b.metrics.newline))) := by
  simp only [string.TomlStringBuilder.as_default, string_as_basic_pretty, string_as_literal,
    string_as_ml_basic_pretty, string_as_ml_literal, string_as_ml_basic, string_as_basic,
    valueDefault, Bool.not_eq_true']
  by_cases hc : b.metrics.escape_codes <;> by_cases he : b.metrics.escape <;>
    by_cases hn : b.metrics.newline <;> by_cases hs : 0 < b.metrics.max_seq_single_quotes.val <;>
    by_cases hd : 0 < b.metrics.max_seq_double_quotes.val <;>
    by_cases hs2 : 2 < b.metrics.max_seq_single_quotes.val <;>
    by_cases hd2 : 2 < b.metrics.max_seq_double_quotes.val <;>
    simp_all [encoding] <;> grind

theorem key_as_basic (b : string.TomlKeyBuilder) :
    b.as_basic = .ok (keyWith b (some .BasicString)) := rfl

theorem key_as_unquoted (b : string.TomlKeyBuilder) :
    b.as_unquoted = .ok (if b.metrics.unquoted then some (keyWith b none) else none) := by
  cases h : b.metrics.unquoted <;> simp_all [string.TomlKeyBuilder.as_unquoted, keyWith]

theorem key_as_literal (b : string.TomlKeyBuilder) :
    b.as_literal = .ok (if b.metrics.escape_codes || b.metrics.single_quotes
      then none else some (keyWith b (some .LiteralString))) := by
  simp [string.TomlKeyBuilder.as_literal, keyWith]
  split <;> split <;> simp_all <;> split <;> simp_all

theorem key_as_basic_pretty (b : string.TomlKeyBuilder) :
    b.as_basic_pretty = .ok (if b.metrics.escape_codes || b.metrics.escape || b.metrics.double_quotes
      then none else some (keyWith b (some .BasicString))) := by
  simp [string.TomlKeyBuilder.as_basic_pretty, string.TomlKeyBuilder.as_basic, keyWith]
  split <;> split <;> simp_all <;> split <;> simp_all

theorem key_as_default (b : string.TomlKeyBuilder) :
    b.as_default = .ok (keyWith b (keyEncoding (keyDefault b.metrics.unquoted b.metrics.single_quotes
      b.metrics.double_quotes b.metrics.escape_codes b.metrics.escape))) := by
  simp only [string.TomlKeyBuilder.as_default, key_as_unquoted, key_as_basic_pretty,
    key_as_literal, key_as_basic, keyDefault, Bool.not_eq_true']
  repeat' split <;> simp_all [keyEncoding, encoding]

private theorem bare_byte (b : U8) :
    string.is_bare_key_byte b = .ok (bare b.val) := by
  simp [string.is_bare_key_byte, bare, UScalar.eq_equiv, Bool.decide_or, Bool.decide_and, Bool.or_assoc]

private theorem subset_byte (b : U8) :
    string.subset_byte b = .ok (subsetByte b.val) := by
  simp [string.subset_byte, bare_byte, subsetByte, UScalar.eq_equiv, beq_eq_decide]

private theorem key_control (b : U8) :
    string.key_control b = .ok (keyControl b.val) := by
  simp [string.key_control, keyControl, UScalar.eq_equiv, Bool.decide_or, Bool.decide_and, bne, beq_eq_decide, UScalar.eq_equiv]

private theorem resultExists {α : Type} {r : Result α} {p : α → Prop} (h : r ⦃ p ⦄) :
    ∃ x, r = .ok x ∧ p x := by
  cases r using Result.cases <;> simp_all

private theorem increment (i : Usize) (n : Nat) (h : i.val < n) (hb : n ≤ Usize.max) :
    ∃ j : Usize, (i + 1#usize : Result Usize) = .ok j ∧ j.val = i.val + 1 := by
  apply resultExists
  exact UScalar.add_spec (by scalar_tac)

private theorem next_run (p : U8) (same : Bool) :
    ∃ r, string.next_run p same = .ok r ∧ r.val = nextRun p.val same := by
  cases same
  · exact ⟨0#u8, rfl, rfl⟩
  by_cases hp : p = 255#u8
  · subst p
    exact ⟨255#u8, rfl, rfl⟩
  · have hval : p.val ≠ 255 := by simpa [UScalar.eq_equiv] using hp
    have hbound : p.val + 1 ≤ 255 := by scalar_tac
    obtain ⟨r, hr, hrv⟩ := resultExists (UScalar.add_spec (x := p) (y := 1#u8) (by scalar_tac))
    exact ⟨r, by simp [string.next_run, hp, hr], by simpa [nextRun, Nat.min_eq_right hbound] using hrv⟩

private theorem max_byte (a b : U8) :
    ∃ m, string.max_byte a b = .ok m ∧ m.val = max a.val b.val := by
  by_cases h : a.val < b.val
  · exact ⟨b, by simp [string.max_byte, h], by omega⟩
  · exact ⟨a, by simp [string.max_byte, h], by omega⟩

private theorem key_loop (bytes : Slice U8) (u sq dq c e : Bool) (i : Usize) :
    ∃ (a : Bool × Bool × Bool × Bool × Bool),
      string.KeyMetrics.calculate_bytes_loop bytes u sq dq c e i = .ok a ∧
      (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : KeyInfo) =
        ((bytes.val.drop i.val).map UScalar.val).foldl keyStep ⟨u, sq, dq, c, e⟩ := by
  by_cases hi : i.val < bytes.length
  · let b := bytes.val[i.val]
    have hindex : Slice.index_usize bytes i = .ok b := by
      simp [Slice.index_usize, hi, b]
    obtain ⟨j, hj, hjv⟩ := increment i bytes.length hi bytes.length_ineq
    obtain ⟨a, ha, hs⟩ := key_loop bytes (u && bare b.val) (sq || b.val == 39)
      (dq || b.val == 34) (c || keyControl b.val) (e || b.val == 92) j
    refine ⟨a, ?_, ?_⟩
    · have hbody : string.KeyMetrics.calculate_bytes_loop.body bytes u sq dq c e i =
          .ok (.cont (u && bare b.val, sq || b.val == 39, dq || b.val == 34,
            c || keyControl b.val, e || b.val == 92, j)) := by
        simp [string.KeyMetrics.calculate_bytes_loop.body, hi, hindex, bare_byte, key_control, hj,
          beq_eq_decide, UScalar.eq_equiv]
      unfold string.KeyMetrics.calculate_bytes_loop
      rw [loop.eq_1]
      simpa only [hbody, bind_ok, bind_tc_ok, string.KeyMetrics.calculate_bytes_loop] using ha
    · rw [List.drop_eq_getElem_cons hi]
      simpa only [List.map_cons, List.foldl_cons, keyStep, b, hjv] using hs
  · refine ⟨(u, sq, dq, c, e), ?_, ?_⟩
    · unfold string.KeyMetrics.calculate_bytes_loop
      rw [loop]
      simp [string.KeyMetrics.calculate_bytes_loop.body, hi]
    · rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt hi)]
      rfl
termination_by bytes.length - i.val
decreasing_by omega

theorem key_calculate_bytes (bytes : Slice U8) :
    ∃ out, string.KeyMetrics.calculate_bytes bytes = .ok out ∧
      (⟨out.unquoted, out.single_quotes, out.double_quotes, out.escape_codes, out.escape⟩ : KeyInfo) =
        keyInfo (bytes.val.map UScalar.val) := by
  let nonempty := (Slice.len bytes != 0#usize)
  obtain ⟨⟨u,sq,dq,c,e⟩, h, hs⟩ := key_loop bytes nonempty false false false false 0#usize
  refine ⟨⟨u,sq,dq,c,e⟩, ?_, ?_⟩
  · unfold string.KeyMetrics.calculate_bytes
    dsimp only
    change (do let (a,b,c,d,e) ← string.KeyMetrics.calculate_bytes_loop bytes nonempty false false false false 0#usize; .ok (string.KeyMetrics.mk a b c d e)) = _
    rw [h]
    simp
  · rw [← keyFold]
    have hn : nonempty = !(bytes.val.map UScalar.val).isEmpty := by
      change (!(Slice.len bytes == 0#usize)) = !(bytes.val.map UScalar.val).isEmpty
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp [beq_eq_decide, UScalar.eq_equiv, List.isEmpty_iff]
    simpa [keyInit, hn] using hs

private theorem value_loop (bytes : Slice U8) (sub : Bool) (sq dq : U8) (c e nl : Bool)
    (ps pd : U8) (i : Usize) :
    ∃ (a : Bool × U8 × U8 × Bool × Bool × Bool),
      string.ValueMetrics.calculate_bytes_loop bytes sub sq dq c e nl ps pd i = .ok a ∧
      (⟨a.1, a.2.1.val, a.2.2.1.val, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩ : ValueInfo) =
        (((bytes.val.drop i.val).map UScalar.val).foldl valueStep
          ⟨⟨sub, sq.val, dq.val, c, e, nl⟩, ps.val, pd.val⟩).info := by
  by_cases hi : i.val < bytes.length
  · let b := bytes.val[i.val]
    have hindex : Slice.index_usize bytes i = .ok b := by
      simp [Slice.index_usize, hi, b]
    obtain ⟨j, hj, hjv⟩ := increment i bytes.length hi bytes.length_ineq
    obtain ⟨sn, hsn, hsnv⟩ := next_run ps (decide (b = 39#u8))
    obtain ⟨dn, hdn, hdnv⟩ := next_run pd (decide (b = 34#u8))
    obtain ⟨sm, hsm, hsmv⟩ := max_byte sq sn
    obtain ⟨dm, hdm, hdmv⟩ := max_byte dq dn
    obtain ⟨a, ha, hs⟩ := value_loop bytes (sub && subsetByte b.val) sm dm
      (c || valueControl b.val) (e || b.val == 92) (nl || b.val == 10) sn dn j
    refine ⟨a, ?_, ?_⟩
    · have hbody : string.ValueMetrics.calculate_bytes_loop.body bytes sub sq dq c e nl ps pd i =
          .ok (.cont (sub && subsetByte b.val, sm, dm, c || valueControl b.val,
            e || b.val == 92, nl || b.val == 10, sn, dn, j)) := by
        simp only [string.ValueMetrics.calculate_bytes_loop.body, UScalar.lt_equiv, Slice.len_val,
          hi, ite_true, hindex, subset_byte, key_control, hj, bind_tc_ok, bind_ok]
        have hs : string.next_run ps (decide (b.val = 39)) = .ok sn := by
          simpa [UScalar.eq_equiv] using hsn
        have hd : string.next_run pd (decide (b.val = 34)) = .ok dn := by
          simpa [UScalar.eq_equiv] using hdn
        simp [valueControl, bne, beq_eq_decide, UScalar.eq_equiv, hs, hd, hsm, hdm]
      unfold string.ValueMetrics.calculate_bytes_loop
      rw [loop.eq_1]
      simpa only [hbody, bind_ok, bind_tc_ok, string.ValueMetrics.calculate_bytes_loop] using ha
    · rw [List.drop_eq_getElem_cons hi]
      have hsv : sn.val = nextRun ps.val (b.val == 39) := by
        simpa [beq_eq_decide, UScalar.eq_equiv] using hsnv
      have hdv : dn.val = nextRun pd.val (b.val == 34) := by
        simpa [beq_eq_decide, UScalar.eq_equiv] using hdnv
      simpa only [List.map_cons, List.foldl_cons, valueStep, b, hjv, hsmv, hdmv, hsv, hdv] using hs
  · refine ⟨(sub, sq, dq, c, e, nl), ?_, ?_⟩
    · unfold string.ValueMetrics.calculate_bytes_loop
      rw [loop]
      simp [string.ValueMetrics.calculate_bytes_loop.body, hi]
    · rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt hi)]
      rfl
termination_by bytes.length - i.val
decreasing_by omega

theorem value_calculate_bytes (bytes : Slice U8) :
    ∃ out, string.ValueMetrics.calculate_bytes bytes = .ok out ∧
      (⟨out.subset, out.max_seq_single_quotes.val, out.max_seq_double_quotes.val,
        out.escape_codes, out.escape, out.newline⟩ : ValueInfo) =
        valueInfo (bytes.val.map UScalar.val) := by
  obtain ⟨⟨sub,sq,dq,c,e,nl⟩, h, hs⟩ :=
    value_loop bytes true 0#u8 0#u8 false false false 0#u8 0#u8 0#usize
  refine ⟨⟨sub,sq,dq,c,e,nl⟩, ?_, ?_⟩
  · simp [string.ValueMetrics.calculate_bytes, h]
  · rw [← valueFold]
    simpa [valueInit] using hs

def observeEscape : string.Escape → Escape
  | .None => .plain
  | .Quote => .quote
  | .Backspace => .backspace
  | .Tab => .tab
  | .Newline => .newline
  | .FormFeed => .formFeed
  | .CarriageReturn => .carriageReturn
  | .Backslash => .backslash
  | .Unicode => .unicode

theorem escape_byte (b : U8) (ml : Bool) (q : U8) :
    ∃ out, string.escape_byte b ml q = .ok out ∧ observeEscape out = escapeByte b.val q.val ml := by
  have bvVal (x : BitVec 8) : (UScalar.mk (ty := .U8) x).val = x.toNat := rfl
  unfold string.escape_byte
  split
  all_goals simp only [escapeByte, UScalar.eq_equiv, bvVal, BitVec.toNat_ofNat] at *
  all_goals
    try simp_all [observeEscape]
    try (repeat' split <;> simp_all [observeEscape])

private theorem scan_loop (bytes : Slice U8) (ml : Bool) (i : Usize) (q : U8) :
    ∃ o, string.scan_escaped_chunk_loop bytes ml i q = .ok o ∧
      (o.1.val, observeEscape o.2) =
        let r := scanChunk ((bytes.val.drop i.val).map UScalar.val) ml q.val
        (i.val + r.1, r.2) := by
  by_cases hi : i.val < bytes.length
  · let b := bytes.val[i.val]
    have hindex : Slice.index_usize bytes i = .ok b := by
      simp [Slice.index_usize, hi, b]
    obtain ⟨run, hr, hrv⟩ := next_run q (decide (b = 34#u8))
    have hrModel : run.val = nextRun q.val (b.val == 34) := by
      simpa [beq_eq_decide, UScalar.eq_equiv] using hrv
    obtain ⟨current, hc, hcv⟩ := escape_byte b ml run
    have hcvModel : escapeByte b.val (nextRun q.val (b.val == 34)) ml = observeEscape current :=
      (hrModel ▸ hcv).symm
    have hDone (escape : string.Escape) (hne : escape ≠ .None)
        (hEsc : string.escape_byte b ml run = .ok escape)
        (hMod : escapeByte b.val (nextRun q.val (b.val == 34)) ml = observeEscape escape) :
        string.scan_escaped_chunk_loop bytes ml i q = .ok (i, escape) ∧
          (i.val, observeEscape escape) =
            let r := scanChunk ((bytes.val.drop i.val).map UScalar.val) ml q.val
            (i.val + r.1, r.2) := by
      constructor
      · unfold string.scan_escaped_chunk_loop
        rw [loop.eq_1]
        cases escape <;> first
          | exact False.elim (hne rfl)
          | simp only [string.scan_escaped_chunk_loop.body, UScalar.lt_equiv,
              Slice.len_val, hi, ite_true, hindex, hr, hEsc, bind_ok, bind_tc_ok]
      · rw [List.drop_eq_getElem_cons hi]
        simp only [b] at hMod
        simp only [List.map_cons, scanChunk, hMod]
        cases escape <;> first
          | exact False.elim (hne rfl)
          | simp [observeEscape]
    cases current
    case None =>
      obtain ⟨j, hj, hjv⟩ := increment i bytes.length hi bytes.length_ineq
      obtain ⟨o, ho, hov⟩ := scan_loop bytes ml j run
      refine ⟨o, ?_, ?_⟩
      · have hbody : string.scan_escaped_chunk_loop.body bytes ml i q = .ok (.cont (j, run)) := by
          simp only [string.scan_escaped_chunk_loop.body, UScalar.lt_equiv, Slice.len_val, hi,
            ite_true, hindex, hr, hc, hj, bind_tc_ok, bind_ok]
        unfold string.scan_escaped_chunk_loop
        rw [loop.eq_1]
        simpa only [hbody, bind_ok, bind_tc_ok, string.scan_escaped_chunk_loop] using ho
      · rw [List.drop_eq_getElem_cons hi]
        simp only [b] at hcvModel
        simp only [List.map_cons, scanChunk, hcvModel, observeEscape, ite_true]
        simpa only [observeEscape, b, hjv, hrModel, Nat.add_assoc, Nat.add_comm 1] using hov
    all_goals exact ⟨(i, _), hDone _ (by intro h; cases h) hc hcvModel⟩
  · refine ⟨(i, .None), ?_, ?_⟩
    · unfold string.scan_escaped_chunk_loop
      rw [loop.eq_1]
      simp [string.scan_escaped_chunk_loop.body, hi]
    · rw [List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt hi)]
      simp [scanChunk, observeEscape]
termination_by bytes.length - i.val
decreasing_by omega

theorem scan_escaped_chunk (bytes : Slice U8) (ml : Bool) :
    ∃ out, string.scan_escaped_chunk bytes ml = .ok out ∧
      (out.1.val, observeEscape out.2) = scanChunk (bytes.val.map UScalar.val) ml 0 ∧
      maximalChunk (bytes.val.map UScalar.val) ml (out.1.val, observeEscape out.2) := by
  obtain ⟨o, ho, hov⟩ := scan_loop bytes ml 0#usize 0#u8
  have he : (o.1.val, observeEscape o.2) = scanChunk (bytes.val.map UScalar.val) ml 0 := by
    simpa using hov
  exact ⟨o, ho, he, he ▸ scanChunk_maximal _ ml⟩

/-- Compose at Aeneas's byte model of a string. The Rust as_bytes conversion
    in the public constructor is outside the extracted boundary. -/
theorem key_default_bytes (s : Str) :
    ∃ m, string.KeyMetrics.calculate_bytes s = .ok m ∧
      (string.TomlKeyBuilder.mk s m).as_default = .ok
        ⟨s, keyEncoding (let k := keyInfo ((show Slice U8 from s).val.map UScalar.val)
          keyDefault k.unquoted k.single k.double k.codes k.escape)⟩ := by
  obtain ⟨m, hm, hi⟩ := key_calculate_bytes s
  refine ⟨m, hm, ?_⟩
  rw [key_as_default]
  conv => rhs; rw [← hi]
  rfl

/-- The calculated metrics govern default selection, the subset flag, and the newline flag. -/
theorem string_default_bytes (s : Str) :
    ∃ m, string.ValueMetrics.calculate_bytes s = .ok m ∧
      (string.TomlStringBuilder.mk s m).as_default = .ok
        (let v := valueInfo ((show Slice U8 from s).val.map UScalar.val)
         ⟨s, encoding (valueDefault v.single v.double v.codes v.escape v.newline),
          v.subset, v.newline⟩) := by
  obtain ⟨m, hm, hi⟩ := value_calculate_bytes s
  refine ⟨m, hm, ?_⟩
  rw [string_as_default]
  conv => rhs; rw [← hi]
  rfl

end WriterStringProof
