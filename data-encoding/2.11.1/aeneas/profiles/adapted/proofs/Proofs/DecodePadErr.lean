/-
  Adapted profile: `decode_mut_adapted` on arbitrary input for the padded standard constants
  without wrapping or ignored characters (`plainPadded`: BASE32, BASE32HEX, BASE64, BASE64URL):
  C-DEC-MUT-OK, C-DEC-ERR-POS (weak form), C-DEC-PARTIAL, and the ACTUAL error behaviour
  (`dpe_actualP`, not the specification) in place of the refuted strong C-DEC-MUT-ERR (DE-002).
  Also a generic model-level reading (`dpe_post_spec`) of the padded decoder's behaviour.
-/
import Proofs.DecodePadErrImpl
import Proofs.DecodePad
import Proofs.DE002
open Aeneas Aeneas.Std Result

namespace DataEncodingProofs
open data_encoding DataEncodingSpec

/-! ## Block lists -/

theorem dpe_blockD_ok_off (b : Nat) (msb ctb : Bool) (blk : List Nat) (off off' : Nat) (o : List Nat) :
    dpe_blockD b msb ctb blk off = .ok o ↔ dpe_blockD b msb ctb blk off' = .ok o := by
  unfold dpe_blockD
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem dpe_blockD_ok_len (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb ctb : Bool) (blk : List Nat)
    (off : Nat) (o : List Nat) (hl : blk.length ≤ decLen b) (h : dpe_blockD b msb ctb blk off = .ok o) :
    o.length ≤ encLen b := by
  unfold dpe_blockD at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · simp only [DecodeResult.ok.injEq] at h
        subst h
        rw [dpe_bytesD_length, List.length_take]
        have := (dpe_full_len b hb1 hb2 1).2
        rw [Nat.mul_one, Nat.mul_one] at this
        rw [← this]
        apply Nat.div_le_div_right
        apply Nat.mul_le_mul_right
        unfold dpe_dataLen; omega

theorem dpe_seq_snoc_ok (A : List DecodeResult) (r : DecodeResult) (x : List Nat)
    (h : seqBlocks (A ++ [r]) = .ok x) : ∃ a o, seqBlocks A = .ok a ∧ r = .ok o ∧ x = a ++ o := by
  rw [dpe_seq_append] at h
  cases hA : seqBlocks A with
  | err k q => rw [hA] at h; cases h
  | ok a =>
    rw [hA] at h
    cases r with
    | err k q => simp [seqBlocks] at h
    | ok o => simp [seqBlocks] at h; exact ⟨a, o, rfl, rfl, h.symm⟩

theorem dpe_seq_len (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb ctb : Bool) (ds : List Nat) :
    ∀ n x, seqBlocks (dpe_blocksD b msb ctb ds n) = .ok x → x.length ≤ encLen b * n := by
  intro n
  induction n with
  | zero => intro x h; simp [dpe_blocksD, seqBlocks] at h; subst h; simp
  | succ n ih =>
    intro x h
    rw [dpe_blocksD_succ] at h
    obtain ⟨a, o, ha, ho, rfl⟩ := dpe_seq_snoc_ok _ _ _ h
    have h1 := ih a ha
    have h2 := dpe_blockD_ok_len b hb1 hb2 msb ctb _ _ o (by unfold dpe_blockAt; simp) ho
    rw [List.length_append, Nat.mul_succ]; omega

theorem dpe_blocksD_split (b : Nat) (msb ctb : Bool) (ds : List Nat) (K : Nat) :
    ∀ N, K < N → ∃ R, dpe_blocksD b msb ctb ds N = dpe_blocksD b msb ctb ds K ++
      (dpe_blockD b msb ctb (dpe_blockAt (decLen b) ds K) (K * decLen b) :: R) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro h
    rcases Nat.lt_or_ge K N with hK | hK
    · obtain ⟨R, hR⟩ := ih hK
      refine ⟨R ++ [dpe_blockD b msb ctb (dpe_blockAt (decLen b) ds N) (N * decLen b)], ?_⟩
      rw [dpe_blocksD_succ, hR]; simp
    · have : K = N := by omega
      subst this
      exact ⟨[], by rw [dpe_blocksD_succ]⟩

theorem dpe_seq_err_at (b : Nat) (msb ctb : Bool) (ds : List Nat) (K N : Nat) (hK : K < N) (o : List Nat)
    (k : Kind) (q : Nat) (hseq : seqBlocks (dpe_blocksD b msb ctb ds K) = .ok o)
    (hblk : dpe_blockD b msb ctb (dpe_blockAt (decLen b) ds K) (K * decLen b) = .err k q) :
    seqBlocks (dpe_blocksD b msb ctb ds N) = .err k q := by
  obtain ⟨R, hR⟩ := dpe_blocksD_split b msb ctb ds K N hK
  rw [hR]
  exact dpe_seq_append_err _ _ o k q hseq (by rw [hblk]; rfl)

theorem dpe_blocksD_prefix (b : Nat) (msb ctb : Bool) (ds : List Nat) (K : Nat) :
    dpe_blocksD b msb ctb (ds.take (K * decLen b)) K = dpe_blocksD b msb ctb ds K := by
  unfold dpe_blocksD
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  congr 1
  unfold dpe_blockAt
  rw [List.drop_take, List.take_take]
  congr 1
  have : (k + 1) * decLen b ≤ K * decLen b := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-! ## Generic model-level reading of the padded decoder -/

/-- Model-level consequences of `dpe_padPost` for a digit map `f` related to the alphabet and
padding character: C-DEC-MUT-OK and its converse; `Err` iff the model rejects; on `Err`, the
actual kind/position (`dpe_actual`), the position inside the first failing block whose start is
`read`, the model decoding of the prefix to the written bytes, the model failure of that block,
and the class of the character at the position. -/
theorem dpe_post_spec (b : Nat) (msb : Bool) (symbols : List Nat) (p : Nat) (ctb : Bool)
    (f : Nat → Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (hr : dpe_Rel b symbols p f) (s : List Nat)
    (hs : ∀ c ∈ s, c < 256) (hdiv : s.length % decLen b = 0)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8)
    (h : dpe_padPost b msb ctb (s.map f) (s.length / decLen b) res) :
    (∀ x, decode b msb symbols (some p) ctb s = .ok x → ∃ n : Std.Usize,
      res.1 = core.result.Result.Ok n ∧ n.val = x.length ∧ x.length ≤ s.length / decLen b * encLen b ∧
      (vals res.2).take x.length = x) ∧
    (∀ n : Std.Usize, res.1 = core.result.Result.Ok n → ∃ x, decode b msb symbols (some p) ctb s = .ok x ∧
      n.val = x.length ∧ (vals res.2).take n.val = x) ∧
    (∀ k q, decode b msb symbols (some p) ctb s = .err k q →
      ∃ pt : DecodePartial, res.1 = core.result.Result.Err pt) ∧
    (∀ pt : DecodePartial, res.1 = core.result.Result.Err pt →
      (∃ k q, decode b msb symbols (some p) ctb s = .err k q) ∧
      dpe_actual b msb symbols (some p) ctb s = .err (kindOf pt.error.kind) pt.error.position.val ∧
      pt.error.kind ≠ DecodeKind.Length ∧
      pt.read.val % decLen b = 0 ∧ pt.read.val ≤ pt.error.position.val ∧
      pt.error.position.val < pt.read.val + decLen b ∧ pt.read.val + decLen b ≤ s.length ∧
      (∃ o, decode b msb symbols (some p) ctb (s.take pt.read.val) = .ok o ∧ pt.written.val = o.length ∧
        o.length ≤ pt.read.val / decLen b * encLen b ∧ (vals res.2).take o.length = o) ∧
      (∃ k' q', decode b msb symbols (some p) ctb ((s.drop pt.read.val).take (decLen b)) = .err k' q') ∧
      (pt.error.kind = .Padding → f (s.getD pt.error.position.val 0) = 130) ∧
      (pt.error.kind = .Symbol → 2 ^ b ≤ f (s.getD pt.error.position.val 0)) ∧
      (pt.error.kind = .Trailing → f (s.getD pt.error.position.val 0) < 2 ^ b ∧ ctb = true)) := by
  have hdl8 := decLen_pos b hb1 hb2
  have hact := dpe_actual_eq b msb symbols ctb p f hb2 hr s hs hdiv
  have hsl : s.length = decLen b * (s.length / decLen b) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)).symm
  generalize hN : s.length / decLen b = N at hact hsl h
  have hagree := dpe_decode_agree b msb symbols (some p) ctb s
  rcases h with ⟨n, x, hn, hx, hnx, htake⟩ | ⟨pt, K, o, hpt, hKN, hseqK, hblkK, hread, hwrit, htake⟩
  · have hdec : decode b msb symbols (some p) ctb s = .ok x := (hagree x).mpr (by rw [hact]; exact hx)
    refine ⟨fun x' hx' => ?_, fun n' hn' => ?_, fun k q hkq => ?_, fun pt hpt => ?_⟩
    · rw [hdec] at hx'
      simp only [DecodeResult.ok.injEq] at hx'
      subst hx'
      have := dpe_seq_len b hb1 hb2 msb ctb _ N x hx
      exact ⟨n, hn, hnx, by rw [Nat.mul_comm]; exact this, htake⟩
    · rw [hn] at hn'
      simp only [core.result.Result.Ok.injEq] at hn'
      subst hn'
      exact ⟨x, hdec, hnx, by rw [hnx]; exact htake⟩
    · rw [hdec] at hkq; cases hkq
    · rw [hn] at hpt; cases hpt
  · have hacterr : dpe_actual b msb symbols (some p) ctb s = .err (kindOf pt.error.kind) pt.error.position.val := by
      rw [hact]; exact dpe_seq_err_at b msb ctb _ K N hKN o _ _ hseqK hblkK
    have hdecerr : ∃ k q, decode b msb symbols (some p) ctb s = .err k q :=
      dpe_not_ok_err _ (fun o' h' => by have := (hagree o').mp h'; rw [hacterr] at this; cases this)
    refine ⟨fun x hx => ?_, fun n hn => (by rw [hpt] at hn; cases hn), fun _ _ _ => ⟨pt, hpt⟩,
      fun pt' hpt' => ?_⟩
    · obtain ⟨k, q, hkq⟩ := hdecerr; rw [hkq] at hx; cases hx
    · rw [hpt] at hpt'
      simp only [core.result.Result.Err.injEq] at hpt'
      subst hpt'
      have hKd : K * decLen b + decLen b ≤ s.length := by
        rw [hsl]; have := Nat.mul_le_mul_left (decLen b) (show K + 1 ≤ N by omega)
        rw [Nat.mul_add, Nat.mul_one] at this; rw [Nat.mul_comm K]; exact this
      have hblkl : (dpe_blockAt (decLen b) (s.map f) K).length = decLen b := by
        unfold dpe_blockAt; rw [List.length_take, List.length_drop, List.length_map]; omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dpe_blockD_err b hb1 hb2 msb ctb _ hblkl (K * decLen b) _ _ hblkK
      have hget : ∀ q, K * decLen b ≤ q → q < K * decLen b + decLen b →
          (dpe_blockAt (decLen b) (s.map f) K)[q - K * decLen b]! = f (s.getD q 0) := by
        intro q hq1 hq2
        unfold dpe_blockAt
        rw [getElem!_window _ _ _ _ (by omega), show K * decLen b + (q - K * decLen b) = q by omega,
          map_getElem!_eq f s q (by omega)]
      refine ⟨hdecerr, hacterr, fun hk => h3 (by rw [hk]; rfl), by rw [hread]; simp, by rw [hread]; exact h1,
        by rw [hread]; exact h2, by rw [hread]; exact hKd, ?_, ?_, ?_, ?_, ?_⟩
      · -- the prefix decodes to the written bytes
        have htl : (s.take pt.read.val).length = K * decLen b := by rw [List.length_take, hread]; omega
        have hpre := dpe_actual_eq b msb symbols ctb p f hb2 hr (s.take pt.read.val)
          (fun c hc => hs c (List.mem_of_mem_take hc)) (by rw [htl]; simp)
        rw [htl, Nat.mul_div_cancel _ hdl8.1, List.map_take, hread, dpe_blocksD_prefix] at hpre
        refine ⟨o, (dpe_decode_agree b msb symbols (some p) ctb _ o).mpr ?_, hwrit, ?_, htake⟩
        · rw [hread] at hpre ⊢; rw [hpre]; exact hseqK
        · rw [hread, Nat.mul_div_cancel _ hdl8.1, Nat.mul_comm]
          exact dpe_seq_len b hb1 hb2 msb ctb _ K o hseqK
      · -- the block at `read` fails in the model
        have hbl : ((s.drop pt.read.val).take (decLen b)).length = decLen b := by
          rw [List.length_take, List.length_drop, hread]; omega
        have hone := dpe_actual_eq b msb symbols ctb p f hb2 hr ((s.drop pt.read.val).take (decLen b))
          (fun c hc => hs c (List.mem_of_mem_drop (List.mem_of_mem_take hc))) (by rw [hbl]; simp)
        rw [hbl, Nat.div_self hdl8.1] at hone
        have hbm : dpe_blockAt (decLen b) (((s.drop pt.read.val).take (decLen b)).map f) 0 =
            dpe_blockAt (decLen b) (s.map f) K := by
          unfold dpe_blockAt
          rw [Nat.zero_mul, List.drop_zero, List.map_take, List.map_drop, List.take_take, Nat.min_self,
            hread]
        apply dpe_not_ok_err
        intro x hx
        have := (dpe_decode_agree b msb symbols (some p) ctb _ x).mp hx
        rw [hone] at this
        simp only [dpe_blocksD, List.range_one, List.map_cons, List.map_nil, hbm] at this
        obtain ⟨a, o', _, ho', _⟩ := dpe_seq_snoc_ok [] _ x (by simpa using this)
        rw [dpe_blockD_ok_off _ _ _ _ _ (K * decLen b), hblkK] at ho'
        cases ho'
      · intro hk; rw [← hget _ h1 h2]; exact h4 (by rw [hk]; rfl)
      · intro hk; rw [← hget _ h1 h2]; exact h5 (by rw [hk]; rfl)
      · intro hk; rw [← hget _ h1 h2]; exact h6 (by rw [hk]; rfl)

/-! ## Parameters -/

theorem dpe_translate_id (P : Params) (htf : P.translateFrom = []) (c : Nat) : P.translate c = c := by
  unfold Params.translate; rw [htf]; rfl

theorem dpe_map_translate (P : Params) (htf : P.translateFrom = []) (s : List Nat) :
    s.map P.translate = s := by
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left (fun c _ => dpe_translate_id P htf c)

theorem dpe_classify_eq (P : Params) (htf : P.translateFrom = []) (c : Nat) :
    P.classify c = P.classifyBase c := by
  unfold Params.classify; rw [dpe_translate_id P htf]

theorem dpe_symlt (P : Params) (htf : P.translateFrom = []) (hsl : P.symbols.length ≤ 2 ^ P.bit)
    (c v : Nat) (h : P.classify c = .symbol v) : v < 2 ^ P.bit := by
  rw [dpe_classify_eq P htf] at h
  unfold Params.classifyBase at h
  cases hi : indexOf? P.symbols c with
  | some w =>
    rw [hi] at h; simp only [CharClass.symbol.injEq] at h; subst h
    obtain ⟨hw, _⟩ := indexOf_some hi; omega
  | none =>
    rw [hi] at h; simp only at h
    split at h
    · cases h
    · split at h <;> cases h

/-- The values-table digits of a padded ignore-free or ignoring encoding without translation. -/
theorem dpe_rel_of_class (P : Params) (p : Nat) (hpad : P.pad = some p) (htf : P.translateFrom = [])
    (hb2 : P.bit ≤ 6) (hsl : P.symbols.length ≤ 2 ^ P.bit) (hpns : indexOf? P.symbols p = none)
    (f : Nat → Nat) (hf : ∀ c < 256, f c = classByte (P.classify c)) : dpe_Rel P.bit P.symbols p f := by
  have h64 : 2 ^ P.bit ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2; simpa using this
  refine ⟨hpns, fun c hc => ⟨fun v hv => ?_, fun hv => ?_⟩⟩
  · have hcl : P.classify c = .symbol v := by
      rw [dpe_classify_eq P htf]; unfold Params.classifyBase; rw [hv]
    rw [hf c hc, hcl]
    exact ⟨rfl, by obtain ⟨hw, _⟩ := indexOf_some hv; omega⟩
  · rw [hf c hc, dpe_classify_eq P htf]
    unfold Params.classifyBase
    rw [hv, hpad]
    simp only []
    by_cases hcp : p = c
    · subst hcp; simp [classByte]; omega
    · rw [if_neg (by simp [hcp])]
      have hcp' : ¬ c = p := fun h => hcp h.symm
      split <;> simp [classByte, hcp'] <;> omega

theorem dpe_pad_not_symbol (P : Params) (p : Nat) (htf : P.translateFrom = []) (hb2 : P.bit ≤ 6)
    (hsl : P.symbols.length ≤ 2 ^ P.bit) (hp : classByte (P.classify p) = 130) :
    indexOf? P.symbols p = none := by
  have h64 : 2 ^ P.bit ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2; simpa using this
  cases hi : indexOf? P.symbols p with
  | none => rfl
  | some v =>
    have hcl : P.classify p = .symbol v := by
      rw [dpe_classify_eq P htf]; unfold Params.classifyBase; rw [hi]
    rw [hcl] at hp
    have := dpe_symlt P htf hsl p v hcl
    simp [classByte] at hp; omega

theorem dpe_class_of_digit (P : Params) (htf : P.translateFrom = []) (hsl : P.symbols.length ≤ 2 ^ P.bit)
    (hb2 : P.bit ≤ 6) (f : Nat → Nat) (hf : ∀ c < 256, f c = classByte (P.classify c)) (c : Nat)
    (hc : c < 256) :
    (f c = 130 → P.classify c = .padding) ∧ (2 ^ P.bit ≤ f c → ∀ v, P.classify c ≠ .symbol v) ∧
    (f c < 2 ^ P.bit → ∃ v, P.classify c = .symbol v) := by
  have h64 : 2 ^ P.bit ≤ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb2; simpa using this
  have hsym := dpe_symlt P htf hsl c
  rw [hf c hc]
  refine ⟨fun h => ?_, fun h v hv => ?_, fun h => ?_⟩
  · cases hcl : P.classify c with
    | symbol v => rw [hcl] at h; have := hsym v hcl; simp [classByte] at h; omega
    | padding => rfl
    | ignored => rw [hcl] at h; simp [classByte] at h
    | invalid => rw [hcl] at h; simp [classByte] at h
  · rw [hv] at h; have := hsym v hv; simp [classByte] at h; omega
  · cases hcl : P.classify c with
    | symbol v => exact ⟨v, rfl⟩
    | padding => rw [hcl] at h; simp [classByte] at h; omega
    | ignored => rw [hcl] at h; simp [classByte] at h; omega
    | invalid => rw [hcl] at h; simp [classByte] at h; omega

/-- Specification and actual behaviour accept the same inputs with the same output. -/
theorem dpe_agreeP (P : Params) (s x : List Nat) : P.decode s = .ok x ↔ dpe_actualP P s = .ok x :=
  dpe_decode_agree _ _ _ _ _ _ x

/-! ## `decode_mut_adapted` for padded ignore-free tables -/

theorem dpe_decode_mut_generic {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (hplain : plainPadded P = true) (hctb : P.ctbEff = true)
    (input output : Slice Std.U8) (hl : input.length ≤ Usize.max / 8)
    (hdl : P.decodeLen input.length = .ok output.length) :
    adapted.Encoding.decode_mut_adapted e input output ⦃ res =>
      dpe_padPost P.bit P.msb true ((vals input).map (cdig P)) (input.length / decLen P.bit) res ⦄ := by
  have h1 := F.bit_lo; have h2 := F.bit_hi
  simp only [plainPadded, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hplain
  obtain ⟨⟨⟨pv, hpad⟩, hwr⟩, hign⟩ := hplain
  have hig : P.ignored = [] := by simp [Params.ignored, hign, hwr]
  have hilv : input.len.val = input.length := by simp [Slice.len, Slice.length]
  have hdiv : input.length % decLen P.bit = 0 := by
    unfold Params.decodeLen at hdl
    simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false] at hdl
    by_contra h; simp [h] at hdl
  have ho : output.length = input.length / decLen P.bit * encLen P.bit := by
    unfold Params.decodeLen at hdl
    simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false, hdiv, ite_true,
      LenResult.ok.injEq] at hdl
    exact hdl.symm
  unfold adapted.Encoding.decode_mut_adapted
  apply WP.spec_bind (decode_len_generic F input.len (by rw [hilv]; exact hl)); intro r hr
  unfold Params.decodeLen at hr
  simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false, hilv, hdiv, ite_true] at hr
  cases r with
  | Err _ => simp [lenRel] at hr
  | Ok n =>
    simp only [lenRel] at hr
    have hn : n = Slice.len output := by
      apply UScalar.eq_of_val_eq; rw [hr]; simp [Slice.len, Slice.length, ho]
    simp only [adapted.ok_eq_a, hn, decide_true, bind_ok, massert, ite_true]
    apply WP.spec_bind F.bit_spec; intro b hb
    apply WP.spec_bind (dispatch_bit_spec b (by omega) (by omega)); intro b2 hb2; rw [hb2]
    apply WP.spec_bind F.msb_spec; intro m hm
    apply WP.spec_bind F.pad_spec; intro o ho'
    rw [hpad] at ho'
    have hos : core.option.Option.is_some o = true := by cases o <;> simp_all
    apply WP.spec_bind F.has_ignore_spec; intro hi hhi
    have hif : hi = false := by rw [hhi]; simp [tableTail, hwr, hig]
    apply WP.spec_bind F.ctb_spec; intro c hc
    apply WP.spec_bind F.val_a_spec; intro vt hvt
    rw [hos, hif]
    unfold adapted.decode_wrap_mut_a
    rw [if_neg (by decide)]
    rw [hc, hctb]
    have hdig : digits vt input = (vals input).map (cdig P) := by
      unfold digits; apply List.map_congr_left; intro x hx; unfold vtf cdig
      exact hvt x (vals_lt input x hx)
    have := dpe_decode_pad_mut_a b m true vt (by omega) (by omega)
      (dpe_baseSpec_true b m vt (by omega) (by omega)) input output (by rw [hb]; exact hdiv)
      (by rw [hb]; exact ho) hl
    rw [hdig, hb, hm] at this
    exact this

/-- C-DEC-MUT-OK, its converse, C-DEC-ERR-POS (weak form), C-DEC-PARTIAL and the ACTUAL
C-DEC-MUT-ERR behaviour (`dpe_actualP`, not the specification) for one run. -/
def dpe_decSpec (P : Params) (input : List Nat) (outLen : Nat)
    (res : core.result.Result Std.Usize DecodePartial × Slice Std.U8) : Prop :=
  (∀ x, P.decode input = .ok x → ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧
    n.val = x.length ∧ n.val ≤ outLen ∧ (vals res.2).take n.val = x) ∧
  (∀ n : Std.Usize, res.1 = core.result.Result.Ok n →
    ∃ x, P.decode input = .ok x ∧ n.val = x.length ∧ (vals res.2).take n.val = x) ∧
  ((∃ p : DecodePartial, res.1 = core.result.Result.Err p) ↔ ∃ k q, P.decode input = .err k q) ∧
  (∀ p : DecodePartial, res.1 = core.result.Result.Err p →
    dpe_actualP P input = .err (kindOf p.error.kind) p.error.position.val ∧
    p.error.kind ≠ DecodeKind.Length ∧
    p.error.position.val < input.length ∧
    (p.error.kind = .Symbol → ∀ v, P.classify (input.getD p.error.position.val 0) ≠ .symbol v) ∧
    (p.error.kind = .Trailing →
      (∃ v, P.classify (input.getD p.error.position.val 0) = .symbol v) ∧ P.ctbEff = true) ∧
    (p.error.kind = .Padding → P.classify (input.getD p.error.position.val 0) = .padding) ∧
    (p.error.kind = .Length → P.ignored ≠ []) ∧
    p.read.val ≤ p.error.position.val ∧
    (∃ m', P.decodeLen p.read.val = .ok m' ∧ p.written.val ≤ m') ∧
    P.decodeOpt (input.take p.read.val) = some ((vals res.2).take p.written.val))

theorem dpe_decode_mut_spec {e : Slice Std.U8} {P : Params} (F : Facts e P)
    (hplain : plainPadded P = true) (hpok : padOk P = true) (htf : P.translateFrom = [])
    (hsl : P.symbols.length ≤ 2 ^ P.bit) (hctb : P.ctbEff = true)
    (input output : Slice Std.U8) (hl : input.length ≤ Usize.max / 8)
    (hdl : P.decodeLen input.length = .ok output.length) :
    ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
      dpe_decSpec P (vals input) output.length res := by
  obtain ⟨res, hres, hpost⟩ := spec_result_ok (dpe_decode_mut_generic F hplain hctb input output hl hdl)
  refine ⟨res, hres, ?_⟩
  have h1 := F.bit_lo; have h2 := F.bit_hi
  have hplain' := hplain
  simp only [plainPadded, Bool.and_eq_true, Option.isSome_iff_exists, Option.isNone_iff_eq_none,
    List.isEmpty_iff] at hplain'
  obtain ⟨⟨⟨pv, hpad⟩, hwr⟩, hign⟩ := hplain'
  have hig : P.ignored = [] := by simp [Params.ignored, hign, hwr]
  have hdiv : input.length % decLen P.bit = 0 := by
    unfold Params.decodeLen at hdl
    simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false] at hdl
    by_contra h; simp [h] at hdl
  have ho : output.length = input.length / decLen P.bit * encLen P.bit := by
    unfold Params.decodeLen at hdl
    simp only [hpad, hig, List.isEmpty_nil, not_true_eq_false, or_false, hdiv, ite_true,
      LenResult.ok.injEq] at hdl
    exact hdl.symm
  have hpv : classByte (P.classify pv) = 130 := by
    simp only [padOk, hpad, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpok; exact hpok.2
  have hpns := dpe_pad_not_symbol P pv htf h2 hsl hpv
  have hr := dpe_rel_of_class P pv hpad htf h2 hsl hpns (cdig P) (fun c _ => rfl)
  have hPdec : ∀ s, P.decode s = decode P.bit P.msb P.symbols (some pv) true s := by
    intro s; unfold Params.decode; rw [hpad, hctb, dpe_map_translate P htf]
  have hPact : ∀ s, dpe_actualP P s = dpe_actual P.bit P.msb P.symbols (some pv) true s := by
    intro s; unfold dpe_actualP; rw [hpad, hctb, dpe_map_translate P htf]
  have hsl' : (vals input).length = input.length := vals_length input
  obtain ⟨s1, s2, s3, s4⟩ := dpe_post_spec P.bit P.msb P.symbols pv true (cdig P) h1 h2 hr (vals input)
    (vals_lt input) (by rw [hsl']; exact hdiv) res (by rw [hsl']; exact hpost)
  have hgetD_lt : ∀ j, (vals input).getD j 0 < 256 := by
    intro j
    by_cases hj : j < (vals input).length
    · rw [List.getD_eq_getElem _ _ hj]; exact vals_lt input _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; decide
  refine ⟨fun x hx => ?_, fun n hn => ?_, ⟨fun ⟨pt, hpt⟩ => ?_, fun ⟨k, q, hkq⟩ => ?_⟩, fun pt hpt => ?_⟩
  · rw [hPdec] at hx
    obtain ⟨n, hn, hnx, hxl, htk⟩ := s1 x hx
    exact ⟨n, hn, hnx, by rw [hnx, ho, ← hsl']; exact hxl, by rw [hnx]; exact htk⟩
  · obtain ⟨x, hx, hnx, htk⟩ := s2 n hn
    exact ⟨x, by rw [hPdec]; exact hx, hnx, htk⟩
  · obtain ⟨⟨k, q, hkq⟩, _⟩ := s4 pt hpt
    exact ⟨k, q, by rw [hPdec]; exact hkq⟩
  · rw [hPdec] at hkq; exact s3 k q hkq
  · obtain ⟨_, hact, hnl, hrm, hrp, _, hrl, ⟨o, hdo, hwo, hol, htk⟩, _, hpad', hsym', htr'⟩ := s4 pt hpt
    have hcl := dpe_class_of_digit P htf hsl h2 (cdig P) (fun c _ => rfl)
      ((vals input).getD pt.error.position.val 0) (hgetD_lt _)
    refine ⟨by rw [hPact]; exact hact, hnl, by omega, fun hk => hcl.2.1 (hsym' hk),
      fun hk => ⟨hcl.2.2 (htr' hk).1, hctb⟩, fun hk => hcl.1 (hpad' hk), fun hk => absurd hk hnl, hrp,
      ⟨pt.read.val / decLen P.bit * encLen P.bit, ?_, by rw [hwo]; exact hol⟩, ?_⟩
    · unfold Params.decodeLen; simp [hpad, hig, hrm]
    · rw [decodeOpt_plain P hig, hPdec, hdo, hwo, htk]

/-! ## The four padded constants -/

set_option maxRecDepth 100000 in
theorem dpe_pad_consts_facts : (consts.map Prod.snd).all (fun P => !plainPadded P ||
    (padOk P && P.translateFrom.isEmpty && decide (P.symbols.length ≤ 2 ^ P.bit) && P.ctbEff)) = true := by
  decide +kernel

theorem dpe_pad_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧ Facts e p.2 ∧
    padOk p.2 = true ∧ p.2.translateFrom = [] ∧ p.2.symbols.length ≤ 2 ^ p.2.bit ∧ p.2.ctbEff = true := by
  intro p hp hplain
  obtain ⟨e, he, hv⟩ := consts_valid p hp
  have := dpe_pad_consts_facts
  simp only [List.all_eq_true, List.mem_map] at this
  have h := this p.2 ⟨p, hp, rfl⟩
  rw [hplain] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨e, he, facts_of_valid hv, h1, h2, h3, h4⟩

/-- All decode contracts on arbitrary input (adapted body) for BASE32, BASE32HEX, BASE64 and
BASE64URL, bundled as `dpe_decSpec`. -/
theorem dpe_decode_mut_spec_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok output.length →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        dpe_decSpec p.2 (vals input) output.length res := by
  intro p hp hplain
  obtain ⟨e, he, F, hpok, htf, hsl, hctb⟩ := dpe_pad_consts p hp hplain
  exact ⟨e, he, fun input output hl hdl => dpe_decode_mut_spec F hplain hpok htf hsl hctb input output hl hdl⟩

/-- C-DEC-MUT-OK on arbitrary input (adapted body) for BASE32, BASE32HEX, BASE64 and BASE64URL. -/
theorem dpe_decode_mut_ok_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∀ x, p.2.decode (vals input) = .ok x →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ n : Std.Usize, res.1 = core.result.Result.Ok n ∧ n.val = x.length ∧ n.val ≤ m ∧
          (vals res.2).take n.val = x := by
  intro p hp hplain
  obtain ⟨e, he, hs⟩ := dpe_decode_mut_spec_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho x hx => ?_⟩
  subst ho
  obtain ⟨res, hres, hspec⟩ := hs input output hl hdl
  exact ⟨res, hres, hspec.1 x hx⟩

/-- Converse of C-DEC-MUT-OK (adapted body) for BASE32, BASE32HEX, BASE64 and BASE64URL: an `Ok n`
result means the model accepts the input with an output of length `n`, which is the output
prefix. -/
theorem dpe_decode_mut_ok_conv_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∀ n : Std.Usize, res.1 = core.result.Result.Ok n →
          ∃ x, p.2.decode (vals input) = .ok x ∧ n.val = x.length ∧ (vals res.2).take n.val = x := by
  intro p hp hplain
  obtain ⟨e, he, hs⟩ := dpe_decode_mut_spec_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho => ?_⟩
  subst ho
  obtain ⟨res, hres, hspec⟩ := hs input output hl hdl
  exact ⟨res, hres, hspec.2.1⟩

/-- C-DEC-ERR-POS, weak form (adapted body), for BASE32, BASE32HEX, BASE64 and BASE64URL. -/
theorem dpe_decode_mut_err_pos_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ((∃ pe : DecodePartial, res.1 = core.result.Result.Err pe) ↔
          ∃ k q, p.2.decode (vals input) = .err k q) ∧
        ∀ pe : DecodePartial, res.1 = core.result.Result.Err pe →
          pe.error.position.val < input.length ∧
          (pe.error.kind = .Symbol →
            ∀ v, p.2.classify ((vals input).getD pe.error.position.val 0) ≠ .symbol v) ∧
          (pe.error.kind = .Trailing →
            (∃ v, p.2.classify ((vals input).getD pe.error.position.val 0) = .symbol v) ∧
              p.2.ctbEff = true) ∧
          (pe.error.kind = .Padding →
            p.2.classify ((vals input).getD pe.error.position.val 0) = .padding) ∧
          (pe.error.kind = .Length → p.2.ignored ≠ []) := by
  intro p hp hplain
  obtain ⟨e, he, hs⟩ := dpe_decode_mut_spec_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho => ?_⟩
  subst ho
  obtain ⟨res, hres, _, _, hiff, herr⟩ := hs input output hl hdl
  refine ⟨res, hres, hiff, fun pe hpe => ?_⟩
  obtain ⟨_, _, h1, h2, h3, h4, h5, _⟩ := herr pe hpe
  exact ⟨by rw [← vals_length]; exact h1, h2, h3, h4, h5⟩

/-- C-DEC-PARTIAL (adapted body) for BASE32, BASE32HEX, BASE64 and BASE64URL. -/
theorem dpe_decode_mut_partial_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∀ pe : DecodePartial, res.1 = core.result.Result.Err pe →
          pe.read.val ≤ pe.error.position.val ∧
          (∃ m', p.2.decodeLen pe.read.val = .ok m' ∧ pe.written.val ≤ m') ∧
          p.2.decodeOpt ((vals input).take pe.read.val) = some ((vals res.2).take pe.written.val) := by
  intro p hp hplain
  obtain ⟨e, he, hs⟩ := dpe_decode_mut_spec_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho => ?_⟩
  subst ho
  obtain ⟨res, hres, _, _, _, herr⟩ := hs input output hl hdl
  refine ⟨res, hres, fun pe hpe => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, h6, h7, h8⟩ := herr pe hpe
  exact ⟨h6, h7, h8⟩

/-- C-DEC-MUT-ERR, ACTUAL BEHAVIOUR (not the specification; the strong form is refuted by
DE-002): for BASE32, BASE32HEX, BASE64 and BASE64URL, the decoder fails exactly when the
specification model fails, and its error kind and position are those of `dpe_actualP`, the
model with the padding-length check before the symbol check inside a block. The kind is never
`Length`. -/
theorem dpe_decode_mut_err_actual_consts : ∀ p ∈ consts, plainPadded p.2 = true → ∃ e, p.1 = ok e ∧
    ∀ (input output : Slice Std.U8) (m : Nat), input.length ≤ Usize.max / 8 →
      p.2.decodeLen input.length = .ok m → output.length = m →
      ∀ k q, dpe_actualP p.2 (vals input) = .err k q →
      (∃ k' q', p.2.decode (vals input) = .err k' q') ∧
      ∃ res, adapted.Encoding.decode_mut_adapted e input output = ok res ∧
        ∃ pe : DecodePartial, res.1 = core.result.Result.Err pe ∧
          pe.error.position.val = q ∧ kindOf pe.error.kind = k ∧ k ≠ .length := by
  intro p hp hplain
  obtain ⟨e, he, hs⟩ := dpe_decode_mut_spec_consts p hp hplain
  refine ⟨e, he, fun input output m hl hdl ho k q hkq => ?_⟩
  subst ho
  have hdec : ∃ k' q', p.2.decode (vals input) = .err k' q' :=
    dpe_not_ok_err _ (fun o h => by have := (dpe_agreeP p.2 _ o).mp h; rw [hkq] at this; cases this)
  refine ⟨hdec, ?_⟩
  obtain ⟨res, hres, _, _, hiff, herr⟩ := hs input output hl hdl
  obtain ⟨pe, hpe⟩ := hiff.mpr hdec
  obtain ⟨hact, hnl, _⟩ := herr pe hpe
  rw [hkq] at hact
  simp only [DecodeResult.err.injEq] at hact
  obtain ⟨rfl, rfl⟩ := hact
  refine ⟨res, hres, pe, hpe, rfl, rfl, fun h => hnl ?_⟩
  cases hk : pe.error.kind <;> rw [hk] at h <;> first | rfl | cases h

/-- DE-002 seen through the actual behaviour: on `"!==="` with BASE64, the actual behaviour is a
`Padding` error at position 1 (the code), while the specification gives `Symbol` at 0. -/
theorem dpe_de002_actual : dpe_actualP DataEncodingSpec.BASE64 de002Input = .err .padding 1 := by
  decide

end DataEncodingProofs
