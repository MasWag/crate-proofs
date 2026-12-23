/-
  Model lemma M-DEC-CANON-PAD (pure Lean, about SpecModel.lean): for a padded, translation-free,
  ignore-free encoding with checked trailing bits, a successful decode of an input whose padding
  character occurs only in its last block is the encoding of the decoded bytes.
-/
import Proofs.DecodeErrMath

namespace DataEncodingProofs
open DataEncodingSpec

/-! ## List helpers -/

theorem rfc_seqBlocks_ok : ∀ (rs : List DecodeResult) (x : List Nat), seqBlocks rs = .ok x →
    ∃ xs : List (List Nat), rs = xs.map DecodeResult.ok ∧ x = xs.flatten := by
  intro rs
  induction rs with
  | nil => intro x h; simp only [seqBlocks, DecodeResult.ok.injEq] at h; exact ⟨[], rfl, by simp [h]⟩
  | cons r rest ih =>
    intro x h
    cases r with
    | err k i => simp [seqBlocks] at h
    | ok o =>
      simp only [seqBlocks] at h
      cases hr : seqBlocks rest with
      | ok o' =>
        rw [hr] at h
        simp only [DecodeResult.ok.injEq] at h
        obtain ⟨xs, hxs, hx⟩ := ih o' hr
        exact ⟨o :: xs, by simp [hxs], by simp [← h, hx]⟩
      | err k i => rw [hr] at h; simp at h

theorem rfc_drop_countTrailing (p : Nat) (l : List Nat) :
    l.drop (l.length - countTrailing p l) = List.replicate (countTrailing p l) p := by
  unfold countTrailing
  have hsplit := List.takeWhile_append_dropWhile (p := (· == p)) (l := l.reverse)
  generalize hT : l.reverse.takeWhile (· == p) = T at hsplit
  generalize hD : l.reverse.dropWhile (· == p) = D at hsplit
  have hT' : ∀ c ∈ T, c = p := by
    intro c hc
    have hall : (l.reverse.takeWhile (· == p)).all (· == p) = true := List.all_takeWhile
    rw [hT, List.all_eq_true] at hall
    simpa using hall c hc
  have hl : l = D.reverse ++ T.reverse := by
    rw [← List.reverse_append, hsplit, List.reverse_reverse]
  have hlen : l.length - T.length = D.reverse.length := by
    rw [hl]; simp
  rw [hlen]
  conv_lhs => rw [hl]
  rw [List.drop_left]
  rw [List.eq_replicate_iff]
  refine ⟨by simp, ?_⟩
  intro c hc
  exact hT' c (List.mem_reverse.mp hc)

theorem rfc_countTrailing_zero (p : Nat) (l : List Nat) (h : ∀ c ∈ l, c ≠ p) : countTrailing p l = 0 := by
  unfold countTrailing
  cases hr : l.reverse with
  | nil => rfl
  | cons a t =>
    have ha : a ∈ l := by rw [← List.mem_reverse, hr]; simp
    have := h a ha
    simp [List.takeWhile_cons, this]

theorem rfc_countTrailing_le (p : Nat) (l : List Nat) : countTrailing p l ≤ l.length := by
  unfold countTrailing
  have h := List.takeWhile_append_dropWhile (p := (· == p)) (l := l.reverse)
  have := congrArg List.length h
  simp only [List.length_append, List.length_reverse] at this
  omega

/-- Chunks of a concatenation whose pieces are full except the last, nonempty one. -/
theorem rfc_chunks_flatten (n : Nat) (hn : 1 ≤ n) : ∀ G : List (List Nat),
    (∀ i (hi : i < G.length), i + 1 < G.length → G[i].length = n) →
    (∀ g ∈ G, 1 ≤ g.length ∧ g.length ≤ n) → chunks n G.flatten = G := by
  intro G
  induction G with
  | nil => intro _ _; rfl
  | cons g G ih =>
    intro hfull hall
    cases G with
    | nil =>
      have := hall g (by simp)
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact chunks_single n g (by intro h; rw [h] at this; simp at this) this.2
    | cons g' G' =>
      have hg : g.length = n := hfull 0 (by simp) (by simp)
      rw [List.flatten_cons, chunks_append n hn _ _ hg]
      congr 1
      apply ih
      · intro i hi hi1
        have := hfull (i + 1) (by simp at hi ⊢; omega) (by simp at hi1 ⊢; omega)
        simpa using this
      · intro g'' hg''; exact hall g'' (by simp at hg'' ⊢; tauto)

theorem rfc_flatten_blocks (d : Nat) : ∀ (N : Nat) (s : List Nat), s.length = N * d →
    ((List.range N).map (fun k => (s.drop (k * d)).take d)).flatten = s := by
  intro N
  induction N with
  | zero => intro s hs; simp at hs; simp [hs]
  | succ N ih =>
    intro s hs
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    have h := ih (s.drop d) (by simp; rw [Nat.succ_mul] at hs; omega)
    have heq : ((fun k => (s.drop (k * d)).take d) ∘ Nat.succ) =
        (fun k => ((s.drop d).drop (k * d)).take d) := by
      funext k; simp only [Function.comp, List.drop_drop, Nat.succ_mul]; congr 2; omega
    rw [heq, h]
    simp

/-! ## One padded block -/

/-- A block that `decodePadBlock` accepts (with the trailing check enabled) is the padded block
encoding of its output; the output has between 1 and `encLen b` bytes, and exactly `encLen b`
when the block contains no padding character. -/
theorem rfc_block_ok (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ 6) (msb : Bool) (symbols : List Nat)
    (hsym : symbols.length ≤ 2 ^ b) (p : Nat) (blk : List Nat) (hbl : blk.length = decLen b)
    (off : Nat) (o : List Nat) (h : decodePadBlock b msb symbols true p blk off = .ok o) :
    encodeBlock b msb symbols o ++
        List.replicate (decLen b - (encodeBlock b msb symbols o).length) p = blk ∧
      1 ≤ o.length ∧ o.length ≤ encLen b ∧ ((∀ c ∈ blk, c ≠ p) → o.length = encLen b) := by
  have hsz := block_sizes b hb1 hb2
  have hct := rfc_countTrailing_le p blk
  unfold decodePadBlock at h
  simp only at h
  generalize hc : countTrailing p blk = c at h hct
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · rename_i hLv
      simp only [not_or, Decidable.not_not] at hLv
      obtain ⟨hL0, hvalid⟩ := hLv
      rw [spec_findIdx_eq] at hf
      rw [decodeRun_eq, hf] at h
      simp only [Bool.true_and] at h
      split at h
      · cases h
      · rename_i hany
        simp only [DecodeResult.ok.injEq] at h
        subst h
        set L := blk.length - c with hLdef
        have hdl : (blk.take L).length = L := by simp; omega
        have hsome : ∀ x ∈ blk.take L, ∃ v, indexOf? symbols x = some v := by
          intro x hx
          have := List.findIdx?_eq_none_iff.mp hf x hx
          cases h' : indexOf? symbols x with
          | none => rw [h'] at this; simp at this
          | some v => exact ⟨v, rfl⟩
        have hvs : ∀ v ∈ (blk.take L).map (mdig symbols), v < 2 ^ b := by
          intro v hv
          simp only [List.mem_map] at hv
          obtain ⟨x, hx, rfl⟩ := hv
          obtain ⟨w, hw⟩ := hsome x hx
          obtain ⟨hwl, _⟩ := indexOf_some hw
          simp only [mdig, hw, Option.getD_some]; omega
        have hval : ((blk.take L).map (mdig symbols)).length * b % 8 < b := by
          rw [List.length_map, hdl]; simpa [validUnpadLen] using hvalid
        have henc := bytesD_encode b hb1 hb2 msb _ hvs hval (by simpa using hany) symbols
        obtain ⟨he1, he2, he3⟩ := henc
        rw [List.length_map, hdl] at he2
        have hmapid : ((blk.take L).map (mdig symbols)).map (fun v => symbols.getD v 0) = blk.take L := by
          rw [List.map_map]
          conv_rhs => rw [← List.map_id (blk.take L)]
          apply List.map_congr_left
          intro x hx
          obtain ⟨w, hw⟩ := hsome x hx
          simp only [Function.comp, mdig, hw, Option.getD_some, id]
          exact indexOf_getD hw
        have hLd : L ≤ decLen b := by omega
        have hole : L * b / 8 ≤ encLen b := by
          have : L * b ≤ decLen b * b := Nat.mul_le_mul_right _ hLd
          rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
          rw [Nat.mul_comm (decLen b) b, ← hsz.1] at this; omega
        have hblk : encodeBlock b msb symbols (bytesD b msb ((blk.take L).map (mdig symbols))) =
            blk.take L := by
          rw [← encode_none_short b hb1 hb2 msb symbols _ (by rw [he2]; exact hole), he1, hmapid]
        have hge : 1 ≤ L * b / 8 := by
          have hLb : b ≤ L * b := Nat.le_mul_of_pos_left _ (by omega)
          rw [Nat.le_div_iff_mul_le (by decide)]
          rcases Nat.lt_or_ge (L * b) 8 with h8 | h8
          · simp only [validUnpadLen, decide_eq_true_eq] at hvalid
            rw [Nat.mod_eq_of_lt h8] at hvalid; omega
          · omega
        refine ⟨?_, by rw [he2]; exact hge, by rw [he2]; exact hole, ?_⟩
        · rw [hblk, hdl]
          have hdrop := rfc_drop_countTrailing p blk
          rw [hc] at hdrop
          rw [show decLen b - L = c by omega, ← hdrop, show blk.length - c = L by omega,
            List.take_append_drop]
        · intro hnp
          have h0 : c = 0 := by rw [← hc]; exact rfc_countTrailing_zero p blk hnp
          rw [he2, show L = decLen b by omega, Nat.mul_comm, ← hsz.1]; simp

/-! ## M-DEC-CANON-PAD -/

/-- M-DEC-CANON-PAD. Padded `P` (`pad = some p`), trailing bits checked, no translation and no
ignored characters, with an alphabet of at most `2^bit` symbols (all standard constants have
exactly `2^bit`): if `P.decode s = .ok x` and the padding character occurs in `s` only within
its last `decLen` block, then `P.encode x = s`. -/
theorem m_dec_canon_pad (P : Params) (p : Nat) (hb1 : 1 ≤ P.bit) (hb2 : P.bit ≤ 6)
    (hsym : P.symbols.length ≤ 2 ^ P.bit) (hpad : P.pad = some p) (hctb : P.ctbEff = true)
    (htf : P.translateFrom = []) (hig : P.ignored = []) (s x : List Nat)
    (hlast : ∀ c ∈ s.take (s.length - decLen P.bit), c ≠ p)
    (h : P.decode s = .ok x) : P.encode x = s := by
  have hsz := block_sizes P.bit hb1 hb2
  set b := P.bit with hbdef
  set d := decLen b with hd
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · have := hsz.1; rw [h0, Nat.mul_zero] at this; omega
    · exact h0
  have htr : ∀ c, P.translate c = c := by
    intro c; unfold Params.translate; rw [htf]; rfl
  have hmap : s.map P.translate = s := by
    conv_rhs => rw [← List.map_id s]
    exact List.map_congr_left (fun c _ => htr c)
  unfold Params.decode DataEncodingSpec.decode at h
  rw [hmap, hctb, hpad] at h
  simp only at h
  split at h
  · rename_i hmod
    set N := s.length / d with hN
    have hsN : s.length = N * d := by
      have h1 := Nat.div_add_mod s.length d
      have h2 : s.length % d = 0 := hmod
      rw [Nat.mul_comm] at h1; omega
    obtain ⟨xs, hxs, hx⟩ := rfc_seqBlocks_ok _ x h
    have hxl : xs.length = N := by
      have := congrArg List.length hxs; simp at this; omega
    have hblock : ∀ k (hk : k < xs.length), decodePadBlock b P.msb P.symbols true p
        ((s.drop (k * d)).take d) (k * d) = .ok xs[k] := by
      intro k hk
      have := congrArg (fun l => l[k]?) hxs
      simp only [List.getElem?_map, List.getElem?_range (show k < N by omega),
        List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at this
      exact this
    have hblen : ∀ k, k < N → ((s.drop (k * d)).take d).length = d := by
      intro k hk
      have : (k + 1) * d ≤ N * d := Nat.mul_le_mul_right _ hk
      rw [Nat.succ_mul] at this
      simp; omega
    have hbo := fun k (hk : k < xs.length) =>
      rfc_block_ok b hb1 hb2 P.msb P.symbols hsym p _ (hblen k (by omega)) _ _ (hblock k hk)
    -- the encoder chunks `x` back into the blocks `xs`
    have hchunks : chunks (encLen b) x = xs := by
      rw [hx]
      apply rfc_chunks_flatten (encLen b) hsz.2.1
      · intro i hi hi1
        apply (hbo i hi).2.2.2
        intro c hc
        apply hlast
        have hle : (i + 1) * d ≤ s.length - d := by
          have : (i + 2) * d ≤ N * d := Nat.mul_le_mul_right _ (by omega)
          rw [show (i + 2) * d = (i + 1) * d + d by ring] at this; omega
        have hti : ((s.drop (i * d)).take d) = (((s.take (s.length - d)).drop (i * d)).take d) := by
          rw [List.drop_take, List.take_take]
          congr 1; rw [Nat.succ_mul] at hle; omega
        rw [hti] at hc
        exact List.mem_of_mem_drop (List.mem_of_mem_take hc)
      · intro g hg
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
        exact ⟨(hbo k hk).2.1, (hbo k hk).2.2.1⟩
    have hencP : P.encode x = DataEncodingSpec.encode b P.msb P.symbols (some p) x := by
      unfold Params.encode
      rw [hpad]
      cases hw : P.wrap with
      | none => simp [hw]
      | some ws =>
        obtain ⟨w, sep⟩ := ws
        have hsep : sep = [] := by
          have := hig; unfold Params.ignored at this; rw [hw] at this; simp at this; exact this.2
        simp [hw, DataEncodingSpec.wrap, hsep]
    rw [hencP]
    unfold DataEncodingSpec.encode
    rw [hchunks]
    conv_rhs => rw [← rfc_flatten_blocks d N s hsN]
    rw [List.flatMap_def]
    congr 1
    apply List.ext_getElem
    · simp [hxl]
    · intro k h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact (hbo k (by simpa using h1)).1
  · cases h

end DataEncodingProofs
