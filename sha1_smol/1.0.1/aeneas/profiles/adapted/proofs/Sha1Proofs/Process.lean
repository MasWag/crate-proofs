/-
  Block compression of sha1_smol 1.0.1 (adapted body `Sha1State::process_adapted`):
  the word-parse loop and the core obligation `Sha1Proofs.process_correct`.
-/
import Sha1Proofs.Rounds

namespace Sha1Proofs.Process
open Aeneas Aeneas.Std Result ControlFlow WP
open sha1_smol Sha1Spec Sha1Proofs.Rounds

/-! ## Word parse loop -/

theorem spec_result_ok {α : Type _} {m : Result α} {p : α → Prop}
    (h : WP.spec m p) : ∃ out, m = .ok out ∧ p out := by
  cases m using Result.cases with
  | ret out => exact ⟨out, rfl, (WP.spec_ok out).mp h⟩
  | vis effect k => exact False.elim ((WP.spec_vis effect k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

theorem word_be (b0 b1 b2 b3 : BitVec 8) :
    b3.zeroExtend 32 ||| b2.zeroExtend 32 <<< 8 ||| b1.zeroExtend 32 <<< 16 ||| b0.zeroExtend 32 <<< 24
      = wordOfBytesBE b0 b1 b2 b3 := by
  unfold wordOfBytesBE
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  have g1 := BitVec.getLsbD_of_ge b1 (i - 16)
  have g2 := BitVec.getLsbD_of_ge b2 (i - 8)
  have g3 := BitVec.getLsbD_of_ge b3 i
  rcases (show i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ 24 ≤ i by omega) with h | h | h | h
  · simp [h, hi, show i < 16 by omega, show i < 24 by omega]
  · simp [hi, show ¬ i < 8 by omega, show i < 16 by omega, show i < 24 by omega,
      show i - 8 < 8 by omega, show i - 8 < 32 by omega, g3 (by omega)]
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show i < 24 by omega,
      show ¬ i - 8 < 8 by omega, show i - 16 < 32 by omega,
      show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega, g3 (by omega), g2 (by omega)]
  · simp [hi, show ¬ i < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega,
      show ¬ i - 8 < 8 by omega, show ¬ i - 8 - 8 < 8 by omega, show i - 24 < 32 by omega,
      show i - 8 - 8 - 8 = i - 24 by omega, g3 (by omega), g2 (by omega), g1 (by omega)]

theorem cast_u32_bv (x : U8) : (UScalar.cast UScalarTy.U32 x).bv = x.bv.zeroExtend 32 := rfl

/-- Big-endian word `j` of the block, read from the array. -/
def wordAt (block : Std.Array U8 64#usize) (j : Nat) : Word :=
  wordOfBytesBE (block.val[4*j]!).bv (block.val[4*j+1]!).bv (block.val[4*j+2]!).bv
    (block.val[4*j+3]!).bv

theorem body_spec (block : Std.Array U8 64#usize) (words : Std.Array U32 16#usize) (i : Usize)
    (hi : i.val < 16) :
    adapted.Sha1State.process_adapted_loop.body block words i ⦃ r =>
      ∃ w' i', r = .cont (w', i') ∧ i'.val = i.val + 1 ∧
        w'.val = words.val.set i.val ⟨wordAt block i.val⟩ ⦄ := by
  unfold adapted.Sha1State.process_adapted_loop.body
  have hlt : i < 16#usize := by scalar_tac
  simp only [hlt, ite_true]
  step*
  refine ⟨a, i18, rfl, i18_post, ?_⟩
  rw [a_post, Array.set_val_eq]
  congr 1
  apply (U32.eq_equiv_bv_eq _ _).2
  have hl : block.val.length = 64 := block.property
  rw [mk_bv, i17_post1, i13_post1, i8_post1, i16_post1, i12_post1, i7_post1, i3_post, i6_post,
    i11_post, i15_post]
  simp only [cast_u32_bv]
  rw [i2_post, i5_post, i10_post, i14_post, wordAt, ← word_be]
  rw [getElem!_pos block.val (4 * i.val) (by omega), getElem!_pos block.val (4 * i.val + 1) (by omega),
    getElem!_pos block.val (4 * i.val + 2) (by omega), getElem!_pos block.val (4 * i.val + 3) (by omega)]
  have e0 : off.val = 4 * i.val := by omega
  have e1 : i9.val = 4 * i.val + 1 := by omega
  have e2 : i4.val = 4 * i.val + 2 := by omega
  have e3 : i1.val = 4 * i.val + 3 := by omega
  simp only [e0, e1, e2, e3]

theorem body_done (block : Std.Array U8 64#usize) (words : Std.Array U32 16#usize) (i : Usize)
    (hi : ¬ i.val < 16) :
    adapted.Sha1State.process_adapted_loop.body block words i = ok (.done words) := by
  unfold adapted.Sha1State.process_adapted_loop.body
  have hlt : ¬ i < 16#usize := by scalar_tac
  simp only [hlt, ite_false]

theorem words_loop_spec' (block : Std.Array U8 64#usize) (words : Std.Array U32 16#usize) (i : Usize)
    (hi : i.val ≤ 16) (hw : ∀ j < i.val, words.val[j]? = some ⟨wordAt block j⟩) :
    adapted.Sha1State.process_adapted_loop block words i ⦃ out =>
      ∀ j < 16, out.val[j]? = some ⟨wordAt block j⟩ ⦄ := by
  unfold adapted.Sha1State.process_adapted_loop
  apply loop.spec_decr_nat (measure := fun p => 16 - p.2.val)
    (inv := fun p => p.2.val ≤ 16 ∧ ∀ j < p.2.val, p.1.val[j]? = some ⟨wordAt block j⟩)
  · rintro ⟨w, k⟩ ⟨hk, hwk⟩
    simp only at hk hwk ⊢
    by_cases hk16 : k.val < 16
    · obtain ⟨r, hr, w', k', rfl, hk', hw'⟩ := spec_result_ok (body_spec block w k hk16)
      rw [hr, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      have hlen : w.val.length = 16 := w.property
      rw [hw', List.getElem?_set]
      by_cases hjk : k.val = j
      · subst hjk; simp [hlen, hk16]
      · simp only [hjk, ite_false]
        exact hwk j (by omega)
    · rw [body_done block w k hk16, WP.spec_ok]
      intro j hj
      exact hwk j (by omega)
  · exact ⟨hi, hw⟩

theorem bytes_getD (block : Std.Array U8 64#usize) (k : Nat) (hk : k < 64) :
    (block.val.map (·.bv)).getD k 0 = (block.val[k]!).bv := by
  have hl : block.val.length = 64 := block.property
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, getElem!_pos block.val k (by omega),
    List.getElem?_eq_getElem (by omega)]
  rfl

/-- **Word parse.**  The index loop of `process_adapted` succeeds and fills `words` with the
    sixteen big-endian words of the block: `words[j] = wordOfBytesBE block[4j..4j+3]`,
    i.e. `words = blockWords block` (as words). -/
theorem words_loop_spec (block : Std.Array U8 64#usize) :
    ∃ words, adapted.Sha1State.process_adapted_loop block (Std.Array.repeat 16#usize 0#u32) 0#usize
        = ok words ∧ words.val.map (·.bv) = blockWords (block.val.map (·.bv)) := by
  obtain ⟨words, hok, hw⟩ := spec_result_ok (words_loop_spec' block (Std.Array.repeat 16#usize 0#u32)
    0#usize (by simp) (by simp))
  refine ⟨words, hok, ?_⟩
  have hlen : words.val.length = 16 := words.property
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 16
  · rw [List.getElem?_map, hw j hj, blockWords, List.getElem?_map, List.getElem?_range hj]
    simp only [Option.map_some]
    rw [bytes_getD block _ (by omega), bytes_getD block _ (by omega), bytes_getD block _ (by omega),
      bytes_getD block _ (by omega)]
    rfl
  · rw [List.getElem?_eq_none (by simp [hlen]; omega), List.getElem?_eq_none (by simp [blockWords_length]; omega)]


/-! ## Working variables after `4j` rounds -/

/-- The initial working variables `(H_0, …, H_4)`. -/
def initVars (H : HashValue) : Vars := { a := H.h0, b := H.h1, c := H.h2, d := H.h3, e := H.h4 }

/-- The working variables after FIPS rounds `0 … 4j-1`. -/
def V (bs : List Sha1Spec.Byte) (H : HashValue) (j : Nat) : Vars :=
  (List.range (4*j)).foldl (fun v t => round t ((schedule bs).getD t 0) v) (initVars H)

theorem V_succ (bs : List Sha1Spec.Byte) (H : HashValue) (j : Nat) :
    V bs H (j+1) = round4 (4*j) (vq bs j) (V bs H j) := by
  unfold V
  rw [show 4*(j+1) = (4*j+3)+1 by omega, List.range_succ, show 4*j+3 = (4*j+2)+1 by omega,
    List.range_succ, show 4*j+2 = (4*j+1)+1 by omega, List.range_succ, List.range_succ]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, round4, vq, Nat.add_assoc]

theorem V_20 (bs : List Sha1Spec.Byte) (H : HashValue) :
    V bs H 20 = rounds (schedule bs) (initVars H) := rfl

/-! ## Groups of the straight-line body -/

theorem ofQuad_ex {m : Result simd.u32x4} {q : Quad} (h : m = ok (ofQuad q)) :
    ∃ r, m = ok r ∧ bv4 r = q := ⟨_, h, bv4_ofQuad q⟩

/-- Group 0: `sha1_first_add(e, v_0)` followed by `sha1_digest_round_x4(abcd, _, 0)`. -/
theorem group0 (bs : List Sha1Spec.Byte) (H : HashValue) (abcd w : simd.u32x4) (e : U32)
    (hv : bv4 abcd = abcdOf (V bs H 0)) (he : e.bv = (V bs H 0).e) (hw : bv4 w = vq bs 0) :
    ∃ ux h, sha1_first_add e w = ok ux ∧ sha1_digest_round_x4 abcd ux 0#i8 = ok h ∧
      bv4 h = abcdOf (V bs H 1) := by
  refine ⟨_, _, sha1_first_add_spec e w,
    round_x4_fips 0 rfl (by decide) 0#i8 rfl abcd _ (V bs H 0) (vq bs 0) hv ?_, ?_⟩
  · rw [bv4_ofQuad, he]
    have h0 : w.1.bv = (vq bs 0).1 := congrArg (·.1) hw
    have h1 : w.2.1.bv = (vq bs 0).2.1 := congrArg (·.2.1) hw
    have h2 : w.2.2.1.bv = (vq bs 0).2.2.1 := congrArg (·.2.2.1) hw
    have h3 : w.2.2.2.bv = (vq bs 0).2.2.2 := congrArg (·.2.2.2) hw
    rw [h0, h1, h2, h3, add_comm]
  · rw [bv4_ofQuad, V_succ]

/-- Group `j ≥ 1`: `sha1_first_half(h_{j-1}, v_j)` followed by
    `sha1_digest_round_x4(h_j, _, i)`. -/
theorem groupj (bs : List Sha1Spec.Byte) (H : HashValue) (j : Nat) (hj1 : 1 ≤ j) (hj : j < 20)
    (i : Std.I8) (hi : i.val = ((4 * j / 20 : Nat) : Int)) (hprev hcur w : simd.u32x4)
    (hp : bv4 hprev = abcdOf (V bs H (j-1))) (hc : bv4 hcur = abcdOf (V bs H j))
    (hw : bv4 w = vq bs j) :
    ∃ ux h, sha1_first_half hprev w = ok ux ∧ sha1_digest_round_x4 hcur ux i = ok h ∧
      bv4 h = abcdOf (V bs H (j+1)) := by
  refine ⟨_, _, sha1_first_half_spec hprev w,
    round_x4_fips (4*j) (by omega) (by omega) i hi hcur _ (V bs H j) (vq bs j) hc ?_, ?_⟩
  · rw [bv4_ofQuad]
    have he : ROTL 30 hprev.1.bv = (V bs H j).e := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hp0 : hprev.1.bv = (V bs H k).a := congrArg (·.1) hp
      rw [hp0, V_succ, round4_e]
    have h0 : w.1.bv = (vq bs j).1 := congrArg (·.1) hw
    have h1 : w.2.1.bv = (vq bs j).2.1 := congrArg (·.2.1) hw
    have h2 : w.2.2.1.bv = (vq bs j).2.2.1 := congrArg (·.2.2.1) hw
    have h3 : w.2.2.2.bv = (vq bs j).2.2.2 := congrArg (·.2.2.2) hw
    rw [he, h0, h1, h2, h3, add_comm]
  · rw [bv4_ofQuad, V_succ]

/-- Schedule group `4 ≤ k < 20`: `sha1msg1`, `^`, `sha1msg2`. -/
theorem msgk (bs : List Sha1Spec.Byte) (k : Nat) (h4 : 4 ≤ k) (h20 : k < 20)
    (A B C D : simd.u32x4) (hA : bv4 A = vq bs (k-4)) (hB : bv4 B = vq bs (k-3))
    (hC : bv4 C = vq bs (k-2)) (hD : bv4 D = vq bs (k-1)) :
    ∃ x y w, sha1msg1 A B = ok x ∧ simd.u32x4.Insts.CoreOpsBitBitXoru32x4u32x4.bitxor x C = ok y ∧
      sha1msg2 y D = ok w ∧ bv4 w = vq bs k := by
  refine ⟨_, _, _, sha1msg1_spec A B, u32x4_bitxor_spec _ C, sha1msg2_spec _ D, ?_⟩
  simp only [bv4_ofQuad, hA, hB, hC, hD]
  exact msgQ_schedule_step bs k h4 h20

/-! ## Reads -/

theorem index_ok {α : Type} {n : Usize} (a : Std.Array α n) (k : Usize) (x : α)
    (h : a.val[k.val]? = some x) : Std.Array.index_usize a k = ok x := by
  simp only [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, h]

theorem word_read (block : Std.Array U8 64#usize) (words : Std.Array U32 16#usize)
    (hw : words.val.map (·.bv) = blockWords (block.val.map (·.bv))) (k : Usize) (hk : k.val < 16) :
    ∃ x, Std.Array.index_usize words k = ok x ∧
      x.bv = (schedule (block.val.map (·.bv))).getD k.val 0 := by
  have hlen : words.val.length = 16 := words.property
  refine ⟨words.val[k.val], index_ok _ _ _ (List.getElem?_eq_getElem _), ?_⟩
  rw [schedule_lt16 _ _ hk, ← hw, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega)]
  rfl

/-! ## Block compression -/

theorem quad_of_words (bs : List Sha1Spec.Byte) (k : Nat) (a b c d : U32)
    (ha : a.bv = (schedule bs).getD (4*k) 0) (hb : b.bv = (schedule bs).getD (4*k+1) 0)
    (hc : c.bv = (schedule bs).getD (4*k+2) 0) (hd : d.bv = (schedule bs).getD (4*k+3) 0) :
    bv4 ((a, b, c, d) : simd.u32x4) = vq bs k := by
  simp only [bv4, vq, ha, hb, hc, hd]

end Sha1Proofs.Process

namespace Sha1Proofs
open Aeneas Aeneas.Std Result ControlFlow WP
open sha1_smol Sha1Spec Sha1Proofs.Rounds Sha1Proofs.Process

set_option maxRecDepth 20000 in
/-- **Core obligation (adapted body).**  `Sha1State::process_adapted` is total for every
    state and every block, and the new state is `compress H block`, where `H` is the old
    state (observed through `stateWords`). -/
theorem process_correct : ProcessCorrect := by
  intro s H block hs
  obtain ⟨words, hloop, hwords⟩ := words_loop_spec block
  have hlen : s.state.val.length = 5 := s.state.property
  obtain ⟨x0, x1, x2, x3, x4, hl⟩ : ∃ x0 x1 x2 x3 x4, s.state.val = [x0, x1, x2, x3, x4] := by
    match h : s.state.val, hlen with
    | [x0, x1, x2, x3, x4], _ => exact ⟨_, _, _, _, _, rfl⟩
  have hs' := hs
  simp only [Sha1Proofs.stateWords, hl, HashValue.toList, List.map_cons, List.map_nil,
    List.cons.injEq, and_true] at hs'
  obtain ⟨hx0, hx1, hx2, hx3, hx4⟩ := hs'
  have r0 : Std.Array.index_usize s.state 0#usize = ok x0 := index_ok _ _ _ (by rw [hl]; rfl)
  have r1 : Std.Array.index_usize s.state 1#usize = ok x1 := index_ok _ _ _ (by rw [hl]; rfl)
  have r2 : Std.Array.index_usize s.state 2#usize = ok x2 := index_ok _ _ _ (by rw [hl]; rfl)
  have r3 : Std.Array.index_usize s.state 3#usize = ok x3 := index_ok _ _ _ (by rw [hl]; rfl)
  have r4 : Std.Array.index_usize s.state 4#usize = ok x4 := index_ok _ _ _ (by rw [hl]; rfl)
  generalize hbs : block.val.map (·.bv) = bs at hwords
  obtain ⟨w0, rw0, bw0⟩ := word_read block words (hbs ▸ hwords) 0#usize (by decide)
  rw [hbs] at bw0
  obtain ⟨w1, rw1, bw1⟩ := word_read block words (hbs ▸ hwords) 1#usize (by decide)
  rw [hbs] at bw1
  obtain ⟨w2, rw2, bw2⟩ := word_read block words (hbs ▸ hwords) 2#usize (by decide)
  rw [hbs] at bw2
  obtain ⟨w3, rw3, bw3⟩ := word_read block words (hbs ▸ hwords) 3#usize (by decide)
  rw [hbs] at bw3
  obtain ⟨w4, rw4, bw4⟩ := word_read block words (hbs ▸ hwords) 4#usize (by decide)
  rw [hbs] at bw4
  obtain ⟨w5, rw5, bw5⟩ := word_read block words (hbs ▸ hwords) 5#usize (by decide)
  rw [hbs] at bw5
  obtain ⟨w6, rw6, bw6⟩ := word_read block words (hbs ▸ hwords) 6#usize (by decide)
  rw [hbs] at bw6
  obtain ⟨w7, rw7, bw7⟩ := word_read block words (hbs ▸ hwords) 7#usize (by decide)
  rw [hbs] at bw7
  obtain ⟨w8, rw8, bw8⟩ := word_read block words (hbs ▸ hwords) 8#usize (by decide)
  rw [hbs] at bw8
  obtain ⟨w9, rw9, bw9⟩ := word_read block words (hbs ▸ hwords) 9#usize (by decide)
  rw [hbs] at bw9
  obtain ⟨w10, rw10, bw10⟩ := word_read block words (hbs ▸ hwords) 10#usize (by decide)
  rw [hbs] at bw10
  obtain ⟨w11, rw11, bw11⟩ := word_read block words (hbs ▸ hwords) 11#usize (by decide)
  rw [hbs] at bw11
  obtain ⟨w12, rw12, bw12⟩ := word_read block words (hbs ▸ hwords) 12#usize (by decide)
  rw [hbs] at bw12
  obtain ⟨w13, rw13, bw13⟩ := word_read block words (hbs ▸ hwords) 13#usize (by decide)
  rw [hbs] at bw13
  obtain ⟨w14, rw14, bw14⟩ := word_read block words (hbs ▸ hwords) 14#usize (by decide)
  rw [hbs] at bw14
  obtain ⟨w15, rw15, bw15⟩ := word_read block words (hbs ▸ hwords) 15#usize (by decide)
  rw [hbs] at bw15
  have q0 := quad_of_words bs 0 w0 w1 w2 w3 bw0 bw1 bw2 bw3
  have q1 := quad_of_words bs 1 w4 w5 w6 w7 bw4 bw5 bw6 bw7
  have q2 := quad_of_words bs 2 w8 w9 w10 w11 bw8 bw9 bw10 bw11
  have q3 := quad_of_words bs 3 w12 w13 w14 w15 bw12 bw13 bw14 bw15
  have hV0 : bv4 ((x0, x1, x2, x3) : simd.u32x4) = abcdOf (V bs H 0) := by
    simp only [bv4, abcdOf, V, initVars, hx0, hx1, hx2, hx3]; rfl
  have he0 : x4.bv = (V bs H 0).e := hx4
  obtain ⟨u0, h1, eu0, eh1, bh1⟩ := group0 bs H (x0, x1, x2, x3) (w0, w1, w2, w3) x4 hV0 he0 q0
  obtain ⟨u1, h0, eu1, eh0, bh0⟩ := groupj bs H 1 (by omega) (by omega) 0#i8 (by decide) (x0, x1, x2, x3) h1 (w4, w5, w6, w7) hV0 bh1 q1
  obtain ⟨u2, h11, eu2, eh11, bh11⟩ := groupj bs H 2 (by omega) (by omega) 0#i8 (by decide) h1 h0 (w8, w9, w10, w11) bh1 bh0 q2
  obtain ⟨u3, h01, eu3, eh01, bh01⟩ := groupj bs H 3 (by omega) (by omega) 0#i8 (by decide) h0 h11 (w12, w13, w14, w15) bh0 bh11 q3
  obtain ⟨m1_4, m2_4, m4, em1_4, em2_4, em4, bm4⟩ := msgk bs 4 (by omega) (by omega) _ _ _ _ q0 q1 q2 q3
  obtain ⟨u4, h12, eu4, eh12, bh12⟩ := groupj bs H 4 (by omega) (by omega) 0#i8 (by decide) h11 h01 m4 bh11 bh01 bm4
  obtain ⟨m1_5, m2_5, m5, em1_5, em2_5, em5, bm5⟩ := msgk bs 5 (by omega) (by omega) _ _ _ _ q1 q2 q3 bm4
  obtain ⟨u5, h02, eu5, eh02, bh02⟩ := groupj bs H 5 (by omega) (by omega) 1#i8 (by decide) h01 h12 m5 bh01 bh12 bm5
  obtain ⟨m1_6, m2_6, m6, em1_6, em2_6, em6, bm6⟩ := msgk bs 6 (by omega) (by omega) _ _ _ _ q2 q3 bm4 bm5
  obtain ⟨u6, h13, eu6, eh13, bh13⟩ := groupj bs H 6 (by omega) (by omega) 1#i8 (by decide) h12 h02 m6 bh12 bh02 bm6
  obtain ⟨m1_7, m2_7, m7, em1_7, em2_7, em7, bm7⟩ := msgk bs 7 (by omega) (by omega) _ _ _ _ q3 bm4 bm5 bm6
  obtain ⟨u7, h03, eu7, eh03, bh03⟩ := groupj bs H 7 (by omega) (by omega) 1#i8 (by decide) h02 h13 m7 bh02 bh13 bm7
  obtain ⟨m1_8, m2_8, m8, em1_8, em2_8, em8, bm8⟩ := msgk bs 8 (by omega) (by omega) _ _ _ _ bm4 bm5 bm6 bm7
  obtain ⟨u8, h14, eu8, eh14, bh14⟩ := groupj bs H 8 (by omega) (by omega) 1#i8 (by decide) h13 h03 m8 bh13 bh03 bm8
  obtain ⟨m1_9, m2_9, m9, em1_9, em2_9, em9, bm9⟩ := msgk bs 9 (by omega) (by omega) _ _ _ _ bm5 bm6 bm7 bm8
  obtain ⟨u9, h04, eu9, eh04, bh04⟩ := groupj bs H 9 (by omega) (by omega) 1#i8 (by decide) h03 h14 m9 bh03 bh14 bm9
  obtain ⟨m1_10, m2_10, m10, em1_10, em2_10, em10, bm10⟩ := msgk bs 10 (by omega) (by omega) _ _ _ _ bm6 bm7 bm8 bm9
  obtain ⟨u10, h15, eu10, eh15, bh15⟩ := groupj bs H 10 (by omega) (by omega) 2#i8 (by decide) h14 h04 m10 bh14 bh04 bm10
  obtain ⟨m1_11, m2_11, m11, em1_11, em2_11, em11, bm11⟩ := msgk bs 11 (by omega) (by omega) _ _ _ _ bm7 bm8 bm9 bm10
  obtain ⟨u11, h05, eu11, eh05, bh05⟩ := groupj bs H 11 (by omega) (by omega) 2#i8 (by decide) h04 h15 m11 bh04 bh15 bm11
  obtain ⟨m1_12, m2_12, m12, em1_12, em2_12, em12, bm12⟩ := msgk bs 12 (by omega) (by omega) _ _ _ _ bm8 bm9 bm10 bm11
  obtain ⟨u12, h16, eu12, eh16, bh16⟩ := groupj bs H 12 (by omega) (by omega) 2#i8 (by decide) h15 h05 m12 bh15 bh05 bm12
  obtain ⟨m1_13, m2_13, m13, em1_13, em2_13, em13, bm13⟩ := msgk bs 13 (by omega) (by omega) _ _ _ _ bm9 bm10 bm11 bm12
  obtain ⟨u13, h06, eu13, eh06, bh06⟩ := groupj bs H 13 (by omega) (by omega) 2#i8 (by decide) h05 h16 m13 bh05 bh16 bm13
  obtain ⟨m1_14, m2_14, m14, em1_14, em2_14, em14, bm14⟩ := msgk bs 14 (by omega) (by omega) _ _ _ _ bm10 bm11 bm12 bm13
  obtain ⟨u14, h17, eu14, eh17, bh17⟩ := groupj bs H 14 (by omega) (by omega) 2#i8 (by decide) h16 h06 m14 bh16 bh06 bm14
  obtain ⟨m1_15, m2_15, m15, em1_15, em2_15, em15, bm15⟩ := msgk bs 15 (by omega) (by omega) _ _ _ _ bm11 bm12 bm13 bm14
  obtain ⟨u15, h07, eu15, eh07, bh07⟩ := groupj bs H 15 (by omega) (by omega) 3#i8 (by decide) h06 h17 m15 bh06 bh17 bm15
  obtain ⟨m1_16, m2_16, m16, em1_16, em2_16, em16, bm16⟩ := msgk bs 16 (by omega) (by omega) _ _ _ _ bm12 bm13 bm14 bm15
  obtain ⟨u16, h18, eu16, eh18, bh18⟩ := groupj bs H 16 (by omega) (by omega) 3#i8 (by decide) h17 h07 m16 bh17 bh07 bm16
  obtain ⟨m1_17, m2_17, m17, em1_17, em2_17, em17, bm17⟩ := msgk bs 17 (by omega) (by omega) _ _ _ _ bm13 bm14 bm15 bm16
  obtain ⟨u17, h08, eu17, eh08, bh08⟩ := groupj bs H 17 (by omega) (by omega) 3#i8 (by decide) h07 h18 m17 bh07 bh18 bm17
  obtain ⟨m1_18, m2_18, m18, em1_18, em2_18, em18, bm18⟩ := msgk bs 18 (by omega) (by omega) _ _ _ _ bm14 bm15 bm16 bm17
  obtain ⟨u18, h19, eu18, eh19, bh19⟩ := groupj bs H 18 (by omega) (by omega) 3#i8 (by decide) h18 h08 m18 bh18 bh08 bm18
  obtain ⟨m1_19, m2_19, m19, em1_19, em2_19, em19, bm19⟩ := msgk bs 19 (by omega) (by omega) _ _ _ _ bm15 bm16 bm17 bm18
  obtain ⟨u19, h09, eu19, eh09, bh09⟩ := groupj bs H 19 (by omega) (by omega) 3#i8 (by decide) h08 h19 m19 bh08 bh19 bm19
  simp only [adapted.Sha1State.process_adapted, hloop, r0, r1, r2, r3, r4, bind_ok, rw0, rw1, rw2,
    rw3, rw4, rw5, rw6, rw7, rw8, rw9, rw10, rw11, rw12, rw13, rw14, rw15, eu0, eh1, eu1, eu2, eu3,
    eu4, eu5, eu6, eu7, eu8, eu9, eu10, eu11, eu12, eu13, eu14, eu15, eu16, eu17, eu18, eu19, eh0,
    eh11, eh01, eh12, eh02, eh13, eh03, eh14, eh04, eh15, eh05, eh16, eh06, eh17, eh07, eh18, eh08,
    eh19, eh09, em1_4, em2_4, em4, em1_5, em2_5, em5, em1_6, em2_6, em6, em1_7, em2_7, em7, em1_8,
    em2_8, em8, em1_9, em2_9, em9, em1_10, em2_10, em10, em1_11, em2_11, em11, em1_12, em2_12, em12,
    em1_13, em2_13, em13, em1_14, em2_14, em14, em1_15, em2_15, em15, em1_16, em2_16, em16, em1_17,
    em2_17, em17, em1_18, em2_18, em18, em1_19, em2_19, em19, sha1_first_spec, lift]
  obtain ⟨a, b, c, d⟩ := h09
  simp only [Aeneas.Std.uncurry_apply_pair]
  apply spec_result_ok
  step*
  have ha : a.bv = (V bs H 20).a := congrArg (·.1) bh09
  have hb : b.bv = (V bs H 20).b := congrArg (·.2.1) bh09
  have hc : c.bv = (V bs H 20).c := congrArg (·.2.2.1) bh09
  have hd : d.bv = (V bs H 20).d := congrArg (·.2.2.2) bh09
  have he : ROTL 30 h19.1.bv = (V bs H 20).e := by
    show _ = (V bs H (19+1)).e
    rw [V_succ bs H 19, round4_e, show h19.1.bv = (V bs H 19).a from congrArg (·.1) bh19]
  simp [Sha1Proofs.stateWords, a5_post, a4_post, a3_post, a2_post, a1_post, i23_post, i25_post,
    i27_post, i29_post, hl, compress, HashValue.toList]
  have hR : rounds (schedule bs) { a := H.h0, b := H.h1, c := H.h2, d := H.h3, e := H.h4 } =
      V bs H 20 := rfl
  rw [hR]
  simp only [← ha, ← hb, ← hc, ← hd, ← he, ← hx0, ← hx1, ← hx2, ← hx3, ← hx4, add_comm, and_self]

end Sha1Proofs
