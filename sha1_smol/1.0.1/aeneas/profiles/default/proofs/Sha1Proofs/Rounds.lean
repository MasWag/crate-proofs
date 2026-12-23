/-
  Helper obligations for the SHA-1 block compression of sha1_smol 1.0.1
  (specification.md, "Internal helper obligations"): the `u32x4` lane helpers,
  `sha1_first*`, `sha1msg1`/`sha1msg2` and the message-schedule step,
  `sha1rnds4c`/`p`/`m`, and `sha1_digest_round_x4` as four FIPS 180-4 rounds.

  This file only refers to generated definitions that exist in both the adapted
  and the release-body (default) models; it does not mention `adapted.*`.
-/
import Sha1Proofs.Defs

namespace Sha1Proofs.Rounds
open Aeneas Aeneas.Std Result
open sha1_smol Sha1Spec

/-! ## Bridge lemmas: Rust `u32` operations ↔ `BitVec 32` -/

theorem rotateLeft_eq_ROTL (x : BitVec 32) (n : Nat) (h : n < 32) :
    x.rotateLeft n = ROTL n x := by
  unfold ROTL
  rw [BitVec.rotateLeft_def, Nat.mod_eq_of_lt h]

/-- `u32::rotate_left x n` is `ROTL n x` for `n < 32`. -/
theorem rotate_left_bv (x n : U32) (h : n.val < 32) :
    (core.num.U32.rotate_left x n).bv = ROTL n.val x.bv :=
  rotateLeft_eq_ROTL x.bv n.val h

@[simp] theorem rotate_left_1_bv (x : U32) :
    (core.num.U32.rotate_left x 1#u32).bv = ROTL 1 x.bv :=
  rotate_left_bv x 1#u32 (by decide)

@[simp] theorem rotate_left_5_bv (x : U32) :
    (core.num.U32.rotate_left x 5#u32).bv = ROTL 5 x.bv :=
  rotate_left_bv x 5#u32 (by decide)

@[simp] theorem rotate_left_30_bv (x : U32) :
    (core.num.U32.rotate_left x 30#u32).bv = ROTL 30 x.bv :=
  rotate_left_bv x 30#u32 (by decide)

/-- `u32::wrapping_add` is `+` on `BitVec 32`. -/
@[simp] theorem wrapping_add_bv (x y : U32) :
    (core.num.U32.wrapping_add x y).bv = x.bv + y.bv := rfl

@[simp] theorem xor_bv (x y : U32) : (x ^^^ y).bv = x.bv ^^^ y.bv := rfl
@[simp] theorem and_bv (x y : U32) : (x &&& y).bv = x.bv &&& y.bv := rfl
@[simp] theorem or_bv (x y : U32) : (x ||| y).bv = x.bv ||| y.bv := rfl
@[simp] theorem mk_bv (x : Word) : (⟨x⟩ : U32).bv = x := rfl
@[simp] theorem zero_u32_bv : (0#u32).bv = 0 := rfl

/-- The crate's formulation of `Ch`. -/
theorem Ch_eq (x y z : Word) : Ch x y z = z ^^^ (x &&& (y ^^^ z)) := by
  unfold Ch
  ext i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
  cases x[i] <;> cases y[i] <;> cases z[i] <;> rfl

/-- Reassociation used to match the crate's summation order with FIPS's. -/
theorem rsum (d x g u : Word) : d + ROTL 5 x + g + u = ROTL 5 x + g + d + u := by
  rw [add_comm d (ROTL 5 x), add_assoc (ROTL 5 x) d g, add_comm d g, ← add_assoc]

/-! ## Four-lane values -/

/-- Four 32-bit words (the lanes `.0 … .3` of a `u32x4`). -/
abbrev Quad := Word × Word × Word × Word

/-- The lanes of a `u32x4` as words. -/
def bv4 (x : simd.u32x4) : Quad := (x.1.bv, x.2.1.bv, x.2.2.1.bv, x.2.2.2.bv)

/-- The `u32x4` whose lanes are the given words. -/
def ofQuad (q : Quad) : simd.u32x4 :=
  ((⟨q.1⟩ : U32), (⟨q.2.1⟩ : U32), (⟨q.2.2.1⟩ : U32), (⟨q.2.2.2⟩ : U32))

@[simp] theorem bv4_ofQuad (q : Quad) : bv4 (ofQuad q) = q := rfl
@[simp] theorem ofQuad_bv4 (x : simd.u32x4) : ofQuad (bv4 x) = x := rfl

theorem eq_ofQuad_iff (x : simd.u32x4) (q : Quad) : x = ofQuad q ↔ bv4 x = q := by
  constructor
  · rintro rfl; rfl
  · intro h; rw [← h]; rfl

theorem tuple_eq_ofQuad (x0 x1 x2 x3 : U32) (q : Quad) (h0 : x0.bv = q.1) (h1 : x1.bv = q.2.1)
    (h2 : x2.bv = q.2.2.1) (h3 : x3.bv = q.2.2.2) :
    ((x0, x1, x2, x3) : simd.u32x4) = ofQuad q := by
  obtain ⟨q0, q1, q2, q3⟩ := q
  simp only at h0 h1 h2 h3
  subst h0 h1 h2 h3; rfl

/-- Lane-wise `+` (mod 2^32). -/
def addQ (x y : Quad) : Quad := (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

/-- Lane-wise `⊕`. -/
def xorQ (x y : Quad) : Quad :=
  (x.1 ^^^ y.1, x.2.1 ^^^ y.2.1, x.2.2.1 ^^^ y.2.2.1, x.2.2.2 ^^^ y.2.2.2)

/-- `sha1msg1(a, b) = a ⊕ (a.2, a.3, b.0, b.1)`. -/
def msg1Q (a b : Quad) : Quad := xorQ a (a.2.2.1, a.2.2.2, b.1, b.2.1)

/-- `sha1msg2(a, b) = (w16, w17, w18, w19)`. -/
def msg2Q (a b : Quad) : Quad :=
  let w16 := ROTL 1 (a.1 ^^^ b.2.1)
  let w17 := ROTL 1 (a.2.1 ^^^ b.2.2.1)
  let w18 := ROTL 1 (a.2.2.1 ^^^ b.2.2.2)
  let w19 := ROTL 1 (a.2.2.2 ^^^ w16)
  (w16, w17, w18, w19)

/-! ## Total-success lemmas for the lane helpers -/

/-- `u32x4 + u32x4` is lane-wise `wrapping_add`. -/
theorem u32x4_add_spec (x y : simd.u32x4) :
    simd.u32x4.Insts.CoreOpsArithAddu32x4u32x4.add x y = ok (ofQuad (addQ (bv4 x) (bv4 y))) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [simd.u32x4.Insts.CoreOpsArithAddu32x4u32x4.add, Aeneas.Std.uncurry_apply_pair, lift,
    bind_ok]
  rfl

/-- `u32x4 ^ u32x4` is lane-wise `^`. -/
theorem u32x4_bitxor_spec (x y : simd.u32x4) :
    simd.u32x4.Insts.CoreOpsBitBitXoru32x4u32x4.bitxor x y = ok (ofQuad (xorQ (bv4 x) (bv4 y))) := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  obtain ⟨y0, y1, y2, y3⟩ := y
  simp only [simd.u32x4.Insts.CoreOpsBitBitXoru32x4u32x4.bitxor, Aeneas.Std.uncurry_apply_pair, lift,
    bind_ok]
  rfl

/-- `sha1_first(w) = w.0`. -/
theorem sha1_first_spec (w : simd.u32x4) : sha1_first w = ok w.1 := by
  obtain ⟨w0, w1, w2, w3⟩ := w
  rfl

/-- `sha1_first_add(e, w) = (e + w.0, w.1, w.2, w.3)`. -/
theorem sha1_first_add_spec (e : U32) (w : simd.u32x4) :
    sha1_first_add e w = ok (ofQuad (e.bv + w.1.bv, w.2.1.bv, w.2.2.1.bv, w.2.2.2.bv)) := by
  obtain ⟨w0, w1, w2, w3⟩ := w
  simp only [sha1_first_add, Aeneas.Std.uncurry_apply_pair, lift, bind_ok]
  rfl

/-- `sha1_first_half(h, w) = sha1_first_add(ROTL 30 h.0, w)`. -/
theorem sha1_first_half_spec (h w : simd.u32x4) :
    sha1_first_half h w = ok (ofQuad (ROTL 30 h.1.bv + w.1.bv, w.2.1.bv, w.2.2.1.bv, w.2.2.2.bv)) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨w0, w1, w2, w3⟩ := w
  simp only [sha1_first_half, sha1_first, sha1_first_add, Aeneas.Std.uncurry_apply_pair, lift,
    bind_ok]
  apply congrArg ok
  apply tuple_eq_ofQuad <;> simp only [wrapping_add_bv, rotate_left_30_bv]

/-- `sha1msg1(a, b) = a ⊕ (a.2, a.3, b.0, b.1)`. -/
theorem sha1msg1_spec (a b : simd.u32x4) :
    sha1msg1 a b = ok (ofQuad (msg1Q (bv4 a) (bv4 b))) := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [sha1msg1, simd.u32x4.Insts.CoreOpsBitBitXoru32x4u32x4.bitxor,
    Aeneas.Std.uncurry_apply_pair, lift, bind_ok]
  rfl

/-- `sha1msg2(a, b) = (w16, w17, w18, w19)` with `w16 = ROTL 1 (a.0 ⊕ b.1)`,
    `w17 = ROTL 1 (a.1 ⊕ b.2)`, `w18 = ROTL 1 (a.2 ⊕ b.3)`, `w19 = ROTL 1 (a.3 ⊕ w16)`. -/
theorem sha1msg2_spec (a b : simd.u32x4) :
    sha1msg2 a b = ok (ofQuad (msg2Q (bv4 a) (bv4 b))) := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [sha1msg2, Aeneas.Std.uncurry_apply_pair, lift, bind_ok]
  apply congrArg ok
  apply tuple_eq_ofQuad <;> simp only [bv4, msg2Q, rotate_left_1_bv, xor_bv]

/-! ## Message schedule (FIPS 180-4 §6.1.2 step 1) -/

theorem extendSchedule_length (n : Nat) (W : List Word) :
    (extendSchedule n W).length = W.length + n := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    simp only [extendSchedule]
    rw [ih, List.length_append, List.length_singleton]
    omega

theorem extendSchedule_prefix (n : Nat) (W : List Word) (t : Nat) (ht : t < W.length) :
    (extendSchedule n W).getD t 0 = W.getD t 0 := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    simp only [extendSchedule]
    rw [ih _ (by rw [List.length_append]; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ht]

theorem extendSchedule_rec (n : Nat) (W : List Word) (h16 : 16 ≤ W.length) (t : Nat)
    (h1 : W.length ≤ t) (h2 : t < W.length + n) :
    (extendSchedule n W).getD t 0 =
      ROTL 1 ((extendSchedule n W).getD (t-3) 0 ^^^ (extendSchedule n W).getD (t-8) 0 ^^^
        (extendSchedule n W).getD (t-14) 0 ^^^ (extendSchedule n W).getD (t-16) 0) := by
  induction n generalizing W with
  | zero => omega
  | succ n ih =>
    simp only [extendSchedule]
    by_cases ht : t = W.length
    · subst ht
      generalize hw : ROTL 1 (W.getD (W.length - 3) 0 ^^^ W.getD (W.length - 8) 0 ^^^
          W.getD (W.length - 14) 0 ^^^ W.getD (W.length - 16) 0) = w
      have hp : ∀ s, s < W.length → (extendSchedule n (W ++ [w])).getD s 0 = W.getD s 0 := by
        intro s hs
        rw [extendSchedule_prefix _ _ _ (by rw [List.length_append]; omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hs]
      rw [hp (W.length - 3) (by omega), hp (W.length - 8) (by omega), hp (W.length - 14) (by omega),
        hp (W.length - 16) (by omega), hw,
        extendSchedule_prefix _ _ _ (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_concat_length, Option.getD_some]
    · exact ih _ (by rw [List.length_append]; omega)
        (by rw [List.length_append, List.length_singleton]; omega)
        (by rw [List.length_append, List.length_singleton]; omega)

theorem blockWords_length (b : List Sha1Spec.Byte) : (blockWords b).length = 16 := by
  simp [blockWords]

theorem schedule_length (b : List Sha1Spec.Byte) : (schedule b).length = 80 := by
  rw [schedule, extendSchedule_length, blockWords_length]

/-- `W_t = M_t` for `t < 16`. -/
theorem schedule_lt16 (b : List Sha1Spec.Byte) (t : Nat) (ht : t < 16) :
    (schedule b).getD t 0 = (blockWords b).getD t 0 :=
  extendSchedule_prefix _ _ _ (by rw [blockWords_length]; exact ht)

/-- `W_t = ROTL 1 (W_{t-3} ⊕ W_{t-8} ⊕ W_{t-14} ⊕ W_{t-16})` for `16 ≤ t < 80`. -/
theorem schedule_rec (b : List Sha1Spec.Byte) (t : Nat) (h1 : 16 ≤ t) (h2 : t < 80) :
    (schedule b).getD t 0 =
      ROTL 1 ((schedule b).getD (t-3) 0 ^^^ (schedule b).getD (t-8) 0 ^^^
        (schedule b).getD (t-14) 0 ^^^ (schedule b).getD (t-16) 0) :=
  extendSchedule_rec _ _ (by rw [blockWords_length]) _ (by rw [blockWords_length]; exact h1)
    (by rw [blockWords_length]; exact h2)

/-- `v_k = (W_{4k}, W_{4k+1}, W_{4k+2}, W_{4k+3})` with `W = schedule block`. -/
def vq (b : List Sha1Spec.Byte) (k : Nat) : Quad :=
  ((schedule b).getD (4*k) 0, (schedule b).getD (4*k+1) 0, (schedule b).getD (4*k+2) 0,
    (schedule b).getD (4*k+3) 0)

/-- Schedule step (word level): for `4 ≤ k < 20`,
    `sha1msg2(sha1msg1(v_{k-4}, v_{k-3}) ⊕ v_{k-2}, v_{k-1}) = v_k`. -/
theorem msgQ_schedule_step (b : List Sha1Spec.Byte) (k : Nat) (h4 : 4 ≤ k) (h20 : k < 20) :
    msg2Q (xorQ (msg1Q (vq b (k-4)) (vq b (k-3))) (vq b (k-2))) (vq b (k-1)) = vq b k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have hrec : ∀ t, 16 ≤ t → t < 80 →
      (schedule b).getD t 0 = ROTL 1 ((schedule b).getD (t-3) 0 ^^^ (schedule b).getD (t-8) 0 ^^^
        (schedule b).getD (t-14) 0 ^^^ (schedule b).getD (t-16) 0) :=
    fun t h1 h2 => schedule_rec b t h1 h2
  simp only [vq, msg2Q, msg1Q, xorQ]
  generalize schedule b = W at hrec ⊢
  rw [show 4 * (j + 4 - 4) = 4*j by omega, show 4 * (j + 4 - 3) = 4*j+4 by omega,
    show 4 * (j + 4 - 2) = 4*j+8 by omega, show 4 * (j + 4 - 1) = 4*j+12 by omega]
  have r0 := hrec (4*(j+4)) (by omega) (by omega)
  have r1 := hrec (4*(j+4)+1) (by omega) (by omega)
  have r2 := hrec (4*(j+4)+2) (by omega) (by omega)
  have r3 := hrec (4*(j+4)+3) (by omega) (by omega)
  rw [show 4*(j+4)-3 = 4*j+12+1 by omega, show 4*(j+4)-8 = 4*j+8 by omega,
    show 4*(j+4)-14 = 4*j+2 by omega, show 4*(j+4)-16 = 4*j by omega] at r0
  rw [show 4*(j+4)+1-3 = 4*j+12+2 by omega, show 4*(j+4)+1-8 = 4*j+8+1 by omega,
    show 4*(j+4)+1-14 = 4*j+3 by omega, show 4*(j+4)+1-16 = 4*j+1 by omega] at r1
  rw [show 4*(j+4)+2-3 = 4*j+12+3 by omega, show 4*(j+4)+2-8 = 4*j+8+2 by omega,
    show 4*(j+4)+2-14 = 4*j+4 by omega, show 4*(j+4)+2-16 = 4*j+2 by omega] at r2
  rw [show 4*(j+4)+3-3 = 4*(j+4) by omega, show 4*(j+4)+3-8 = 4*j+8+3 by omega,
    show 4*(j+4)+3-14 = 4*j+4+1 by omega, show 4*(j+4)+3-16 = 4*j+3 by omega] at r3
  have q0 : ROTL 1 (W.getD (4*j) 0 ^^^ W.getD (4*j+2) 0 ^^^ W.getD (4*j+8) 0 ^^^
      W.getD (4*j+12+1) 0) = W.getD (4*(j+4)) 0 := by
    rw [r0]; congr 1; ac_rfl
  refine Prod.ext q0 (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show ROTL 1 (W.getD (4*j+1) 0 ^^^ W.getD (4*j+3) 0 ^^^ W.getD (4*j+8+1) 0 ^^^
      W.getD (4*j+12+2) 0) = W.getD (4*(j+4)+1) 0
    rw [r1]; congr 1; ac_rfl
  · show ROTL 1 (W.getD (4*j+2) 0 ^^^ W.getD (4*j+4) 0 ^^^ W.getD (4*j+8+2) 0 ^^^
      W.getD (4*j+12+3) 0) = W.getD (4*(j+4)+2) 0
    rw [r2]; congr 1; ac_rfl
  · show ROTL 1 (W.getD (4*j+3) 0 ^^^ W.getD (4*j+4+1) 0 ^^^ W.getD (4*j+8+3) 0 ^^^
      ROTL 1 (W.getD (4*j) 0 ^^^ W.getD (4*j+2) 0 ^^^ W.getD (4*j+8) 0 ^^^
      W.getD (4*j+12+1) 0)) = W.getD (4*(j+4)+3) 0
    rw [q0, r3]; congr 1; ac_rfl

/-- Schedule step (implementation level): for `4 ≤ k < 20`, the crate's
    `sha1msg2(sha1msg1(v_{k-4}, v_{k-3}) ^ v_{k-2}, v_{k-1})` succeeds with lanes `v_k`. -/
theorem msg_schedule_step (b : List Sha1Spec.Byte) (k : Nat) (h4 : 4 ≤ k) (h20 : k < 20)
    (A B C D : simd.u32x4) (hA : bv4 A = vq b (k-4)) (hB : bv4 B = vq b (k-3))
    (hC : bv4 C = vq b (k-2)) (hD : bv4 D = vq b (k-1)) :
    (do
      let x ← sha1msg1 A B
      let y ← simd.u32x4.Insts.CoreOpsBitBitXoru32x4u32x4.bitxor x C
      sha1msg2 y D) = ok (ofQuad (vq b k)) := by
  rw [sha1msg1_spec, bind_ok, u32x4_bitxor_spec, bind_ok, sha1msg2_spec, bv4_ofQuad, bv4_ofQuad,
    hA, hB, hC, hD, msgQ_schedule_step b k h4 h20]

/-! ## Four-round helpers `sha1rnds4c/p/m` -/

/-- One FIPS-style round with the function `g` in place of `f_t` and the summand `q`
    in place of `K_t + W_t`. -/
def gRound (g : Word → Word → Word → Word) (q : Word) (v : Vars) : Vars :=
  { a := ROTL 5 v.a + g v.b v.c v.d + v.e + q, b := v.a, c := ROTL 30 v.b, d := v.c, e := v.d }

/-- Four `gRound`s with summands `q.0 … q.3`, starting from `Vars (a, b, c, d, e := 0)`. -/
def rnds4 (g : Word → Word → Word → Word) (abcd q : Quad) : Vars :=
  gRound g q.2.2.2 (gRound g q.2.2.1 (gRound g q.2.1 (gRound g q.1
    { a := abcd.1, b := abcd.2.1, c := abcd.2.2.1, d := abcd.2.2.2, e := 0 })))

/-- The `(a, b, c, d)` part of the working variables. -/
def abcdOf (v : Vars) : Quad := (v.a, v.b, v.c, v.d)

/-- `sha1rnds4c` = four rounds with `g = Ch`. -/
theorem sha1rnds4c_spec (abcd msg : simd.u32x4) :
    sha1rnds4c abcd msg = ok (ofQuad (abcdOf (rnds4 Ch (bv4 abcd) (bv4 msg)))) := by
  obtain ⟨a, b, c, d⟩ := abcd
  obtain ⟨t, u, v, w⟩ := msg
  simp only [sha1rnds4c, Aeneas.Std.uncurry_apply_pair, lift, bind_ok]
  apply congrArg ok
  apply tuple_eq_ofQuad <;>
    simp only [bv4, abcdOf, rnds4, gRound, Ch_eq, rotate_left_5_bv, rotate_left_30_bv,
      wrapping_add_bv, xor_bv, and_bv, zero_u32_bv, rsum]

/-- `sha1rnds4p` = four rounds with `g = Parity`. -/
theorem sha1rnds4p_spec (abcd msg : simd.u32x4) :
    sha1rnds4p abcd msg = ok (ofQuad (abcdOf (rnds4 Parity (bv4 abcd) (bv4 msg)))) := by
  obtain ⟨a, b, c, d⟩ := abcd
  obtain ⟨t, u, v, w⟩ := msg
  simp only [sha1rnds4p, Aeneas.Std.uncurry_apply_pair, lift, bind_ok]
  apply congrArg ok
  apply tuple_eq_ofQuad <;>
    simp only [bv4, abcdOf, rnds4, gRound, Parity, rotate_left_5_bv, rotate_left_30_bv,
      wrapping_add_bv, xor_bv, zero_u32_bv, rsum]

/-- `sha1rnds4m` = four rounds with `g = Maj`. -/
theorem sha1rnds4m_spec (abcd msg : simd.u32x4) :
    sha1rnds4m abcd msg = ok (ofQuad (abcdOf (rnds4 Maj (bv4 abcd) (bv4 msg)))) := by
  obtain ⟨a, b, c, d⟩ := abcd
  obtain ⟨t, u, v, w⟩ := msg
  simp only [sha1rnds4m, Aeneas.Std.uncurry_apply_pair, lift, bind_ok]
  apply congrArg ok
  apply tuple_eq_ofQuad <;>
    simp only [bv4, abcdOf, rnds4, gRound, Maj, rotate_left_5_bv, rotate_left_30_bv,
      wrapping_add_bv, xor_bv, and_bv, zero_u32_bv, rsum]

/-! ## `sha1_digest_round_x4` -/

/-- The round function of group `i`: `Ch`, `Parity`, `Maj`, `Parity`. -/
def gOf : Nat → (Word → Word → Word → Word)
  | 0 => Ch
  | 1 => Parity
  | 2 => Maj
  | _ => Parity

/-- `(k, k, k, k)`. -/
def kQ (k : Word) : Quad := (k, k, k, k)

theorem K0V_eq : sha1_digest_round_x4.K0V = ofQuad (kQ (K 0)) := by
  unfold sha1_digest_round_x4.K0V K0; rfl
theorem K1V_eq : sha1_digest_round_x4.K1V = ofQuad (kQ (K 20)) := by
  unfold sha1_digest_round_x4.K1V K1; rfl
theorem K2V_eq : sha1_digest_round_x4.K2V = ofQuad (kQ (K 40)) := by
  unfold sha1_digest_round_x4.K2V K2; rfl
theorem K3V_eq : sha1_digest_round_x4.K3V = ofQuad (kQ (K 60)) := by
  unfold sha1_digest_round_x4.K3V K3; rfl

theorem round_x4_0 (abcd work : simd.u32x4) : sha1_digest_round_x4 abcd work 0#i8 = (do
      let ux ← simd.u32x4.Insts.CoreOpsArithAddu32x4u32x4.add work sha1_digest_round_x4.K0V
      sha1rnds4c abcd ux) := rfl

theorem round_x4_1 (abcd work : simd.u32x4) : sha1_digest_round_x4 abcd work 1#i8 = (do
      let ux ← simd.u32x4.Insts.CoreOpsArithAddu32x4u32x4.add work sha1_digest_round_x4.K1V
      sha1rnds4p abcd ux) := rfl

theorem round_x4_2 (abcd work : simd.u32x4) : sha1_digest_round_x4 abcd work 2#i8 = (do
      let ux ← simd.u32x4.Insts.CoreOpsArithAddu32x4u32x4.add work sha1_digest_round_x4.K2V
      sha1rnds4m abcd ux) := rfl

theorem round_x4_3 (abcd work : simd.u32x4) : sha1_digest_round_x4 abcd work 3#i8 = (do
      let ux ← simd.u32x4.Insts.CoreOpsArithAddu32x4u32x4.add work sha1_digest_round_x4.K3V
      sha1rnds4p abcd ux) := rfl

/-- For `i ∈ {0,1,2,3}`, `sha1_digest_round_x4(abcd, work, i)` equals
    `sha1rnds4{c,p,m,p}(abcd, work + (K_{20i}, K_{20i}, K_{20i}, K_{20i}))`. -/
theorem sha1_digest_round_x4_spec (abcd work : simd.u32x4) (i : Std.I8) (n : Nat) (hn : n < 4)
    (hi : i.val = n) :
    sha1_digest_round_x4 abcd work i =
      ok (ofQuad (abcdOf (rnds4 (gOf n) (bv4 abcd) (addQ (bv4 work) (kQ (K (20 * n))))))) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · obtain rfl : i = 0#i8 := IScalar.eq_imp _ _ (by rw [hi]; rfl)
    rw [round_x4_0, K0V_eq, u32x4_add_spec]
    simp only [bind_ok, sha1rnds4c_spec, bv4_ofQuad]
    rfl
  · obtain rfl : i = 1#i8 := IScalar.eq_imp _ _ (by rw [hi]; rfl)
    rw [round_x4_1, K1V_eq, u32x4_add_spec]
    simp only [bind_ok, sha1rnds4p_spec, bv4_ofQuad]
    rfl
  · obtain rfl : i = 2#i8 := IScalar.eq_imp _ _ (by rw [hi]; rfl)
    rw [round_x4_2, K2V_eq, u32x4_add_spec]
    simp only [bind_ok, sha1rnds4m_spec, bv4_ofQuad]
    rfl
  · obtain rfl : i = 3#i8 := IScalar.eq_imp _ _ (by rw [hi]; rfl)
    rw [round_x4_3, K3V_eq, u32x4_add_spec]
    simp only [bind_ok, sha1rnds4p_spec, bv4_ofQuad]
    rfl

/-- For any other `i`, `sha1_digest_round_x4` fails (panic). -/
theorem sha1_digest_round_x4_fail (abcd work : simd.u32x4) (i : Std.I8)
    (hi : i.val ≠ 0 ∧ i.val ≠ 1 ∧ i.val ≠ 2 ∧ i.val ≠ 3) :
    sha1_digest_round_x4 abcd work i = fail .panic := by
  obtain ⟨h0, h1, h2, h3⟩ := hi
  unfold sha1_digest_round_x4
  split
  · exact absurd rfl h0
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · rfl

/-! ## Four FIPS rounds -/

/-- FIPS rounds `t, t+1, t+2, t+3` with schedule words `w.0 … w.3`. -/
def round4 (t : Nat) (w : Quad) (v : Vars) : Vars :=
  round (t+3) w.2.2.2 (round (t+2) w.2.2.1 (round (t+1) w.2.1 (round t w.1 v)))

/-- After four rounds, `e = ROTL 30 a` of the variables before them. -/
theorem round4_e (t : Nat) (w : Quad) (v : Vars) : (round4 t w v).e = ROTL 30 v.a := rfl

theorem round_eq_gRound (t : Nat) (w : Word) (v : Vars) :
    round t w v = gRound (f t) (K t + w) v := by
  simp only [round, gRound, add_assoc]

theorem gRound_comm (g : Word → Word → Word → Word) (x y : Word) (v : Vars) :
    gRound g (x + y) v = gRound g (y + x) v := by
  rw [add_comm]

theorem gRound_first (g : Word → Word → Word → Word) (k w : Word) (v : Vars) :
    gRound g (k + w) v =
      gRound g (w + v.e + k) { a := v.a, b := v.b, c := v.c, d := v.d, e := 0 } := by
  simp only [gRound, Vars.mk.injEq, and_true]
  rw [add_zero]
  ac_rfl

/-- On a group `t … t+3` with `t % 4 = 0`, `f` and `K` are those of group `t / 20`. -/
theorem f_K_group (t : Nat) (ht4 : t % 4 = 0) (ht : t < 80) (s : Nat) (h1 : t ≤ s)
    (h2 : s ≤ t + 3) : f s = gOf (t / 20) ∧ K s = K (20 * (t / 20)) := by
  rcases (show t / 20 = 0 ∨ t / 20 = 1 ∨ t / 20 = 2 ∨ t / 20 = 3 by omega) with h | h | h | h <;>
  · rw [h]
    refine ⟨?_, ?_⟩
    · funext x y z
      simp only [gOf, f]
      split_ifs <;> first | rfl | omega
    · simp only [K]
      split_ifs <;> first | rfl | omega

theorem round4_eq_rnds4 (t : Nat) (ht4 : t % 4 = 0) (ht : t < 80) (w : Quad) (v : Vars) :
    abcdOf (round4 t w v) =
      abcdOf (rnds4 (gOf (t / 20)) (abcdOf v)
        (addQ (w.1 + v.e, w.2.1, w.2.2.1, w.2.2.2) (kQ (K (20 * (t / 20)))))) := by
  obtain ⟨f0, k0⟩ := f_K_group t ht4 ht t (by omega) (by omega)
  obtain ⟨f1, k1⟩ := f_K_group t ht4 ht (t+1) (by omega) (by omega)
  obtain ⟨f2, k2⟩ := f_K_group t ht4 ht (t+2) (by omega) (by omega)
  obtain ⟨f3, k3⟩ := f_K_group t ht4 ht (t+3) (by omega) (by omega)
  have h1 : round t w.1 v = gRound (gOf (t / 20)) (w.1 + v.e + K (20 * (t / 20)))
      { a := v.a, b := v.b, c := v.c, d := v.d, e := 0 } := by
    rw [round_eq_gRound, f0, k0, gRound_first]
  have h2 : ∀ x, round (t+1) w.2.1 x = gRound (gOf (t / 20)) (w.2.1 + K (20 * (t / 20))) x := by
    intro x; rw [round_eq_gRound, f1, k1, gRound_comm]
  have h3 : ∀ x, round (t+2) w.2.2.1 x = gRound (gOf (t / 20)) (w.2.2.1 + K (20 * (t / 20))) x := by
    intro x; rw [round_eq_gRound, f2, k2, gRound_comm]
  have h4 : ∀ x, round (t+3) w.2.2.2 x = gRound (gOf (t / 20)) (w.2.2.2 + K (20 * (t / 20))) x := by
    intro x; rw [round_eq_gRound, f3, k3, gRound_comm]
  rw [round4, h1, h2, h3, h4]
  rfl

/-- **Four FIPS rounds (specification form).**  For a group start `t` (`t % 4 = 0`,
    `t < 80`) and `i = t / 20`, with working variables `v` before round `t`:
    `sha1_digest_round_x4((v.a, v.b, v.c, v.d), (W_t + v.e, W_{t+1}, W_{t+2}, W_{t+3}), i)`
    succeeds with the `(a, b, c, d)` of `v` after rounds `t … t+3` (here `w = (W_t, …, W_{t+3})`).
    The `e` after those rounds is `ROTL 30 v.a` (`round4_e`). -/
theorem round_x4_fips (t : Nat) (ht4 : t % 4 = 0) (ht : t < 80) (i : Std.I8)
    (hi : i.val = ((t / 20 : Nat) : Int)) (abcd work : simd.u32x4) (v : Vars) (w : Quad)
    (hv : bv4 abcd = abcdOf v) (hw : bv4 work = (w.1 + v.e, w.2.1, w.2.2.1, w.2.2.2)) :
    sha1_digest_round_x4 abcd work i = ok (ofQuad (abcdOf (round4 t w v))) := by
  rw [sha1_digest_round_x4_spec _ _ i (t / 20) (by omega) hi, round4_eq_rnds4 t ht4 ht, hv, hw]

/-- **Four FIPS rounds.**  Let `t` be a group start (`t % 4 = 0`, `t < 80`) and
    `i = t / 20`.  If `abcd` holds `(v.a, v.b, v.c, v.d)` and `e` holds `v.e`, then
    `sha1_digest_round_x4(abcd, sha1_first_add(e, w), i)` succeeds with the `(a, b, c, d)`
    of `v` after FIPS rounds `t … t+3` with schedule words `w` (and, by `round4_e`,
    the `e` after those rounds is `ROTL 30 v.a`). -/
theorem round_x4_spec (t : Nat) (ht4 : t % 4 = 0) (ht : t < 80) (i : Std.I8)
    (hi : i.val = ((t / 20 : Nat) : Int)) (abcd w : simd.u32x4) (e : U32) (v : Vars)
    (hv : bv4 abcd = abcdOf v) (he : e.bv = v.e) :
    (do
      let ux ← sha1_first_add e w
      sha1_digest_round_x4 abcd ux i) = ok (ofQuad (abcdOf (round4 t (bv4 w) v))) := by
  rw [sha1_first_add_spec, bind_ok,
    sha1_digest_round_x4_spec _ _ i (t / 20) (by omega) hi, round4_eq_rnds4 t ht4 ht, hv, he,
    bv4_ofQuad, add_comm v.e]
  rfl

/-- The same statement with the working variables given explicitly as `Vars a b c d e`. -/
theorem round_x4_spec' (t : Nat) (ht4 : t % 4 = 0) (ht : t < 80) (i : Std.I8)
    (hi : i.val = ((t / 20 : Nat) : Int)) (a b c d e : U32) (w : simd.u32x4) :
    (do
      let ux ← sha1_first_add e w
      sha1_digest_round_x4 (a, b, c, d) ux i) =
      ok (ofQuad (abcdOf (round4 t (bv4 w)
        { a := a.bv, b := b.bv, c := c.bv, d := d.bv, e := e.bv }))) :=
  round_x4_spec t ht4 ht i hi (a, b, c, d) w e _ rfl rfl

end Sha1Proofs.Rounds
