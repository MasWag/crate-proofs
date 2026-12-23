/-
  Public contracts of the adapted profile, obtained by discharging the
  `ProcessCorrect` hypothesis of the streaming and finalization proofs with
  `process_correct`. Specification C-UPDATE, C-UPDATE-SEQ, C-DIGEST (with
  C-BYTES: the bytes are `sha1 m`), C-FROM, the multi-call/one-shot
  consequence, and a reachable refutation of E-SHA1-RESET.

  These theorems are about the add-only rewrites `update_adapted`,
  `digest_adapted` and `from_adapted`, not about the release bodies.
-/
import Sha1Proofs.Process
import Sha1Proofs.Update
import Sha1Proofs.Digest
import Sha1Proofs.Compare

namespace Sha1Proofs
open Aeneas Aeneas.Std Result
open sha1_smol Sha1Spec

/-- C-UPDATE (adapted `Sha1::update`). -/
theorem update_spec (s : Sha1) (m : List Sha1Spec.Byte) (data : Slice Std.U8)
    (hrep : Rep s m) (hdom : inDomain (m ++ bytesOf data)) :
    ∃ s', adapted.Sha1.update_adapted s data = ok s' ∧ Rep s' (m ++ bytesOf data) :=
  update_spec_of process_correct s m data hrep hdom

/-- C-DIGEST (adapted `Sha1::digest`): the five result words are the SHA-1
    hash value of the absorbed message. -/
theorem digest_spec (s : Sha1) (m : List Sha1Spec.Byte) (hrep : Rep s m) (hdom : inDomain m) :
    ∃ d, adapted.Sha1.digest_adapted s = ok d ∧ stateWords d.data = (sha1Words m).toList :=
  digest_spec_of process_correct s m hrep hdom

/-- C-DIGEST with C-BYTES: `digest` followed by `Digest::bytes` yields
    exactly the 20 bytes `sha1 m` of FIPS 180-4. -/
theorem digest_bytes_spec (s : Sha1) (m : List Sha1Spec.Byte) (hrep : Rep s m) (hdom : inDomain m) :
    ∃ d a, adapted.Sha1.digest_adapted s = ok d ∧ Digest.bytes d = ok a ∧
      a.val.map (·.bv) = sha1 m := by
  obtain ⟨d, hd, hw⟩ := digest_spec s m hrep hdom
  obtain ⟨a, ha, hb⟩ := bytes_spec d (sha1Words m) hw
  exact ⟨d, a, hd, ha, by rw [hb]; rfl⟩

/-- C-FROM (adapted `Sha1::from`), for every `AsRef<[u8]>` instance whose
    `as_ref` returns the slice `x`. -/
theorem from_spec {D : Type _} (inst : core.convert.AsRef D (Slice Std.U8)) (data : D) (x : Slice Std.U8)
    (has : inst.as_ref data = ok x) (hdom : inDomain (bytesOf x)) :
    ∃ s, adapted.Sha1.from_adapted inst data = ok s ∧ Rep s (bytesOf x) :=
  from_spec_of process_correct inst data x has hdom

/-- C-UPDATE-SEQ: updating a fresh hasher with `x₁ … xₙ` in order absorbs
    their concatenation. -/
theorem update_seq_spec (xs : List (Slice Std.U8)) (hdom : inDomain (xs.flatMap bytesOf)) :
    ∃ s0 s, Sha1.new = ok s0 ∧ xs.foldlM (fun st x => adapted.Sha1.update_adapted st x) s0 = ok s ∧
      Rep s (xs.flatMap bytesOf) :=
  update_seq_spec_of process_correct xs hdom

/-- Multi-call update equals one-shot: for any split `xs` of the bytes of `y`,
    updating with the pieces and updating once with `y` give the same digest,
    and that digest's bytes are `sha1` of the message. -/
theorem multi_update_eq_one_shot (xs : List (Slice Std.U8)) (y : Slice Std.U8)
    (hy : bytesOf y = xs.flatMap bytesOf) (hdom : inDomain (bytesOf y)) :
    ∃ s0 s s1 d d1, Sha1.new = ok s0 ∧
      xs.foldlM (fun st x => adapted.Sha1.update_adapted st x) s0 = ok s ∧
      adapted.Sha1.update_adapted s0 y = ok s1 ∧
      adapted.Sha1.digest_adapted s = ok d ∧ adapted.Sha1.digest_adapted s1 = ok d1 ∧
      d = d1 ∧ stateWords d.data = (sha1Words (bytesOf y)).toList := by
  obtain ⟨s0, s, h0, hs, hrep⟩ := update_seq_spec xs (hy ▸ hdom)
  obtain ⟨s0', h0', hrep0⟩ := new_spec
  have : s0' = s0 := by simp_all
  subst this
  obtain ⟨s1, hs1, hrep1⟩ := update_spec s0' [] y hrep0 (by simpa using hdom)
  rw [← hy] at hrep
  obtain ⟨d, hd, hwd⟩ := digest_spec s _ hrep hdom
  obtain ⟨d1, hd1, hwd1⟩ := digest_spec s1 _ hrep1 (by simpa using hdom)
  refine ⟨s0', s, s1, d, d1, h0, hs, hs1, hd, hd1, ?_, hwd⟩
  have hdata : d.data = d1.data := (Api.stateWords_inj _ _).mp (by rw [hwd, hwd1]; rfl)
  cases d; cases d1; simp_all

/-- Reachable refutation of E-SHA1-RESET (adapted derived `PartialEq`):
    hashing any 1–63 byte input whose first byte is nonzero and then calling
    `reset` gives a hasher that represents the empty message, like a fresh
    one, but does not compare equal to it. -/
theorem reset_not_eq_new (x : Slice Std.U8) (hlen : 0 < x.val.length ∧ x.val.length < 64)
    (hfirst : (bytesOf x).head? ≠ some 0#8) :
    ∃ s0 s1 s2 r, Sha1.new = ok s0 ∧ adapted.Sha1.update_adapted s0 x = ok s1 ∧
      Sha1.reset s1 = ok s2 ∧ Rep s2 [] ∧ Rep s0 [] ∧
      adapted.sha1_eq_adapted s2 s0 = ok r ∧ r = false := by
  obtain ⟨s0, h0, hrep0⟩ := new_spec
  obtain ⟨s1, h1, hrep1⟩ := update_spec s0 [] x hrep0 (by
    simp only [List.nil_append, inDomain, Update.bytesOf_length]; omega)
  obtain ⟨s2, h2, hrep2, hblk⟩ := reset_spec s1
  obtain ⟨r, hr, hiff⟩ := Compare.sha1_eq_spec s2 s0
  refine ⟨s0, s1, s2, r, h0, h1, h2, hrep2, hrep0, hr, ?_⟩
  cases r with
  | false => rfl
  | true =>
    exfalso
    have e : s2 = s0 := hiff.mp rfl
    -- In `s1`, the first buffered byte is the first byte of `x`.
    obtain ⟨hbuf, hbl, hlen0, hm, hdrop, -⟩ := hrep1
    simp only [List.nil_append] at hm hdrop
    have hxl := Update.bytesOf_length x
    have hl0 : s1.len.val = 0 := by
      have h3 : s1.len.val ≤ (bytesOf x).length := by rw [hm]; exact Nat.le_add_right _ _
      have h4 : (bytesOf x).length < 64 := by rw [hxl]; exact hlen.2
      have hlt : s1.len.val < 64 := Nat.lt_of_le_of_lt h3 h4
      have hdvd : 64 ∣ s1.len.val := Nat.dvd_of_mod_eq_zero hlen0
      obtain ⟨k, hk⟩ := hdvd
      rw [hk] at hlt ⊢; omega
    rw [hl0, List.drop_zero] at hdrop
    -- In `s0`, every buffer byte is zero.
    simp only [Sha1.new, ok.injEq] at h0
    have hb : s1.blocks.block = s0.blocks.block := by rw [← hblk, e]
    rw [hb, ← h0] at hdrop
    obtain ⟨b, bs, hx⟩ : ∃ b bs, bytesOf x = b :: bs := by
      cases h : bytesOf x with
      | nil =>
        have h0l : (bytesOf x).length = 0 := by rw [h]; rfl
        rw [hxl] at h0l; omega
      | cons b bs => exact ⟨b, bs, rfl⟩
    rw [hx] at hfirst hdrop
    have hpos : 0 < s1.blocks.len.val := by
      rw [hl0, Nat.zero_add] at hm; rw [← hm, hxl]; exact hlen.1
    simp [Array.repeat] at hdrop
    obtain ⟨n, hn⟩ : ∃ n, s1.blocks.len.val = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hn] at hdrop
    simp at hdrop
    exact hfirst (by simp [hdrop.1])

end Sha1Proofs
