import Proofs.Pruning
import Proofs.Restricted

/-! From the parser to the exhaustive semantics: spec-token well-formedness
produced by `GlobSpec.parseFrom`, well-formedness of the release token stream
(`WFT`), and the release's collapsing of `**` as an `IM`-equivalence. -/

open glob GlobSpec

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace GlobProofs

def isRecTok : Tok → Bool
  | .recDir => true
  | .recAll => true
  | _ => false

def nextCs : Tok → Bool
  | .lit c => (c == '/')
  | .recDir => true
  | _ => false

/-- Spec-token well-formedness produced by the parser: `**` tokens only at a
component start, and a trailing `**` only last. -/
def SWF : Bool → List Tok → Prop
  | _, [] => True
  | cs, t :: S => (isRecTok t = true → cs = true) ∧ (t = .recAll → S = []) ∧ SWF (nextCs t) S

theorem map_cons_ok {t : Tok} {e : Except (Nat × ErrKind) (List Tok)} {S : List Tok}
    (h : (t :: ·) <$> e = .ok S) : ∃ S', e = .ok S' ∧ S = t :: S' := by
  cases e with
  | error x => cases h
  | ok S' => exact ⟨S', rfl, by cases h; rfl⟩

theorem parse_SWF : ∀ n (p : List Char), p.length = n → ∀ pos cs S, parseFrom pos cs p = .ok S → SWF cs S := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p hp pos cs S h
  match p with
  | [] => rw [pf_nil] at h; cases h; trivial
  | c :: r =>
    simp only [List.length_cons] at hp
    by_cases hq : c = '?'
    · subst hq; rw [pf_q] at h
      obtain ⟨S', h1, rfl⟩ := map_cons_ok h
      exact ⟨by simp [isRecTok], by simp, ih r.length (by omega) r rfl _ _ _ h1⟩
    by_cases hs : c = '*'
    · subst hs
      match r with
      | [] =>
        rw [pf_s1 _ _ _ (by simp)] at h
        obtain ⟨S', h1, rfl⟩ := map_cons_ok h
        exact ⟨by simp [isRecTok], by simp, ih 0 (by omega) [] rfl _ _ _ h1⟩
      | d :: r2 =>
        by_cases hd : d = '*'
        · subst hd
          match r2 with
          | [] =>
            rw [pf_s2nil] at h
            by_cases hcs : cs = true
            · rw [if_pos hcs] at h; cases h
              exact ⟨fun _ => hcs, fun _ => rfl, trivial⟩
            · rw [if_neg hcs] at h; cases h
          | e :: r3 =>
            by_cases he : e = '*'
            · subst he; rw [pf_s3] at h; cases h
            by_cases hsl : e = '/'
            · subst hsl
              rw [pf_s2slash] at h
              by_cases hcs : cs = true
              · rw [if_pos hcs] at h
                obtain ⟨S', h1, rfl⟩ := map_cons_ok h
                exact ⟨fun _ => hcs, by simp, ih r3.length (by simp at hp ⊢; omega) r3 rfl _ _ _ h1⟩
              · rw [if_neg hcs] at h; cases h
            · rw [pf_s2other _ _ _ _ he hsl] at h
              split at h <;> cases h
        · rw [pf_s1 _ _ _ (by simp [hd])] at h
          obtain ⟨S', h1, rfl⟩ := map_cons_ok h
          exact ⟨by simp [isRecTok], by simp, ih (d :: r2).length (by simp at hp ⊢; omega) _ rfl _ _ _ h1⟩
    by_cases hb : c = '['
    · subst hb
      rw [pf_br] at h
      split at h
      · cases h
      · rename_i neg body rest hbr
        have hlen := bracket_length hbr
        obtain ⟨S', h1, rfl⟩ := map_cons_ok h
        refine ⟨by split <;> simp [isRecTok], by split <;> simp, ?_⟩
        have : nextCs (if neg = true then Tok.except (setItems body) else Tok.within (setItems body)) = false := by
          split <;> rfl
        rw [this]
        exact ih rest.length (by omega) rest rfl _ _ _ h1
    · rw [pf_lit _ _ _ _ hq hs hb] at h
      obtain ⟨S', h1, rfl⟩ := map_cons_ok h
      exact ⟨by simp [isRecTok], by simp, ih r.length (by omega) r rfl _ _ _ h1⟩

/-! ## Well-formedness of the compiled token stream -/

def lastOK (toks : List MTok) : Prop :=
  toks.getLast? = none ∨ toks.getLast? = some (.char 47) ∨ toks.getLast? = some .anyRec

theorem WFT_append : ∀ (l : List MTok) (t : MTok), WFT (l ++ [t]) ↔ WFT l ∧ (t = .anyRec → lastOK l)
  | [], t => by simp [WFT, lastOK]
  | a :: l, t => by
    have ih := WFT_append l t
    simp only [List.cons_append, WFT]
    rw [ih]
    cases l with
    | nil =>
      simp [WFT, lastOK]
      constructor
      · rintro ⟨_, h⟩ ht; subst ht; rcases h rfl with h | h <;> simp [h]
      · intro h; exact ⟨trivial, fun ht => by subst ht; rcases h rfl with h | h <;> simp_all⟩
    | cons b l =>
      have hl : lastOK (a :: b :: l) ↔ lastOK (b :: l) := by simp [lastOK, List.getLast?_cons_cons]
      rw [hl]
      simp only [List.cons_append, List.head?_cons]
      tauto

theorem compile_WFT : ∀ (S : List Tok) (toks : List MTok) (r h cs : Bool), SWF cs S → WFT toks →
    (cs = true → lastOK toks) → WFT (compileFrom (toks, r, h) S).1
  | [], toks, r, h, cs, _, hw, _ => by simpa [compileFrom] using hw
  | t :: S, toks, r, h, cs, hs, hw, hl => by
    obtain ⟨hs1, hs2, hs3⟩ := hs
    simp only [compileFrom, List.foldl_cons]
    show WFT (compileFrom (stepTok (toks, r, h) t) S).1
    cases t with
    | lit c =>
      apply compile_WFT S _ _ _ (c == '/') hs3
      · exact (WFT_append _ _).mpr ⟨hw, fun h => by cases h⟩
      · intro hc; right; left
        have : c = '/' := by simpa using hc
        subst this; simp [stepTok]; rfl
    | any => exact compile_WFT S _ _ _ false hs3 ((WFT_append _ _).mpr ⟨hw, fun h => by cases h⟩) (by simp)
    | star => exact compile_WFT S _ _ _ false hs3 ((WFT_append _ _).mpr ⟨hw, fun h => by cases h⟩) (by simp)
    | within i => exact compile_WFT S _ _ _ false hs3 ((WFT_append _ _).mpr ⟨hw, fun h => by cases h⟩) (by simp)
    | except i => exact compile_WFT S _ _ _ false hs3 ((WFT_append _ _).mpr ⟨hw, fun h => by cases h⟩) (by simp)
    | recDir =>
      have hcs := hs1 rfl
      have hlt := hl hcs
      simp only [stepTok]
      unfold recActM
      split
      · rename_i hh
        apply compile_WFT S _ _ _ true hs3 hw
        intro _; right; right; exact hh.2
      · apply compile_WFT S _ _ _ true hs3 ((WFT_append _ _).mpr ⟨hw, fun _ => hlt⟩)
        intro _; right; right; simp
    | recAll =>
      have hcs := hs1 rfl
      have hlt := hl hcs
      have hS := hs2 rfl
      subst hS
      simp only [stepTok, compileFrom, List.foldl_nil]
      unfold recActM
      split
      · exact hw
      · exact (WFT_append _ _).mpr ⟨hw, fun _ => hlt⟩

/-! ## Collapsing of `**` -/

def ntok : Tok → MTok
  | .recDir => .anyRec
  | .recAll => .anyRec
  | t => convTok t

def ncomp (S : List Tok) : List MTok := S.map ntok

theorem IM_append_congr (o : MatchOptions) (X Y : List MTok) (hXY : ∀ ps s, IM o X ps s ↔ IM o Y ps s) :
    ∀ (P : List MTok) ps s, IM o (P ++ X) ps s ↔ IM o (P ++ Y) ps s
  | [], ps, s => hXY ps s
  | t :: P, ps, s => by
    simp only [List.cons_append, IM]
    split
    · constructor
      · rintro ⟨m, hm, hc, hi⟩; exact ⟨m, hm, hc, (IM_append_congr o X Y hXY P _ _).mp hi⟩
      · rintro ⟨m, hm, hc, hi⟩; exact ⟨m, hm, hc, (IM_append_congr o X Y hXY P _ _).mpr hi⟩
    · cases s with
      | nil => simp
      | cons c s =>
        simp only []
        rw [IM_append_congr o X Y hXY P]

end GlobProofs
