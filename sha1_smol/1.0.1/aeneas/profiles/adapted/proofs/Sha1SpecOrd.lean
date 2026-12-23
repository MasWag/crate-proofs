/-
  Round 2 specification helpers for sha1_smol 1.0.1 (comparison traits).

  Self-contained core Lean (no imports beyond the prelude, no Mathlib, no
  Aeneas), namespace `Sha1Spec`, so it compiles standalone next to
  `Sha1Spec.lean` without depending on it.  Values are observed as natural
  numbers (`u8`/`u32`/`u64` → `.val` or `.bv.toNat`); Rust's integer `Ord`
  is the order of these naturals.

  These are specification definitions only.  They state what the release
  `Ord`/`PartialOrd` impls are intended to compute (contracts C-SHA1-ORD,
  C-DORD, C-DORD-PARTIAL in specification.md).
-/

namespace Sha1Spec

/-- Lexicographic comparison of finite sequences of naturals, as Rust's
    `Ord` for slices: compare elementwise from the front; the first
    difference decides; a proper prefix is `lt`. -/
def lexCmpNat : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    match compare a b with
    | .eq => lexCmpNat as bs
    | o => o

/-- Lexicographic combination: the first component decides unless it is `eq`
    (Rust's derived/tuple `Ord`, `Ordering::then`). -/
def thenCmp (o₁ o₂ : Ordering) : Ordering :=
  match o₁ with
  | .eq => o₂
  | o => o

/-- Release `Ord for Blocks`: `(len, &block[..])` tuple order. -/
def blocksCmp (len₁ : Nat) (block₁ : List Nat) (len₂ : Nat) (block₂ : List Nat) : Ordering :=
  thenCmp (compare len₁ len₂) (lexCmpNat block₁ block₂)

/-- Raw fields of a `Sha1` hasher, observed as naturals, in declaration order:
    `state.state : [u32; 5]`, `blocks.len : u32`, `blocks.block : [u8; 64]`,
    `len : u64`. -/
structure Sha1Fields where
  state  : List Nat
  bufLen : Nat
  block  : List Nat
  len    : Nat
  deriving DecidableEq, Repr

/-- Intended (C-SHA1-ORD) result of derived `Ord::cmp` for `Sha1`:
    fields in declaration order (`state`, `blocks`, `len`); `state` compared
    as `[u32; 5]` (lexicographic), `blocks` by the release's custom
    `Blocks::cmp`, `len` as `u64`. -/
def sha1Cmp (x y : Sha1Fields) : Ordering :=
  thenCmp (lexCmpNat x.state y.state)
    (thenCmp (blocksCmp x.bufLen x.block y.bufLen y.block)
      (compare x.len y.len))

/-- Flattened form: one lexicographic comparison of
    `state ++ [bufLen] ++ block ++ [len]`.  Equal to `sha1Cmp` whenever the
    components have their fixed lengths 5 and 64 (as every Rust value does). -/
def sha1Key (x : Sha1Fields) : List Nat :=
  x.state ++ [x.bufLen] ++ x.block ++ [x.len]

/-- Intended (C-DORD) result of derived `Ord::cmp` for `Digest`: the five
    words compared lexicographically as unsigned integers. -/
def digestCmp (w₁ w₂ : List Nat) : Ordering := lexCmpNat w₁ w₂

/-- Rust's `partial_cmp` for a total order: `Some ∘ cmp`
    (C-SHA1-ORD second part, C-DORD-PARTIAL). -/
def partialOfCmp (o : Ordering) : Option Ordering := some o

/-! Sanity checks of the definitions (kernel evaluation only). -/

example : lexCmpNat [1, 2] [1, 3] = .lt := by decide
example : lexCmpNat [1, 2] [1, 2] = .eq := by decide
example : lexCmpNat [2] [1, 9] = .gt := by decide
example : lexCmpNat [1] [1, 0] = .lt := by decide

/-- Stale buffer bytes are observed: two hashers that differ only at a
    buffer position `≥ bufLen` compare unequal (finding SHA1-004). -/
example :
    sha1Cmp { state := [0,0,0,0,0], bufLen := 0, block := 1 :: List.replicate 63 0, len := 0 }
            { state := [0,0,0,0,0], bufLen := 0, block := List.replicate 64 0, len := 0 }
      = .gt := by decide

/-- Flattened and nested forms agree on a sample with fixed component lengths. -/
example :
    let x : Sha1Fields := { state := [1,2,3,4,5], bufLen := 3, block := List.replicate 64 7, len := 64 }
    let y : Sha1Fields := { state := [1,2,3,4,5], bufLen := 3, block := List.replicate 64 7, len := 128 }
    sha1Cmp x y = lexCmpNat (sha1Key x) (sha1Key y) := by decide

end Sha1Spec
