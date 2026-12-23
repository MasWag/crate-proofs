import UnicodeIdent

open Aeneas Aeneas.Std

namespace UnicodeIdentModel

def arrayVector {α : Type} {n : Usize} (a : Aeneas.Std.Array α n) : Vector α n.val :=
  ⟨a.val.toArray, by simp⟩

def bytes {n : Usize} (a : Aeneas.Std.Array (Aeneas.Std.Array U8 64#usize) n)
    (size : Nat) : Array Nat :=
  ((arrayVector a).flatMap (fun row => (arrayVector row).map (·.val))).toArray.extract 0 size

def startTrie : Array Nat := bytes unicode_ident.tables.TRIE_START 511
def continueTrie : Array Nat := bytes unicode_ident.tables.TRIE_CONTINUE 1793
def leaf : Array Nat := bytes unicode_ident.tables.LEAF 8064

def lookup (mask : Nat) (trie : Array Nat) (base : Nat) (cp : Nat) : Bool :=
  if cp < 128 then mask.testBit cp
  else
    let index := cp / 512
    let chunk := trie[if index < trie.size then index else 17]!
    let offset := base + chunk * 32 + cp / 8 % 64
    leaf[offset]!.testBit (cp % 8)

def xidStart := lookup unicode_ident.tables.ASCII_START.val startTrie 0
def xidContinue := lookup unicode_ident.tables.ASCII_CONTINUE.val continueTrie 3072

end UnicodeIdentModel
