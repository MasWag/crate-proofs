module
public import Proofs.PublicUpdate
public import HasherDefaults
public section
open Aeneas.Std
namespace adler

/-- Exactly the generated required Hasher methods; no checksum/update assumption. -/
def actualHasherDictionary : core.hash.Hasher Adler32 := {
  finish := Adler32.Insts.CoreHashHasher.finish
  write := Adler32.Insts.CoreHashHasher.write
}

def byteSlice (x : U8) : Slice U8 :=
  Array.to_slice (Array.make 1#usize [x])

theorem write_u8_default_connection (s : Adler32) (x : U8) :
    HasherDefaults.core.hash.Hasher.write_u8.default actualHasherDictionary s x =
      Adler32.Insts.CoreHashHasher.write s (byteSlice x) := by
  simp [HasherDefaults.core.hash.Hasher.write_u8.default, actualHasherDictionary, byteSlice, lift, bind_ok]

theorem hasher_write_u8_spec (s : Adler32) (x : U8) :
    ∃ out : Adler32,
      HasherDefaults.core.hash.Hasher.write_u8.default actualHasherDictionary s x = .ok out ∧
      observe out = run (observe s) [x] := by
  obtain ⟨out, hrun, hobs⟩ := write_slice_spec s (byteSlice x)
  refine ⟨out, ?_, ?_⟩
  · simpa only [write_u8_default_connection, Adler32.Insts.CoreHashHasher.write] using hrun
  · simpa [byteSlice, Array.to_slice, Array.make] using hobs
end adler
