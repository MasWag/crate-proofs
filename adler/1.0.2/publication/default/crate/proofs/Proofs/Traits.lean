module
public import Proofs.PublicUpdate
public section
open Aeneas.Std
namespace adler

theorem default_spec :
    Adler32.Insts.CoreDefaultDefault.default = .ok { a := 1#u16, b := 0#u16 } := by rfl

theorem hasher_write_spec (s : Adler32) (bytes : Slice U8) :
    ∃ out : Adler32,
      Adler32.Insts.CoreHashHasher.write s bytes = .ok out ∧
      observe out = run (observe s) bytes.val := by
  exact write_slice_spec s bytes

theorem hasher_finish_spec (s : Adler32) :
    ∃ out : U64, Adler32.Insts.CoreHashHasher.finish s = .ok out ∧
      out.val = s.b.val * 65536 + s.a.val := by
  obtain ⟨sum, hsum, hval⟩ := checksum_spec s
  refine ⟨core.convert.num.FromU64U32.from sum, ?_, ?_⟩
  · simp [Adler32.Insts.CoreHashHasher.finish, hsum]
  · simpa only [core.convert.num.FromU64U32.from_val_eq] using hval
end adler
