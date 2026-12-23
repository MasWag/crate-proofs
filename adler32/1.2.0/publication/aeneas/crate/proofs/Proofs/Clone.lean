import Proofs.Codec

open Aeneas.Std Result

namespace adler32

theorem clone_spec (s : RollingAdler32) :
    RollingAdler32.Insts.CoreCloneClone.clone s = .ok s := by
  cases s
  simp only [RollingAdler32.Insts.CoreCloneClone.clone, core.clone.impls.CloneU32.clone,
    lift, bind_ok]

theorem default_spec :
    RollingAdler32.Insts.CoreDefaultDefault.default = .ok ⟨1#u32, 0#u32⟩ :=
  new_spec

theorem clone_from_spec (dst src : RollingAdler32) :
    RollingAdler32.Insts.CoreCloneClone.clone_from dst src = .ok src := by
  exact clone_spec src

theorem clone_from_default_connection (dst src : RollingAdler32) :
    RollingAdler32.Insts.CoreCloneClone.clone_from dst src =
      core.clone.Clone.clone_from.default RollingAdler32.Insts.CoreCloneClone dst src := by
  rfl


end adler32
