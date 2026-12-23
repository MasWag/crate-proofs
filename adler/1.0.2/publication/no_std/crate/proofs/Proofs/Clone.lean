module
public import Adler
public section
open Aeneas.Std
namespace adler

theorem clone_spec (s : Adler32) :
    Adler32.Insts.CoreCloneClone.clone s = .ok s := by rfl

theorem clone_from_spec (dst src : Adler32) :
    verify_clone_from dst src = .ok src := by rfl

theorem clone_from_default_connection (dst src : Adler32) :
    verify_clone_from dst src =
      core.clone.Clone.clone_from.default Adler32.Insts.CoreCloneClone dst src := by rfl
end adler
