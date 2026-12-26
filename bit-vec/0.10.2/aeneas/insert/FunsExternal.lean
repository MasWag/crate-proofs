module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace bit_vec
-- Match the extracted Rust paths, including the fmt module and fmt method.
set_option linter.dupNamespace false
structure core.fmt.Display (_ : Type) where
  fmt : Unit
def core.fmt.num.imp.DisplayUsize.fmt := ()
def core.fmt.rt.Argument.new_display (_ : core.fmt.Display Std.Usize) (_ : Std.Usize) :
    Result Aeneas.Std.core.fmt.rt.Argument := ok ()
def MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter
    {T : Type _} (s : Slice T) := core.slice.Slice.iter_mut s
end bit_vec
