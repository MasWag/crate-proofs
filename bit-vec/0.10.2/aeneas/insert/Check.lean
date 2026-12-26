import BitVecRs
open Aeneas Aeneas.Std Result
example (i : Usize) :
    bit_vec.core.fmt.rt.Argument.new_display bit_vec.Usize.Insts.CoreFmtDisplay i =
    Aeneas.Std.core.fmt.rt.Argument.new_display ⟨Aeneas.Std.core.fmt.num.imp.DisplayUsize.fmt⟩ i := rfl
