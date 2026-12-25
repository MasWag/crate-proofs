import BitVecRs
open Aeneas Aeneas.Std Result
example (i : Usize) :
    bit_vec.core.fmt.rt.Argument.new_debug bit_vec.core.fmt.DebugUsize i =
    Aeneas.Std.core.fmt.rt.Argument.new_debug Aeneas.Std.core.fmt.DebugUsize i := rfl
#print axioms bit_vec.BitVec.set
#print axioms bit_vec.BitVec.push
#print axioms bit_vec.BitVec.from_fn_general
