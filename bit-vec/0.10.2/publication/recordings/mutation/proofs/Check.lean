import BitVecRs
open Aeneas Aeneas.Std Result
example (i : Usize) :
    bit_vec.core.fmt.rt.Argument.new_debug bit_vec.core.fmt.DebugUsize i =
    Aeneas.Std.core.fmt.rt.Argument.new_debug Aeneas.Std.core.fmt.DebugUsize i := rfl
#print axioms bit_vec.BitVec.pop
#print axioms bit_vec.BitVec.truncate
#print axioms bit_vec.BitVec.grow
#print axioms bit_vec.BitVec.split_off
example (i : Usize) :
    bit_vec.core.fmt.rt.Argument.new_display bit_vec.Usize.Insts.CoreFmtDisplay i =
    Aeneas.Std.core.fmt.rt.Argument.new_display ⟨Aeneas.Std.core.fmt.num.imp.DisplayUsize.fmt⟩ i := rfl
#print axioms bit_vec.BitVec.insert
#print axioms bit_vec.BitVec.clear
#print axioms bit_vec.BitVec.fill
#print axioms bit_vec.BitVec.set_all
#print axioms bit_vec.BitVec.negate
#print axioms bit_vec.BitVec.to_bytes
#print axioms bit_vec.BitVec.append
