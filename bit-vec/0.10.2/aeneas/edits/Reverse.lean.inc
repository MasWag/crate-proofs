module
public import Fresh.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace bit_vec
def core.num.U8.reverse_bits (b : Std.U8) : Result Std.U8 := ok ⟨b.bv.reverse⟩
end bit_vec
