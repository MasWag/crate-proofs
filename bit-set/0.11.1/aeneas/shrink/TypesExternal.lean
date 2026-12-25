module
public import Aeneas
@[expose] public section
namespace bit_set
structure core.iter.adapters.take_while.TakeWhile (I P : Type _) where
  inner : I
  pred : P
  stopped : Bool
end bit_set
