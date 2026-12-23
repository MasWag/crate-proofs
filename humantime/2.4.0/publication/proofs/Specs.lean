/-!
# humantime 2.4.0 default-profile contracts (Lean statement of specification.md)

`isLeap` is the Gregorian rule exactly as written in the adapted profile's frozen
specification model (`HumantimeSpec.isLeap`); it is restated here so that this
profile's package is self-contained.
-/

namespace HumantimeDefaultSpec

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

end HumantimeDefaultSpec
