/- Deterministic observations from a pre-call seed, using unbounded arithmetic. -/
namespace Fastrand.Spec

def advance (s : Nat) : Nat := (s + 0x2d358dccaa6c78a5) % 2^64

def product (s : Nat) : Nat := advance s * (advance s ^^^ 0x8bb84b93962eacc9)

def word (s : Nat) : Nat := (product s % 2^64) ^^^ (product s / 2^64)

def word32 (s : Nat) : Nat := word s % 2^32

def word128 (s : Nat) : Nat := word s * 2^64 + word (advance s)

def coin (s : Nat) : Bool := word s % 2 == 0

def stateAt (s i : Nat) : Nat := (s + i * 0x2d358dccaa6c78a5) % 2^64

def wordAt (s i : Nat) : Nat := word (stateAt s i)

end Fastrand.Spec
