# Verification scope

The profile extracts the unchanged release on aarch64-apple-darwin with the
default features and ptrhash. Ordinary displacement computes
(d2 + d1 * f1 + f2) modulo 2^32. Ordinary table lookup first chooses a
displacement pair using the hash selector, then reduces the displaced
value modulo the output length. Both lengths must be positive and fit in
u32. PtrHash multiply-high reduction computes floor(x * limit / 2^32)
for every input and stays below every positive limit. The pilot hash
checks the release multiplier and bitwise mixing over all inputs.

Generic hashing, hash quality and collision freedom across a generated
table remain outside the proof scope.

The PtrHash table lookup also returns successfully with an output below len
when the pilot length and combined slot length are positive and fit in u32,
and every remap entry is below len. The proof uses the reduction range
theorems to justify both slice accesses. The theorem for this variant checks
output range and total success under these premises.

Selecting both generic hash functions produced unresolved external definitions
in the generated Lean, including SipHasher constructors, the Hasher write and
finish methods, and the PortableSipHasher trait methods. The strict extractor
rejected that model. The checked lookup contracts take hash words as inputs.
