# Verification scope

The profile checks the unchanged registry release on aarch64-apple-darwin with
default features. The twelve scaled integer constructors take a mathematical
product below 2^64 as a premise. The exact byte constructor, byte accessor and
zero predicate have total contracts. The unit factors and checked constructor
cover all thirteen unit variants, including rejection of products that exceed
the byte representation. The checked arithmetic contracts characterize
success and rejection, and the saturating addition and subtraction contracts
give the clamped result.

The release's saturating multiplication reaches an opaque standard-library
call by default. Selecting the matching Rust body exposes an
Unimplemented binary operation error in core/src/num/uint_macros.rs.
Formatting, parsing, floating-point conversions, generic free-function unit
constructors and trait operators are outside the registered scope.
