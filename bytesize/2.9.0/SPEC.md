# bytesize 2.9.0 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Integral quantities

Model a ByteSize by a natural number of bytes in [0, M], where M = 2^64 − 1. The byte unit has weight 1. In order of increasing rank r from 1 through 6, the units kb, mb, gb, tb, pb, eb have weight 1000^r. The units kib, mib, gib, tib, pib, eib have weight 1024^r. Unit::bytes returns this weight.

For a u64 count n and weight w, ByteSize::from_unit_checked returns Some of n·w exactly when n ≤ floor(M/w), and None otherwise. The corresponding named ByteSize constructor requires this bound and returns n·w. ByteSize::b and as_u64 preserve every count, including M. is_zero is true exactly at zero.

## Arithmetic

For counts x and y, checked_add, checked_sub and checked_mul return Some of the integer sum, difference or product respectively when it belongs to [0, M], and None otherwise. The saturating variants clamp those same integers to [0, M]. checked_div returns None at divisor zero and Some of floor(x/y) otherwise. Multipliers and divisors are u64 values.

Parsing, formatting, generic input conversions and floating point rounding require separate contracts. Unchecked overflow lies outside the constructor domain.
