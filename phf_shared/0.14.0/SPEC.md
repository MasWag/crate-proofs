# phf_shared 0.14.0 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Displacement

Let M = 2^32. For arbitrary u32 inputs the value of displace(f1,f2,d1,d2) is the unique integer in [0,M) congruent to f1·d1 + f2 + d2 modulo M. All products and sums in the specification use unbounded arithmetic.

For a nonempty displacement sequence D with length below M and map length 0 < n < M, choose (d1,d2) = D[g mod length(D)]. The ordinary get_index target is ((f1·d1 + f2 + d2) mod M) mod n. The two bounds ensure exact u32 length conversions and nonzero divisors. Empty tables and truncating lengths need separate analysis.

## Optional ptrhash feature

For all u32 x and L, fast_reduct32 returns floor(x·L/M), zero for L = 0 and strictly below L otherwise. For a u64 seed s and u8 pilot p, hash_pilot returns (0x517cc1b727220a95 · (s XOR p)) mod 2^64 with zero extension of p.

Arithmetic results alone do not establish portable key hashing, the ptrhash remapping algorithm or collision freedom of generator output.
