# siphasher 1.0.5 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Word representation

Set B = 2^64. The numeric value of any Hash128 with words (h1,h2) is h1 + B·h2. Conversion from u128 x gives (x mod B, floor(x/B)), and conversion back gives that numeric value. On little-endian targets as_u128 returns the numeric value and as_u64 returns (h1,h2). On big-endian targets these two methods first reverse the bytes of each word. For either byte order, as_bytes gives the 16 little-endian digits of the numeric value in base 256.

## Key and initial state

For sip and sip128, keys returns the stored pair (k0,k1) for every hasher state. key encodes each word in eight little-endian bytes, in pair order. new_with_keys starts with these keys, zero length, empty tail and lanes given by bitwise XOR of (k0,k1,k0,k1) with the following hexadecimal words.

    736f6d6570736575  646f72616e646f6d  6c7967656e657261  7465646279746573

For sip128 additionally XOR the second lane with 0xee. new uses zero keys.

## Compression target

On a pair (x,y), mix by returning (z, rotl(y,r) XOR z) with z = (x+y) mod B and 64-bit rotation. One round mixes lanes (0,1) and (2,3) with rotations 13 and 16, rotates lane 0 left by 32, mixes (0,3) and (2,1) with rotations 21 and 17, then rotates lane 2 left by 32. Variants 1-3 and 2-4 use one and two rounds per compression and three and four per final round sequence respectively.

Representation and initial state contracts leave message loading, streaming, compression and final digest correctness as separate obligations. No security property follows from these targets.
