# ipnetwork 0.21.1 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Prefix and family

Let w be 32 for IPv4 and 128 for IPv6. For every address a and every u8 prefix p, new_checked returns Some of the pair (a,p) exactly when p ≤ w and None otherwise. The corresponding new returns Ok of the same network or Err(InvalidPrefix), respectively. IpNetwork::new preserves the address family on success. ip and prefix return the original components, including any host bits. is_ipv4 and is_ipv6 test the family tag.

## Address intervals

For p ≤ w, interpret addresses as unsigned big-endian numbers. Put N = 2^(w−p) and B = floor(a/N)·N. The network is the half-open interval [B, B+N). Its mask is 2^w−N, its network address B, and its broadcast address B+N−1. Membership means inclusion in this interval in the same family.

The release size target is min(N, 2^w−1), tagged by family for IpNetwork. In particular /w reports one and /0 saturates. A separate indexing obligation compares nth(i) with the mathematical address B+i for every i < N. At /0 the release checks i against the saturated size and rejects i = 2^w−1. IPv4 iteration also uses this shortened count. Prefix validation alone establishes neither interval operations nor iteration, parsing or netmask conversion.
