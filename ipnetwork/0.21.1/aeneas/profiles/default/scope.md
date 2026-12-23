# Verification scope

The profile checks the unchanged registry release on aarch64-apple-darwin with
default features. IPv4 and IPv6 prefix constructors accept exactly 0–32 and
0–128 respectively, preserve the supplied address and prefix, and choose the
specified error or empty option otherwise. The family-dispatch constructor
applies the same checks. Address, prefix and family accessors have total
contracts. Network size is the address count capped at the maximum of the
corresponding unsigned return width. Its premise restricts modeled values to
the prefix range enforced by the constructors.

The explicit probe of IPv4 and IPv6 network, broadcast, mask, contains and nth
with selected standard-library address conversions reached unsupported
transmutations between byte arrays and integer types in core::net::ip_addr and
core::num. The extractor rejected the partial model. CIDR membership, range
iteration, parsing, and address-bit masking remain unproved in this profile.
