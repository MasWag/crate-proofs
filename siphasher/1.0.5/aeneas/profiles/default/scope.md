# Verification scope

The profile uses the unchanged release with default features on the
little-endian aarch64-apple-darwin target. It checks zero-key and supplied-key
initialization and key access for both output sizes and both round schedules,
including the compatibility wrappers. The Hash128 conversion contracts give
the two 64-bit words in field order and their 128-bit concatenation, with the
second word occupying the high half.

The three public 128-bit finalizers return the two words computed by the
specified compression and finalization rounds from the represented internal
state, byte length and pending tail. The checked round refinement uses bitvector
addition modulo 2^64, XOR and fixed rotations. It covers the 1-3 and 2-4
schedules and the default wrapper.

The direct hash and streaming probes reached the raw-pointer operation
Unsupported operation: &raw mut in the release's load_int_le macro in
src/common.rs. The affected output includes the short-tail loader and full
block loops. Message ingestion, state linkage across writes, full one-shot
hash correctness, 64-bit finish, and cryptographic security properties are
outside the registered scope.
