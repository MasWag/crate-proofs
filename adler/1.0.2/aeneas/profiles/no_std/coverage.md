# Coverage ledger

The maintained contracts comprise11 public API mappings and54 named audit roots. Roots include auxiliary and connection theorems, not54 APIs. Final per-profile acceptance is recorded separately in results.md and evidence/summary.json.

| Operation | Formal contract / remaining boundary |
|---|---|
| new, Default::default | Initial raw state(1,0) |
| from_checksum / checksum | Exact decoding/packing for every u32 and raw pair of u16 halves |
| write_slice / adler32_slice | Total successful scalar recurrence over every raw state/representable slice; actual full optimized compute core including chunk/tail arithmetic |
| Hasher::write / finish | Same update / packed checksum zero-extended to u64 |
| Clone::clone | Actual derived body returns the complete source state |
| Clone::clone_from | Additive wrapper calls pinned Clone default model and returns source state; exact default connection checked |
| Hasher::write_u8 | Actual separately regenerated generic core default body, specialized to dictionary of actual generated write/finish; all-state singleton-byte update, no assumed application correctness |
| Hasher::write_u16/u32/u64/u128/usize | Actual defaults reach invalid scalar-to-byte-array transmute in to_ne_bytes; frozen backend has no to_ne_bytes builtin |
| Hasher::write_i8/i16/i32/i64/i128/isize | Actual signed defaults delegate to corresponding unsigned methods; builtin Hasher record omits those method fields. Concrete extraction emits invalid Lean, and wider unsigned delegates additionally hit transmute |
| Generic BufRead adler32 | IO Error→Repr→NonNull unsupported pointer type pattern; minimal independent identity reproduction archived |
| Debug::fmt | Existing backend maps DebugStruct/Formatter observations to simplified unit/success model, insufficient for actual formatting/error specification; concrete diagnostics archived, no vacuous theorem claimed |
| Copy | Marker trait, no callable method body to map |
| Nightly write_length_prefix/write_str | Unstable hasher_prefixfree_extras methods unavailable to selected stable native configuration. Not claimed proved or experimentally ruled out; direct probes remain unattempted |

Original release core extraction fails at the fixed-four-lane mutable iterator zip. Exactly three helper loops are unrolled in index order; full compute and public library remain unchanged. check-adaptation.py verifies this boundary. Additive wrappers select actual inherited defaults, without replacing their bodies; check-extensions.py verifies derived source exactly. Clone clone_from uses the pinned standard-library Clone default model; Hasher write_u8 uses a separately regenerated actual Rust default body, with exact dictionary connection. No Aeneas or Charon patch and no new axiom/model substitute.

Broader full monomorphization was investigated as a workaround for Hasher fields, but the frozen Aeneas prepass rejects its concrete array/slice representation, including the one-byte array itself. Wider byte-encoding models were inspected: to_le_bytes/to_be_bytes exist for fixed widths but no to_ne_bytes model, and pointer widths are excluded. No external-default rewrite is claimed as proof of the original inherited body.

Native tests/differential observations remain separate finite evidence. Source-to-adaptation correspondence is reviewed and exact-change checked; it is not a Lean theorem establishing Rust source-to-source equivalence. Translator/library-model faithfulness remains trusted. See verification/remaining-methods.md and integer-boundary archive for reproducible remaining-method diagnostics. No confirmed implementation bug has been identified.

Configuration: --no-default-features, macOS arm64. BufRead is absent. Both generated models are regenerated independently; accepted theorem runs establish no_std coverage, rather than native tests or similarity.
