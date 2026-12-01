# Hamming extraction and source correspondence

With Aeneas `be86ab0f1989d04944292b345b24c435be3ad10a`, Charon
`08d7c9d50144bd84848212c24701253585e90d1f` and Rust
`nightly-2026-09-17` on `aarch64-apple-darwin`, fresh extraction of
`crate::generic_hamming` from the locked release reached Aeneas but exited 1.
Aeneas emitted four errors at the release loop in `src/lib.rs:61–72`.
The diagnostics were `Could not find: type_var_id: 0 from ExtractBase.Item`
and the same for `type_var_id: 1`, each twice. The partial output is
excluded from the proof.

To reproduce after managed setup, activate the pinned `aeneas/bin` and
`aeneas/charon/bin` from the repository tool cache on PATH. From the registered
workspace run the shared extractor against the unmodified release target.

```bash
probe="$(mktemp -d .work/release-hamming.XXXXXXXX)"
RUSTUP_TOOLCHAIN=nightly-2026-09-17 python3.11 ../../../scripts/aeneas-extract.py . \
  --config aeneas/profiles/default/extraction.json --output "$probe/extracted"
```

The [patch](hamming.patch) preserves both public input types and both item
types. Rust evaluates the call arguments left to right, so conversion of
the two inputs occurs in the release order. The private helper owns the
two resulting iterator states and contains the unchanged loop. The loop
still calls both iterators in order at the terminating step, invokes
`PartialEq::ne` for each yielded pair, increments the same `usize` counter,
and distinguishes exhaustion of both iterators from exhaustion of one.
The refactor focuses the extracted loop on the iterator's concrete generic
state parameters. The checked theorem covers the adapter's translated
body. Source review and [native trace tests](hamming-native.rs) support
correspondence, including drop order in the exercised cases.

SHA-256 of the release `src/lib.rs` is
`6f0b31f95526ccc0a88ed788b6be9b929bd8ee32fd0c3f38b0399cb7e63954e3`.
SHA-256 of the derived file is
`98982e617b2535dfd3696dc83d2c747d1ed6daa4590fd6cfa09722ad252afd8b`.
