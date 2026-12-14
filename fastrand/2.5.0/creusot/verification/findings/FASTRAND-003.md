# FASTRAND-003 — Creusot backend panic on a byte string

This is an open tool defect reproduced on 2026-12-14 with Creusot 0.14.0,
nightly-2026-08-03 and the [pinned tool installation](../../toolchain.lock.json)
on aarch64-apple-darwin. No upstream report was filed or fix checked.
The [release lock](../../../source.lock.json) pins the source used in
the initial probe. The crate uses byte strings for its ASCII alphabets.

A minimal input independent of the crate is

```rust
extern crate creusot_std;
pub fn letters() -> &'static [u8] { b"abc" }
```

A supported translation or a diagnostic for an unsupported expression is
expected. Instead `cargo creusot --only coma -- --lib --locked --offline`
failed before proving, with a compiler panic at
`creusot/src/backend/term.rs:567:43` and the message `not yet implemented`.
The modeled release without default features reached the same location.
A control returning its input byte slice translated. There is no observed
Rust runtime failure associated with this probe.

From the Creusot workspace run `bash scripts/probe.sh`. It records the failed
compilation as `literal failed` and the positive control as `identity translated`.
The script itself exits 0 after collecting diagnostics. The original
[local archive](../../evidence/diagnostics.json) SHA-256 is
`c17303f4e70c61f25f7bb0fe11f0fd7d13b3af2a5df82f7c60d765f3b9913091`.
Member `payload/literal.log` has SHA-256
`0e70924b68ebac620cab0225e0b510861ff25d45b91b8cf1a87632238c964065`.
The workaround computes the ASCII code by index. Release equivalence remains
a separate obligation.
