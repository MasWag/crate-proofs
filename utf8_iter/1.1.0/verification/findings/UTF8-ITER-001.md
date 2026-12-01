# UTF8-ITER-001 — Caught front-handler panics leave stale byte indices

## Identity and classification

- Crate/version `utf8_iter/1.1.0`.
- Component and kind are release implementation and a conditional index-invariant defect during unwind recovery.
- Confidence is reproduced at pinned inputs. Resolution is open.
- First observed and last reproduced on 2026-12-02 (Asia/Tokyo).
- No upstream report filed for this investigation. The same relevant code and
  wording appear on upstream `main` at
  [17ac91ec](https://github.com/hsivonen/utf8_iter/blob/17ac91ec5c6e18cf31a38dc1c0a704aebd35bb1f/src/indices.rs).
  That revision was checked by source inspection. The upstream issue collection
  contained two closed pull requests and no matching standalone issue.
  [Issue collection](https://api.github.com/repos/hsivonen/utf8_iter/issues?state=all&per_page=100)

## Pinned inputs

The [source lock](../../source.lock.json) has SHA-256
`80e28e849e90cc6b962ec64795d09182b8fa2b20c554273927a59da7f1be4281`.
The registry archive SHA-256 is
`af3bd9d3e571c26fcce9d033b87ea5ab061b8d2ffe9b7a5675d810d68f03edf0`.
The [native environment](../native/README.md) uses pinned `utf_types` 1.0.0,
Rust 1.94.1, default features, `aarch64-apple-darwin`, dev overflow checks and
unwinding. The affected source is release `src/indices.rs`, both generic
`Iterator::next` implementations, and the inner consumption in
`src/handler.rs` and `src/str.rs`.

## Expected and observed behavior

The generic iterators yield decoded items paired with their positions in the
original input. In `ab`, if a front callback unwinds after advancing the
remainder to `b`, a recovered iterator preserving that index invariant would
yield `Some((1, 'b'))`. The API describes byte positions but gives no explicit
contract for continuing after a caught handler panic.

A stateless handler panics on `a` and returns other characters normally.
After the caller catches the panic from `next()`, both APIs expose `b` as the
remaining input and `offset()` is zero. The byte-slice iterator's subsequent
`next()` and the string iterator's subsequent `next_back()` both return
`Some((0, 'b'))`. The control with a caught `next_back()` panic on `ba`
preserves `Some((0, 'b'))` for the only remaining character. Front iteration
with the built-in handler returns the original index as expected.

The caller explicitly uses `AssertUnwindSafe` to retain a mutable iterator
across `catch_unwind`. Rust's `UnwindSafe` documentation describes the
mutable-reference restriction and possible visibility of logical invariant
breaks. A handler can reproduce the behavior without mutating its own state.
[UnwindSafe documentation](https://doc.rust-lang.org/std/panic/trait.UnwindSafe.html)

## Reproduction

From `utf8_iter/1.1.0/verification/native`, using the cached archives and
Rust 1.94.1, run:

```sh
cargo +1.94.1 run --offline --locked --target-dir ../../.work/native-target --bin caught-panic
```

[Reproducer](../native/src/bin/caught-panic.rs) SHA-256
`6753b94455e72d3ce5cd563d114c73b417e07443cac69c82de6d702332306fba`.
Exit 0 reproduced the stated observations and controls. The native output is
local-only at version-relative `.work/native-logs/caught-panic.log`, SHA-256
`3d299057c456aed3953bcc2781e72ca488fc421427757fe03254039c0400a22b`.
The primary independently reran the same command on 2026-12-02 with matching observations.

## Cause and scope

The inner iterator advances before invoking the callback. The index adapter
updates its front offset only after the callback returns, so unwinding leaves
the cursor and offset out of sync. Both directions subsequently use the stale
offset to compute returned indices. This observation requires reuse after
unwinding and concerns logical byte positions. The ordinary decoding checks and
normal-return contracts do not cover that recovery behavior.

One possible regression target is to commit front consumption and offset as a
single logical update before invoking a handler. This change has not been
implemented or tested.
