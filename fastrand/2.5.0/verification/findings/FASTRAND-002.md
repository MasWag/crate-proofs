# FASTRAND-002 — An empty iterator can trigger a capacity panic

## Classification and scope

This is an open specification question for the allocation boundary of `Rng::choose_multiple` in fastrand 2.5.0. It was reproduced on 2026-12-14. The panic is confirmed. Whether to guarantee success for this argument is a separate API decision. No upstream issue was filed or fix checked.

The release archive, source lock, source file, build settings and local log have the [same pinned identities as FASTRAND-001](FASTRAND-001.md). The relevant [implementation](https://docs.rs/crate/fastrand/2.5.0/source/src/lib.rs) is at lines 430–442. The method describes a result length equal to the smaller of the requested amount and available count. It gives no explicit upper limit on the requested amount.

## Reproduction

```rust
let mut rng = fastrand::Rng::with_seed(1);
let result = rng.choose_multiple(std::iter::empty::<u8>(), usize::MAX);
assert!(result.is_empty());
```

On aarch64-apple-darwin this panics with `capacity overflow` before the assertion. The first allocation attempts to reserve usize::MAX bytes before inspecting the input. The capacity exceeds isize::MAX, regardless of available memory. Source inspection shows no RNG draw or iterator advance before this panic. The same empty input with amount 3 returns an empty vector.

Run `bash scripts/native.sh` from `fastrand/2.5.0` after setup. The [boundary test](../native/boundaries.rs) catches the expected panic and checks the message, so the script exits 0 on reproduction. Its SHA-256 is `80bf44c42da66cdf763100b9509a592cbe599584284a0ca79fd49bfa3634215c`. The local log `.work/native2.log` has SHA-256 `a34fe849fc1478bae97fe6d52a680560f96c6fcab712e8707e437662d74cc536`. Both opt-level 0 and 3 reproduced the panic with Rust 1.94.1 and the release's default features. This is native evidence only.

Document the allocation requirement or cap the initial reservation using a known upper size hint. Callers with a known finite collection can cap the requested amount at its length. No source change was applied.
