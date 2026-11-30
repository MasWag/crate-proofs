# bitflags 2.13.2 verification

The [default profile](aeneas/profiles/default) verifies selected bit operations in the crate's own `u32` documentation example. It covers every input word, including words with retained unknown bits. It also verifies selected generic `Flags` defaults under explicit laws for the trait dictionary and its delegated calls.

The concrete model uses the unchanged crates.io release. The [generic extraction patch](aeneas/profiles/default/generic-source.patch) changes the iterator module's internal name and re-exports it as `iter` to avoid an emitted Lean name collision. The selected Rust function bodies match the release by source comparison. The generic contracts apply to the model extracted from that patched view.

- [Specification](aeneas/profiles/default/specification.md), [coverage](aeneas/profiles/default/coverage.md), and [theorem inventory](aeneas/profiles/default/theorems.json)
- [Results and reproducibility evidence](aeneas/profiles/default/results.md)
- [Native findings and reproducers](verification/findings/README.md) and [issue drafts](verification/findings/issue-drafts.md)
- [Iterator and generic aggregation extraction trials](verification/iterator-extraction.md)

From this version directory, prepare the pinned tools and source, fetch the locked dependencies once, and run verification on `aarch64-apple-darwin`.

```sh
bash scripts/setup.sh
cargo +1.94.1 fetch --locked
bash scripts/verify.sh --offline
```

Setup can reuse a compatible Lake dependency cache through `AENEAS_LAKE_CACHE`. See the [managed verification guide](../../verification/aeneas-management.md).
