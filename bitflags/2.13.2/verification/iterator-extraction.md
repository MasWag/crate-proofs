# Iterator and generic aggregation extraction probes

On 2026-11-30, Charon compiled and extracted the release `IterNames::next` and
`Iter::next` selections. Aeneas exited 1. The first error specifically for
`IterNames::next` was `Internal error, please file an issue` at the loop in
`src/iter.rs:111–144`. The same run reports unsupported nested borrows in the
default `Flags::all` and `Flags::from_name` bodies. The failed run is retained in
`.work/iter-probe`.

Five isolated copies preserve the iterator scan, declaration order and receiver
updates while changing the expression of the loop and shared borrows. Charon
succeeds in all five copies. Aeneas exits 1 for each.

| Local trial | Source change | Diagnostic for the scan |
| --- | --- | --- |
| `indexed` | Use a bounds-checked index loop in place of the `get` pattern | Unsupported nested borrows |
| `projected` | Project name and bits through separate helper functions | Unsupported nested borrows |
| `field_split` | Pass the flags slice, index, source and remaining state separately to the scan | Unsupported nested borrows in `next_named` |
| `delayed_name` | Scan for the value and look up its name after the loop | Unsupported nested borrows in `next_named` |
| `hoisted_len` | Compute the slice length before entering the scan | Internal error in `next_named` |

The indexed variants check the index against the same immutable slice length as
`get` does. They retain the early return for empty remaining state and update the
cursor before testing the current declaration. The split helper in the final
three variants borrows the actual state fields, preserving writes. Delayed name
lookup uses the last visited index on the successful branch. These are
source-reviewed correspondence arguments. The hoisted-length variant also passed
the 54 release library unit tests with `example_generated` using Rust 1.94.1
(`cargo +1.94.1 test --locked --offline --features example_generated --lib`).
No formal equivalence theorem was established.

The serial trace for `delayed_name` locates the rejection in
`InterpBorrows.destructure_abs`. The loop's slice length call leaves a
`@proj_shared_borrow` for `[Flag<B>]`. A `Flag<B>` contains a static string
reference, so obtaining a numeric length inside the loop still introduces a
nested-borrow abstraction. The `field_split` trace also identifies a projected
static borrow from `Flag::name`. Hoisting both operations still leaves the
internal error in the scan.

A separate generic `Flags::all` probe selects that default body and excludes
unrelated defaults. Replacing slice iteration by an indexed `while` loop with a
hoisted length preserves the left-to-right union and its empty initial value.
Both variants reach Aeneas and exit 1 on unsupported nested borrows. The release
diagnostic spans `src/traits.rs:148–150` and the indexed variant spans
`src/traits.rs:151–154`.

## Reproduction and local evidence

The trials use the crate's pinned Aeneas revision
`be86ab0f1989d04944292b345b24c435be3ad10a`, Charon revision
`08d7c9d50144bd84848212c24701253585e90d1f` and extraction Rust
`nightly-2026-09-17` for `aarch64-apple-darwin`. Cargo uses the version's
workspace manifest and lock copied into each trial, with the `example_generated`
feature and the inherited unused Creusot patch configuration. Charon reports
a fallback to rustc's default sysroot after Miri cannot write its sysroot cache.

Local-only directories `.work/iterator-adaptation` and
`.work/traits-all-adaptation` each contain a `run.sh`, extraction config, source
patches, command output, LLBC and a `SHA256SUMS` inventory. The inventory digests
are `194accdbeaadad12cb5b6f1b889c88812a9180f0eacdbc66b701a47ef066bd3d` for the
iterator trials and `54823135919e393f4e1e1212593517cd0022d8387ad2a5d2563715bcadf5f481`
for the generic aggregation trials. The locked release
tree in `.work/source` is unchanged. To repeat a variant, reset only the
corresponding source file in the trial copy from the locked release, apply the
variant patch from the workspace root with
`patch -d "$trial/.work/source" -p1 < "$trial/$variant.patch"`, then run
`bash "$trial/run.sh" "$variant-recheck"` with a new output name. The
`traits-all-adaptation/original` variant uses no patch. The diagnostic trace for
`delayed_name` was generated using the same Aeneas binary with
`-backend lean -sequential -log InterpBorrows,InterpLoopsFixedPoint` on that trial's
LLBC. The evidence is extraction failure and a separate native test run. No
partial generated model is used in a proof.
