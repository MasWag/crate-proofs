# bit-vec 0.10.2

This workspace checks selected contracts of the published crates.io release
`bit-vec` 0.10.2, the newest version on crates.io on 2026-12-14 (published
2026-11-10). The archive SHA-256 is
`72503af1e72be411d74ca45cd6b309878fcb35354e252fc2a3a8bda3a97082a0`. The archive
identifies upstream commit `3de27646deb47a4bd01a6ebfc29e973f5fa32506` (path `vec`)
of `contain-rs/bit-vec`. [`source.lock.json`](source.lock.json) inventories every
archive file, and the restored tree stays under the ignored `.work/source`.

Profiles ([`aeneas/profiles.toml`](aeneas/profiles.toml)):

- [`default`](aeneas/profiles/default): unchanged release bodies. It covers
  constructors, `get`, `len`/`is_empty`, `Index`, `Clone`, `storage`/`blocks`, and the
  owning iterator `IntoIter`.
- [`iter`](aeneas/profiles/iter): unchanged release bodies of `iter`,
  `Iter::next` and `Iter::next_back`. They sit in a separate Lean package
  because Charon translates the full `Iterator for Iter` impl, with axioms,
  when it is selected together with the default entries.
- [`adapted`](aeneas/profiles/adapted): add-only rewrites, in
  [`src/adapted.rs`](aeneas/profiles/adapted/patches/adapted-bodies.patch), of release
  bodies that call standard-library items with no Aeneas model (`Vec::pop`,
  `truncate`, `drain`, `zip` over `IterMut`, iterator adapters, formatted panic
  messages). The release-to-adapted correspondence rests on source review and
  native differential tests
  ([`tests/differential.rs`](aeneas/profiles/adapted/patches/adapted-bodies.patch)),
  not on a formal equivalence proof.

The local [counting supplement](aeneas/counts/README.md) checks the unchanged
`count_ones` and `count_zeros` iterator pipelines, including the exact checked
overflow condition for summing padded zeros.
The [shortening supplement](aeneas/shorten/README.md) checks the release
`truncate` and `pop` bodies with explicit models for the underlying vector operations.
The [joint mutation replay](aeneas/mutation/README.md) checks eleven release methods, including growth, insertion, splitting, concatenation and byte export.

Additional Aeneas checks cover [block predicates](aeneas/predicates/README.md),
[borrowed iteration](aeneas/range/README.md) and [access and mutation](aeneas/access/README.md).
The latter proves the index bounds for `get_unchecked` and states the
library read premise needed for its value result.

A separate [Creusot workspace](creusot/README.md) (Creusot 0.14.0, own toolchain and
runner) checks the primitive `BitBlock` `bits`/`one`/`zero` impls and the empty
constructors, including `BitVec::<u32>::new`/`with_capacity`, on an annotation-only copy of
the release source. The local follow-up includes byte conversion on all five primitives, block iterator
consumption and exact size hints, plus storage preservation during shrinking and
conditional reservation. [Creusot results](creusot/results.md) distinguish these
checks from the earlier publication draft.

See the [specification](aeneas/profiles/default/specification.md), the
[adapted specification](aeneas/profiles/adapted/specification.md), the
[API inventory](aeneas/profiles/default/api-inventory.md), the per-profile
`results.md`, and the [native findings](verification/findings/README.md).

All theorems are generic over `B: BitBlock`. They assume the `LawfulBlock` premise:
the block type's operations behave as `w`-bit unsigned integers. The crate's
concrete `u8`…`usize` impls are not extracted (their operator impls have no
Aeneas model), so the premise is a trusted assumption about Rust primitive
integers.

## Reproduce locally

Use Python 3.11 or newer and the
[managed tool prerequisites](../../verification/aeneas-management.md). On the
supported `aarch64-apple-darwin` host, run from this directory:

```sh
PATH=/opt/homebrew/opt/rustup/bin:$PATH
bash scripts/setup.sh                     # once online; then --offline
cargo +1.94.1 fetch --locked
for p in default iter adapted; do
  bash scripts/setup.sh --profile "$p" --offline
  bash scripts/verify.sh --profile "$p" --offline
done
```

A prepared Lake package cache can be selected with `AENEAS_LAKE_CACHE`.
Verification writes regenerated models, native test logs, the theorem/axiom
audit and the before/after input fingerprints under `.work/runs/`. The Cargo lock
keeps the release package versions. Its `[[patch.unused]]` entry accommodates
this checkout's ancestor `.cargo/config.toml`; that entry is not part of the
resolved dependency graph.

The proofs.rs report package (default profile) is in [`publication/`](publication);
check it with `python3 publication/check.py`.

## Owning iterator length

[BITVEC-001 on proofs.rs](https://proofs.rs/finding/51f82fca-1ee9-4144-989e-2e1b0eae44eb)
is attached to [report 83](https://proofs.rs/report/83), revision 1.
The finding documents a native reproduction of the length panic.
The report's iterator contracts cover traversal and individual steps.
