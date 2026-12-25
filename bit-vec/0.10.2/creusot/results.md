# Creusot results for bit-vec 0.10.2

The [local population-count follow-up](population/README.md) closed all 11
previously open bodies using explicit standard-library contracts. It has a
separate inventory. [Report 104](https://proofs.rs/report/104) records ten
primitive counting methods. The generic default and refinements remain
supporting proofs. See the [recording instructions](population/publication/README.md).

## Original profile

Run `run-s8u1ybm0` closed **125 of 125 claimed roots** across **62 modules**
on aarch64-apple-darwin. These comprise 38 public method bodies, 15 trait
refinements, six iterator laws and three helpers. The runner checked each
claimed root against both the Why3find proof tree and Why3 session without
a prover cache. The before and after input fingerprints matched.

[Evidence summary](evidence/summary.json) · [Expected roots](targets.json) ·
[Method contracts](api-inventory.md)

## Coverage added to the earlier 32-module inventory

* All five primitive `BitBlock::from_byte` bodies preserve the numeric byte
  value. The default `bytes` body returns one eighth of an allowed bit
  width. Creusot's installed `spec_from!` models the four widenings.
* `Blocks::size_hint` reports the exact remaining length. Successful
  `next` and `next_back` calls consume one source reference at the correct
  end. An empty result implies empty input. The value contract uses
  `B::clone.postcondition`, which leaves the generic clone value unspecified.
  The iterator laws track the number of elements consumed.
* `capacity` has a saturated lower bound based on the stored block count.
  `shrink_to_fit` preserves bit length and stored contents. `reserve` and
  `reserve_exact` also preserve them if the requested length fits in
  `usize` and the block width is stable. A separate checked lemma proves
  stability for all five primitives. Under stability the private helpers
  compute the rounded-up block count and test storage length against it.

The existing primitive constants, width refinements, constructors, accessors
and `remove_all` also passed. All claims concern partial correctness under
the [specified contracts](specification.md). Downstream block implementations,
termination, allocation failures and the resulting physical allocation size
are outside the claims.

## Full inventory and exclusions

Across all generated modules, **140 of 151 roots** and **69 of 80 modules**
closed. Why3find returned 1 for the full set because 11 unclaimed modules
remain open. The five primitive pairs of population counts lack standard
library contracts. The default `count_zeros` also lacks a sufficient bound on
`count_ones`. Seven other modules closed without the requested semantics
for derived clones or error presentation and remain unclaimed. The
[inventory](api-inventory.md) separately lists the items hidden from Creusot.

In a separate scratch copy, adding one to the expected byte value and the
expected lower size hint left `vc_from_byte_u16` and `vc_size_hint_Blocks_B`
unproved. The same roots closed with the intended contracts.

## Release correspondence and native checks

`python3.11 scripts/annotate.py --check` verified that stripping the marked
annotations and macro width parameters restores the locked release bytes.
The runner built the annotated library natively on Rust 1.94.1. Separately,
a fresh copy of the locked release passed 61 default-feature and 64
all-feature unit tests with `cargo +1.94.1 test --lib --locked --offline`
and the same command with `--all-features`.

## Recording crate

The [recording crate](publication/) now includes the full selection.
Its [standalone run](evidence/publication-scoped-summary.json) checked
all 62 selected modules and 125 roots. This run supplies local proof
evidence independently of the recorder's API mappings.

The [historical evidence](evidence/summary-run-g8nlcbrd.json) refers to
27 selected modules. Its 62 of 73 count referred to roots.
