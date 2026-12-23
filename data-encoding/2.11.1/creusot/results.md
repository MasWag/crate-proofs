# Creusot results — data-encoding 2.11.1

## Accepted run

On 2026-12-23, `python3.11 scripts/verify.py` proved all **45 root goals in 15 modules**
on `aarch64-apple-darwin`. Local run `.work/runs/run-ve66c15w` used Creusot 0.14.0,
Rust `nightly-2026-08-03`, Why3 1.8.2+git, why3find 1.3.0+dev, Z3 and Alt-Ergo without
a prover cache. All proof trees and session roots matched [the inventory](targets.json).
The staged inputs, maintained inputs and tools matched before and after the run.
The local `result.json` SHA-256 is
`c8fd9818f2bdb75d778dafe739a55924abe14ad001ac62cf961cd4b80e5ff4bc`.

The earlier `run-u1emp9xe` checked nine roots in seven modules. The additional derives
generated five clone bodies and three trait refinements missing from that inventory.
After inspecting the generated postconditions, we kept all seven original entries and
added eight from inventory run `run-wa7hylle`. Each root is a proof obligation, and
multiple modules may generate obligations for the same helper.

| Item in the fork | Checked behavior |
| --- | --- |
| `Specification::new` and `Default::default` | Both terminate and satisfy `is_default`. The default implementation also satisfies its trait refinement. |
| `BitOrder` | Derived equality distinguishes the two variants, with its trait refinement. Clone preserves the variant. The Eq field check also closes. |
| `Translate`, `Wrap` and `Specification` | Derived clones preserve string contents, width, bit order, trailing-bit checks and padding presence. The character in `Some` remains unspecified because the `char` clone postcondition is trivial. All three trait refinements close. |
| `SpecificationError` and its private enum | Derived clones preserve the error variant and any byte payload. |

The [trusted models](assumptions.md) give `String::new` an empty character sequence
and `String::clone` the original sequence. These results apply to the fork with
[derive substitutions](correspondence.md). They establish no allocation or capacity
guarantees and no formal equivalence to release macro expansions.

## Native comparisons

Rust 1.94.1 passed three tests in each of debug and release modes. They compare
defaults, bit-order equality and cloning, and one populated specification clone.
The error display check exercises the release alone. These are finite observations.

## Unchanged release under Creusot (probe, `scripts/probe.sh`)

Loading the unchanged `lib.rs` with `creusot_std` fails in the front end (24 errors with and
without default features; logs retained in `.work/probes/`, SHA-256
`28dbf155…c8dfa6` default, `9450a29f…5c4e6` no-default):

- every derived `PartialEq` (`DecodeKind`, `DecodeError`, `DecodePartial`, `Character`,
  `Encoding`, and `BitOrder` with `alloc`) requires a `DeepModel` implementation;
- each of the 18 public constants (`pub const BASE64: Encoding = Encoding::internal_new(BASE64_IMPL)`)
  cannot be made transparent because it refers to a private table constant.

Beyond these front-end errors, the release encode/decode bodies use `unsafe` raw-pointer slice
reconstruction (`chunk_unchecked`), `from_utf8_unchecked`/`as_mut_vec` casts, and a
`vectorize` closure capturing the mutable output slice. Verifying them would need ghost pointer
permissions or a runtime adaptation, i.e. the same kind of rewrite as the Aeneas adapted
profile; it was not attempted in this round. The `alloc` encode/decode APIs (`encode`,
`decode`, `encode_append`, `Encoder`, `Specification::encoding`, `Encoding::specification`)
and the `std::error::Error`/`Display` impls remain unproved in Creusot.
