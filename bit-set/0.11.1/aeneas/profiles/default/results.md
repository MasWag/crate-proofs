# bit-set 0.11.1 verification results — profile `default`

## Generic block proofs on 2026-12-25

The offline run `default-mgooex7m` passed on `aarch64-apple-darwin`.
Release extraction with `--no-default-features` matched the maintained model.
The clean Lean build and audit covered **38 roots**, including all 25 new
declarations in [Proofs.Words](proofs/Proofs/Words.lean). The audit permits
only `propext`, `Classical.choice` and `Quot.sound`. The 11 recorder mappings
remain unchanged. The new results broaden the block types for nine of
those APIs. They do not establish new iterator results.

| Methods | Additional result |
| --- | --- |
| `new_general`, `Default::default` | Exact empty representation for any block type, with validity and empty membership for unsigned words. |
| `from_bit_vec_general`, `into_bit_vec`, `get_ref`, `get_mut` | Exact representation, including mutable writeback, independently of block type. T1 applies to caller-supplied values for set semantics. |
| `Clone::clone` | Exact copy whenever element cloning succeeds and preserves the block value. |
| `with_capacity_general` | For any requested bit length, the result is valid and empty with that length and exactly the rounded-up number of blocks. |
| `contains` | For any valid input and any `usize` index, the result equals membership in the finite set. |

For the last two rows there are per-type results for `u8`, `u16`, `u32`,
`u64` and `usize`. They require the [word operator laws](api-inventory.md#generic-block-supplement).
Lean checks a witness satisfying those laws for each type. As with T5,
the actual Rust operator dictionaries remain a trust boundary. T2 and T3
on capacity and allocation still apply.

The default-feature and all-feature native suites passed, as did the
separate observation harness in debug and release builds. These finite
checks are independent of the quantified statements. The command was
`bash scripts/verify.sh --offline` from the version root with the prepared
toolchain. Inputs were unchanged before and after the run.

- `.work/runs/default-mgooex7m/result.json` SHA-256 `99409f2dae23a9baf7bc3a62574dc82234cfe45a9dbdd6d2ee5b2f54bcc60302`
- Input fingerprint SHA-256 `85db2826d778f18bd0b23b935cd6939923c9aa852ecbc19f9112ae95c5e5eef2`

## Local replay on 2026-12-23

The isolated offline run `default-u3a3xrm4` passed on `aarch64-apple-darwin`.
The extraction matched, the audit checked 13 theorem roots and the input fingerprints
remained stable. The configured native checks passed separately.
The count includes any supporting results in the named audit.
The local receipt is `.work/runs/default-u3a3xrm4/result.json`
(SHA-256 `3bff20e19de9b52b9c52c4150cdc9c84531e5c8f071526b47e8b8673ff3b6f74`).

## Earlier evidence

Managed run `.work/runs/default-edm40w6q` passed on `aarch64-apple-darwin`
(2026-12-15). It regenerated the extracted model byte for byte
(`scripts/check-extraction.py default`), ran the standard Lake build, audited
13 named theorems (11 API theorems, the statement-check anchor and
`BitSetSat.lawfulU32_satisfiable`, which shows that the T5 premise is satisfiable) and found
identical input fingerprints before and after the run. The command was
`PATH=/opt/homebrew/opt/rustup/bin:$PATH bash scripts/verify.sh --offline` from
the version root. The evidence archive is local-only, SHA-256
`4142c580937a12b9…` (see [evidence/archive.json](evidence/archive.json) and
[evidence/summary.json](evidence/summary.json)). These are results for that
run's inputs.

Every theorem in this profile is about the **unchanged release bodies** of
bit-set 0.11.1 and bit-vec 0.10.1. Extraction used `--no-default-features`.
Each contract has total-success form: the translated computation returns
`ok` with the specified value. The audit allows only `propext`,
`Classical.choice` and `Quot.sound`. `StatementCheck.lean` elaborates
`example : BitSetSpecs.<n>_spec := BitSetProofs.<n>` for each theorem, so each
audited name proves exactly its frozen statement in `proofs/Specs.lean`.

## Formally checked release APIs (mapped in `proofs.toml`)

| API | Contract (specification.md) | Premises |
| --- | --- | --- |
| `BitSet::new`, `new_general`, `Default::default` | C1: empty, `nbits = 0`, no storage, `Valid` | none (B = u32) |
| `BitSet::with_capacity_general(k)` | C2: empty, `nbits = k`, `⌈k/32⌉` blocks, `Valid` | B = u32, `LawfulU32` (T5) |
| `BitSet::from_bit_vec`, `from_bit_vec_general` | C3: representation taken unchanged; under `Inv(bv)`, `Valid` and `elems = elemsBV bv` | none |
| `into_bit_vec`, `get_ref`, `get_mut` | C5–C7: exact projection and backward function | none |
| `BitSet::contains(v)` for every `usize` | C19: returns `v ∈ elems` | T5, `Valid(self)` (T1) |
| `Clone::clone` | C31: exact representation | T5 |

## Not claimed in this profile

- `BitSet::remove` (C24). `BitSetProofs.remove` proves the contract on the
  release body, but its transitive axioms include the Aeneas library type
  axiom `core.fmt.Formatter`. That axiom is reached through the formatted
  `assert!` message in bit-vec's `BitVec::set`, so the theorem is not in the
  inventory and not claimed. The adapted profile proves C24 for a copy of
  `BitVec::set` whose assert message is constant.
- `BitSet::with_capacity` and `from_bytes` (the u32 impl). Extracting them
  needs the u32 `BitBlock` instance, whose core operator impls are absent from
  the pinned Aeneas library and would become axioms. The `_general` forms
  cover their behaviour for B = u32.
- Every other API: see [api-inventory.md](api-inventory.md) and the
  [adapted profile](../adapted/results.md).

## Trusted premises

- **T1:** input `BitVec`/`BitSet` values satisfy the bit-vec invariant.
- **T2:** capacity is not modelled.
- **T3:** allocation succeeds.
- **T4:** the Aeneas library models (`Vec`/slice indexing, `from_elem`, `clone`, `Option`).
- **T5 (`LawfulU32`):** the `BitBlock<u32>` instance behaves as Rust's `u32`.

See specification.md §1.1 and its change log.

## Native observations (separate from the proof)

Native tests ran in the same managed run:

- crate tests with default features: `tests/set.rs` 24 passed, 23 doctests passed;
- crate tests with `--all-features`: also `tests/serialization.rs` 3 passed;
- the finding reproducers in `verification/native`: 4 passed in debug and 4 in release. They assert the panic messages of BITSET-001 per build profile and the capacity that BITSET-004 reports.
