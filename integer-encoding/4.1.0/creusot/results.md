# Decoder replay on 2026-12-24

The fresh run `run-sssbcgas` on macOS arm64 passed 107 of 107 required roots across 19 modules with the prover cache disabled. The runner checked both Why3find proof trees and Why3 session XML, compared the annotated file with the release and compared all verification inputs before and after the run. No executable code changed.

| Methods | Proved for arbitrary input slices | Termination |
|---|---|---|
| `u64::decode_var` | Exact valid prefix, payload bits and consumed length, or rejection | Checked with decreasing variant `70 - shift` |
| `i64::decode_var` | Same acceptance and length, with inverse ZigZag on the decoded code | Checked, including the ZigZag helper |
| `u8`, `u16`, `u32`, `usize` implementations | Unsigned result and consumed length on representability, or rejection | Partial correctness |
| `i8`, `i16`, `i32`, `isize` implementations | Signed result and consumed length on representability, or rejection | Partial correctness |

The eight wrappers use `?`. A separate probe with `#[check(terminates)]` failed because Creusot 0.14.0 does not give the standard `Option::branch` and `from_residual` calls termination contracts. Their existing behavioral specifications remain in force. The release calls were left intact. See the [model assumptions](assumptions.md) for the eight trusted standard integer conversions.

The native oracle passed two tests in each of debug and release with Rust 1.94.1. Each mode exercised 94,008 input cases across ten scalar types, including every zero-, one- and two-byte input and the full range of possible tenth bytes under five selected continuation patterns. These finite observations are separate from the proofs.

The [summary](evidence/summary.json) identifies the pinned tools and individual roots. Full evidence is local under `.work/runs/run-sssbcgas/`. The SHA-256 of `result.json` is `19d490fa45a27cfd1f4f368b6f8f9ff19f9e3ee52a61d4ec5107787ed03d7e95`. Negative controls on isolated copies rejected changes to both the shift increment and the loop variant. This replay performs no proofs.rs recording.
