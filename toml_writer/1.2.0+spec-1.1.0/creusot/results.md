# Creusot 0.14.0 results for toml_writer 1.2.0+spec-1.1.0

On 2026-12-13 run `run-9xukyz2r` on aarch64-apple-darwin closed all 44 root
obligations in 20 Coma modules with caching disabled. The runner checked
the [inventory](targets.json), proof trees and Why3 XML sessions, and matched
input fingerprints before and after the run. See the [summary](evidence/summary.json).
Full logs and sessions remain local in .work/runs. The count includes helpers,
standard-library calls and derived implementations. It is not a public API count.

## Scope

The [contracts](specification.md) describe the intended behavior. The following
claims are for the [adaptations](correspondence.md) only.

| Area | Roots | Checked property |
| --- | ---: | --- |
| String and key rendering | 21 | Given the encoding and flags, the vector contains the exact specified delimiter, LF prefix when applicable, raw or escaped body and closing delimiter. The byte loop handles consecutive quotes and short escapes, with uppercase four-digit Unicode escapes for the remaining controls. |
| Arrays and inline tables | 8 | Successful events follow the exact indexed sequence. A failure leaves the proper prefix ending at the injected index. A successful write excludes that failure index from its span. |
| Numbers | 15 | i32 selection and bytes follow the recursive digit specification, including sign, prefixes, case, zero, i32::MIN and nondecimal rejection. Given classification flags, float dispatch selects the specified request. |

The [Aeneas proofs](../aeneas/profiles/default/results.md) and this run use
different Rust sources. The results are independent. There is no theorem
that the adapters are equivalent to the original release.

## Direct verification limits

The [original-body probe](scripts/probe.sh) loads creusot_std with release
sources and both default features. Creusot rejects the recursive trait
dependency between WriteTomlValue and TomlWrite. Derived comparisons on
TomlKey, TomlString and Encoding also require DeepModel implementations.

The [isolated probes](native/boundaries.rs) compiled, but none of their
three goals closed. Creusot diagnosed missing contracts on str::as_bytes
and f64::is_nan. The formatting macro in the decimal string probe generated
a false precondition in Coma. The positive run does not assume any of these
three results.

Still open are builder-to-byte correspondence, UTF-8 slicing in the release
loop, string callback traces and errors, float classification, Rust formatting
internals, map iterator and payload semantics, arbitrary sinks and full TOML
validity. A general unique-key guarantee needs additional assumptions as
shown by [TW-001](../verification/findings/TW-001.md). No new release defect
was observed in the comparisons.

## Native evidence

Rust 1.94.1 passed all four [differential tests](native/comparison.rs) separately
in debug and optimized builds against the pinned archive. Each configuration
compared 1,122 string inputs across applicable styles, 10,270 i32 and format
combinations, 26 float cases and 2,040 collection runs. The collection tests
use slices and BTreeMap with sizes 0 through 16 and check each possible
single failure position plus successful writes. These finite observations
do not prove equivalence.
