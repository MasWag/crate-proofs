# anstyle-parse 1.0.1 with Creusot

This workspace checks the UTF-8 accumulator path of anstyle-parse 1.0.1 and its utf8parse 0.2.2
dependency, plus parser construction, with Creusot 0.14.0. Start with the
[results](results.md), the [frozen contracts](specification.md), the
[source correspondence](correspondence.md), the [assumptions](assumptions.md) and the
[translation probes](probes/README.md).

Targets of this round: `utf8parse::Parser::advance` (`U8P-STEP`) and
`<Utf8Parser as CharAccumulator>::add` (`U8-ADD`) against a Unicode Table 3-7 model, the UTF-8
model lemmas, the derived `Default`/`Clone`/`PartialEq` of `utf8parse::Parser` and
`Utf8Parser`, `Parser::new` (`NEW`) and `Default for Parser` (`DEFAULT-U8`, `DEFAULT-GEN`).
Supplementary targets cover both `TryFrom<u8>` conversions, parameter iterator
construction and storage operations, `Parser::{params,process_utf8}` and the dependency's
`Parser::new`. See [the annotation inventory](correspondence.md) for their scope.
The release state table (`state_change`) and `Parser::advance` are blocked in this round (see
the results page).

The [release lock](../source.lock.json) pins the crates.io archive under `../.work/cache`;
utf8parse 0.2.2 is pinned by the checksum in the release `Cargo.lock` and read from the local
Cargo registry cache. The [tool lock](toolchain.lock.json) pins the Creusot installation,
the prover files and the native toolchain (Rust 1.94.1). With the locked Cargo dependencies
cached:

```sh
/path/to/heavy.sh python3.11 scripts/verify.py
```

The runner stages a fresh workspace under `/private/tmp` (outside the repository Cargo
configuration), fingerprints inputs and tools before and after, checks source correspondence
against both crate archives, generates Coma, inventories the root goals against
[targets.json](targets.json), proves the target modules with Why3find without cache, audits the
proof trees and Why3 sessions, and runs [the native comparison](native/comparison.rs) in debug
and optimized builds. Excluded modules are generated and inventoried but not proved or claimed.
