# Creusot results for heck 0.5.0

Creusot 0.14.0 checked all 128 positive roots from 60 generated targets in
`run-gv8cpfcg`, on `aarch64-apple-darwin` with Rust
`nightly-2026-08-03` and Unicode 17.0.0. The fresh runner reconstructed every
root independently from Coma and checked the matching Why3 session and
Why3find proof tree. The source, tool, models and build-context fingerprints
matched before and after. The accepted evidence applies to the archived inputs.

## Checked scope

The eight **adapted** owned methods on `str` terminate and return the specified
complete Unicode scalar sequences under the stated standard-library and
allocation assumptions.

| Family | Checked adapted method |
| --- | --- |
| Snake | `ToSnakeCase::to_snake_case` |
| Kebab | `ToKebabCase::to_kebab_case` |
| Shouty snake | `ToShoutySnakeCase::to_shouty_snake_case` |
| Shouty kebab | `ToShoutyKebabCase::to_shouty_kebab_case` |
| Title | `ToTitleCase::to_title_case` |
| Train | `ToTrainCase::to_train_case` |
| Upper camel | `ToUpperCamelCase::to_upper_camel_case` |
| Lower camel | `ToLowerCamelCase::to_lower_camel_case` |

The checked bodies compose scalar preparation, preceding-case lookback,
positional boundaries, word-terminal sigma, complete case expansions,
separators and final String construction. The audit includes the local
iterator bodies, laws, trait refinements and output-specification lemmas.
Basic Creusot VCs on the three unchanged blanket alias bodies do not carry
an independent forwarding contract. That contract is established separately
by the [Aeneas alias proofs](../aeneas/profiles/default/results.md).

The adapted native library keeps all eight original `Display` bodies and
their private formatter helpers. Their output, callback errors and partial
writes were outside the proof build. The checked results concern the
explicit patched owned bodies. Formal equivalence of the patched and
released owned paths remains open. See the [assumptions](assumptions.md)
and [source correspondence](correspondence.md).

## Unchanged release boundary

With the Creusot model imported and `WordMode` annotated with a proof-only
`DeepModel` derive, the unchanged shared transformation body stops at
`str::Split<closure>: IteratorSpec`. All eight release-owned bodies call
unmodeled `ToString::to_string` and generate impossible-precondition
diagnostics. Creusot also lacks the necessary `Chars`, `CharIndices`,
`Peekable` and Unicode mapping contracts in the 0.14 model packages. A
standalone formatter probe showed unreachable modeled glue at the literal
`write!` call. The stock `Formatter::write_str` contract models neither
rendered contents nor trace behavior. These failures concern the selected
verifier and model. Native observations and independent specifications
supply the grounds for the separate release behavior findings.

## Native evidence

The final adapted workspace passed 111 upstream unit tests, four repository
integration tests and 16 doc tests. A separate program compared both versions
across all eight owned and Display families on 19,608 ASCII inputs, all
1,112,064 one-scalar inputs and 1,000 three-scalar inputs. It compared failing
writer outputs at multiple budgets on 15 formatter fixtures. The native
compiler matched the proof compiler. The scalar census found the expected
case-expansion bounds and no lower/upper overlaps on the pinned Unicode
tables. None of these executions substitutes for the formal scope above.

## Retained run

- [Audit summary](evidence/run-gv8cpfcg.summary.json)
- [Local-only archive descriptor](evidence/run-gv8cpfcg.archive.json)
- [Tool lock](toolchain.lock.json)

The archive contains the original result and input fingerprints, staged input
sources, Coma, sessions and native run logs. The prior
[accepted run](evidence/run-8_bjl7u0.summary.json) and its
[archive](evidence/run-8_bjl7u0.archive.json) retain the baseline
translation diagnostics. The current run additionally checks the maintained
Rust files byte for byte against the release and the source patch.
The tool lock pins the unmodified Creusot v0.14.0 source revision and the
installed solver input identities. The resolved `creusot-std` dependency
came from crates.io as pinned in Cargo.lock. Compilation used a neutral
workspace outside the repository's ancestor Cargo configuration.


To restore the pinned archive online in a new checkout, run
`bash heck/0.5.0/scripts/setup.sh --sources-only`. The Creusot runner itself
uses the locked registry packages and source archive offline.
