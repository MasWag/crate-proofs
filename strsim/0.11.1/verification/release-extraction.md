# Extraction of strsim 0.11.1 release algorithms

The probe selected each unchanged public algorithm independently on
`aarch64-apple-darwin` using the unmodified Aeneas and Charon revisions in
the [tool lock](../aeneas/profiles/default/toolchain.lock.json). The
[archive and full file inventory](../source.lock.json) pin the source.
After managed setup, run `python3.11 scripts/probe-release.py --offline`
from this version directory to save fresh Charon and Aeneas logs.

Charon emitted LLBC for all 14 selections. Aeneas emitted one clean model,
four models with missing external definitions, and nine partial models.
The managed profile keeps only the clean release model and separate
scalar-slice adaptation models.

| Release algorithm | Pinned extraction outcome |
| --- | --- |
| `generic_hamming` | Complete Lean emission. The generated code retains both `IntoIterator` dictionaries in the loop. |
| `hamming` | Emits character comparison axioms by default. Selecting both exact `PartialEq<char>` bodies resolves those axioms. Selecting `Chars::next` itself then fails in Aeneas at `core/src/str/iter.rs:42`. The default backend `Chars::next` lacks a checked scalar trace. |
| `generic_levenshtein` | Emits range and iterator default `count` axioms. Lean rejects the `Iterator.count` dictionary projection because the pinned model has no such field. Selecting both original count bodies leads to an Aeneas translation failure in the range count implementation. |
| `levenshtein` | Inherits the generic count boundary and emits character comparison and `Chars::count` axioms. |
| `osa_distance` | Translates the recurrence body. Emits range/default count and `Chars::count` axioms. Also depends on the unmodeled scalar traversal. |
| `generic_damerau_levenshtein` | Aeneas reports an internal error at the `HashMap::get` match (release lines 388–390), with missing hashmap types and operations. |
| `damerau_levenshtein` | Aeneas reports `Unreachable` for both hybrid character-map methods (release lines 576–594). Opaque or missing iterator, conversion, and string operations also remain. |
| `normalized_levenshtein` | Aeneas rejects the binary64 constant (release line 287). The integer dependency retains the string traversal boundary. |
| `normalized_damerau_levenshtein` | Aeneas rejects the binary64 constant (release line 695) and reaches both character-map errors. |
| `generic_jaro`, `jaro` | Aeneas rejects the binary64 constant in the matching algorithm (release line 100). |
| `generic_jaro_winkler`, `jaro_winkler` | Aeneas rejects binary64 constants in the threshold check and the Jaro dependency (release lines 199 and 100). |
| `sorensen_dice` | Aeneas rejects the binary64 constant (release line 729); string filtering and hashmap entry updates also lack models. |

A fresh local default-selection probe is under `.work/release-probe-izuexvij`.
Its `summary.json` SHA-256 is
`9666291a9473a94aada63a90ed35f2976b34d261738b6cb18e66fb37f6db3a7a`.
The exact dependency-selection probes are retained locally in
`.work/current-release-hamming-char-eq-exact`,
`.work/current-release-hamming-char-next`, and
`.work/current-release-generic-levenshtein-count`.
These experiments diagnose extraction and model boundaries. Accepted
proofs and native behavior are recorded in the
[verification results](../aeneas/profiles/default/results.md).
