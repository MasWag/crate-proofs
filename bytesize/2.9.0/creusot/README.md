# bytesize 2.9.0 integer proofs

The Creusot profile selects unchanged release bodies for the integer
[specification](../SPEC.md). It includes saturating multiplication, which
reached an unsupported binary operation in the Aeneas profile.

| Scope | Guarantee |
|---|---|
| Unit::factor, bytes, symbol | Numeric weights for all 13 variants and exact canonical spellings. String results compare to proof-only string constants. |
| ByteSize::b, is_zero, as_u64 | Byte value and exact zero predicate |
| Twelve scaled constructors | Exact mathematical product when representable |
| from_unit_checked | Exact product or None iff the count exceeds the representable bound |
| checked_add, checked_sub, checked_mul, checked_div | Exact in-range integer operation or None, with division failing exactly at zero |
| saturating_add, saturating_sub, saturating_mul | Integer operation clamped to the u64 range for every input |
| Twelve generic free functions | Given a callable conversion whose permitted results fit after scaling, the result equals the scaled value of an allowed conversion output |

All selected inherent methods have explicit termination checks. The generic
functions prove partial correctness under the Into contract. A separate
conversion_domain lemma checks callability and the identity postcondition
for u64 inputs. No claim covers the implementation of arbitrary conversions,
floating-point APIs, formatting, parsing, operators or optional integrations.

## Correspondence and replay

The generator uses line ranges from the two SHA-256 checked release files.
It retains the selected function signatures and bodies verbatim and keeps
Unit in the parse module. The smaller workspace omits unrelated declarations,
retains only Copy and Clone derives and adds proof annotations, string
constants and a logic lemma. No local trusted function or external spec is
added. The trusted base includes the compiler, Creusot library models
(including primitive arithmetic), Why3 and solvers.

Use the version's extracted release and archive in ../.work/source and
../.work/cache, rustup on PATH and the pinned local Apple Silicon tools in
toolchain.lock.json. From this directory run

```sh
python3.12 scripts/annotate.py --check
python3.12 scripts/verify.py
```

The runner stages a fresh workspace outside the repository, checks the
source selection and tool inputs, compares generated roots against
targets.json, and checks uncached proof trees and Why3 sessions. Evidence
including result.json is under .work/runs/. The --inventory option only
proposes a target list. Native comparisons run separately on the selected
code and the original default-feature library compiled from the archive.
They cover integer boundary cases and unit conversions, without running the
upstream development test suite.
