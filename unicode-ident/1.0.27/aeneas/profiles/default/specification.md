# Unicode identifier properties

For every Rust `char` with scalar value `n`, the required public contracts are:

| Release API | Required result of the extracted computation |
| --- | --- |
| `is_xid_start(ch)` | `.ok (UnicodeIdentSpec.xidStart n)` |
| `is_xid_continue(ch)` | `.ok (UnicodeIdentSpec.xidContinue n)` |

Both contracts require successful termination for every Unicode scalar, including unassigned and noncharacter code points. Rust excludes surrogate code points from `char`. The caller supplies no precondition on ASCII status, table indices, or leaf offsets.

The reference is the Unicode 18.0.0 Derived Core Properties file, SHA-256 `09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9`. The version-local generator selects the two named properties, merges adjacent closed intervals, and emits the complete ranges in JSON and Lean. [Unicode 18.0.0 source](https://www.unicode.org/Public/18.0.0/ucd/DerivedCoreProperties.txt)

In Lean, `Ranges.member` is the union of the closed leaf intervals. The theorems `UnicodeIdentSpec.xidStart_iff_member` and `UnicodeIdentSpec.xidContinue_iff_member` identify the executable predicates with this union for every natural number. The kernel checks that the cuts in each search tree partition its leaf intervals. The link between the pinned text and those literals depends on the generator. Run `python3 scripts/generate-unicode-spec.py .work/unicode-reference/DerivedCoreProperties.txt --check` from the version directory to reproduce both outputs.

Public API coverage requires linking the actual generated classifier to the corresponding predicate. A proof for a Rust source adaptation also requires an explicit account of its correspondence to the published release.
