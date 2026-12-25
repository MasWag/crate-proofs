# Aggregation checks for ipnet 2.12.2

From the crate root, run `bash scripts/verify.sh --offline` after setup, then
`bash aeneas/aggregate/verify.sh`. This separate check uses the default
profile’s prepared Aeneas installation and Lean dependencies. It leaves the
managed proof inventory, generated models and published reports unchanged.

## Scope

The supplemental extraction starts from the released `IpNet::aggregate`
along with all default entry points. The [proof dependencies](order), including
the original CIDR arithmetic and actual subnet trace proofs, are recompiled
unchanged against **this extraction**. The checked Rust is unchanged.
The check uses the locked Cargo library with default features, the existing
runtime MIR checks, Lean 4.35.0 and Rust nightly-2026-09-17 on
`aarch64-apple-darwin`. See the [default profile](../profiles/default)
for pins, source and existing compiler/model assumptions.

For every vector of networks with valid prefix lengths,
`Aggregate.aggregate_optimal` and `Aggregate6.aggregate_optimal` prove
normal return with a canonical, ordered, disjoint CIDR list representing
**exactly the input union**. Its length is at most the input length and
minimal among all valid-prefix covers with that union. Inputs and competing
covers may contain host bits, duplicates, overlaps and arbitrary ordering.
Empty input returns an empty vector. The result requires no extra
output-capacity or platform-width premise.

The proof follows the work performed by the released functions.

1. `aggregate_union` derives each interval from the actual network and
   broadcast closure, accounts for every mapped value, sorts with the
   concrete tuple order and verifies the extracted merge loop. The loop
   emits valid, strictly separated intervals with exactly the input union.
   It handles maximum endpoints and pushes at most once per consumed
   interval.
2. `one` and `all_blocks` obtain terminating traces of actual subnet
   iterator calls, including the final `None`. Determinism identifies
   the canonical and exact-coverage traces. The extension loop concatenates
   each trace exactly once, and strict gaps between merged intervals give
   ordering across block boundaries.
3. `one_minimum` compares an individual trace with any valid CIDR cover
   of that interval. Normalizing addresses preserves coverage and count.
   `split_cover` partitions any competing cover across a strict gap.
   A CIDR spanning the gap would cover its first missing address.
   `blocks_minimum` adds the separate bounds. Taking the original input
   as a competing cover proves the result fits the vector length bound,
   even for IPv6.
4. `Tagged.partition_start` proves stable separation of a mixed input by
   the extracted partition loop. `Tagged.aggregate_order` checks the
   actual constructor calls and concatenation, with all IPv4 results
   preceding all IPv6 results. `Tagged.aggregate_optimal` combines the two
   family bounds for valid mixed inputs, preserving each address set
   and proving minimum total count.

These checks add no managed API mappings. They address the
[aggregation contract](../profiles/default/ipv4-aggregate-boundaries.md)
for valid prefixes in the declared model. They do not cover allocator exhaustion,
unwinding, general panic behavior, constant evaluation or Linux execution.

## External model review

The shared extraction wrapper expects complete single-file models. Here
`extract.py` uses pinned Charon and the Aeneas split backend with
`-filter-trait-methods`. The flag omits dictionary fields absent from
the backend while the generated map and collect calls remain present.
The generated external signature template is never compiled or imported.
The generated `Four.Types` and `Four.Funs` are compiled unchanged, with
[handwritten definitions](FunsExternal.lean) in the expected
`Four.FunsExternal` module. The module name comes from the LLBC filename.
`families.py` specializes only the handwritten proof files for the second
width. The generated Rust translations are never rewritten.

The table records **reviewed trusted Rust/model correspondence**. The Lean
theorems check consequences of the models. They do not prove the standard
library source equivalent to those models. The runner checks the source
files against [std.sha256](std.sha256) as well as the existing default
source hashes and checked-shift examples. The following names are relative
to the pinned Rust library and the Lean `ipnet` namespace. Both family
namespaces have the same helper theorem names.

| Rust operation and source | Lean definition and scope | Checked observations and consumer |
| --- | --- | --- |
| `Iterator::map` in core/src/iter/traits/iterator.rs:845 and `Map::next` in core/src/iter/adapters/map.rs:106 | `core.iter.traits.iterator.Iterator.map.default` and `core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next` store the iterator and closure. A successful next value invokes the supplied mutable closure once and retains its returned state. | `mapped`, `collected` and `intervals` prove ordered collection of the actual address pairs in `aggregate_union`. `Tagged.tag_trace` and `tag_collect` check both variant constructors. |
| `slice::last_mut` in core/src/slice/mod.rs:306 | `core.slice.Slice.last_mut` follows the empty or final-element match. Its backward function retains the prefix and writes the replacement. Impossible option changes leave the slice unchanged. | `last_empty`, `last_some` and `step` show unchanged length, recovery and every reachable write, including preservation of the old start. Both branches use the same option shape on return. |
| Tuple `eq`, `ne`, `partial_cmp`, `le`, `cmp` in core/src/tuple.rs:30,34,69,77,114 | `Pair.Insts.CoreCmpPartialEqPair.eq`, `CoreCmpPartialOrdPair.partial_cmp`, `CoreCmpOrd.cmp` implement conjunction and lexicographic comparison. The additional dictionary fields `ne` and `le` negate equality and test for a non-greater ordering for the numeric pairs. | Only `cmp` is needed by this sorting model. `cmp_ok` and `lex_iff` prove success and the precise order on pairs of U32 or U128. |
| `slice::sort_unstable` in core/src/slice/mod.rs:3150 | `core.slice.Slice.sort_unstable` uses Lean merge sort on `lePair`. Equal keys are identical numeric pairs. The concrete comparator always succeeds, so the fallback for failed comparisons is unreachable. | `sorted` proves length, full permutation and lexicographic sortedness for `aggregate_reduce`. No claim for arbitrary comparator effects or failures. |
| `Vec::extend` in alloc/src/vec/mod.rs:4107 | `alloc.vec.Vec.Insts.CoreIterTraitsCollectExtend.extend` uses the actual into-iterator and Aeneas `iterToList`, appends on completion, and checks the new length. It sequences iterator effects without assuming termination. | `collect_trace`, `extend_trace` and `finish_trace` prove ordered concatenation for finite successful subnet traces within the length bound. `Tagged.append_vec` checks vector extension of the retagged families. Allocation and library specialization remain abstract. |
| Borrowed `Vec::into_iter` in alloc/src/vec/mod.rs:4088 | `SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter` delegates to the slice iterator, matching the source’s `self.iter()`. | `Tagged.partition_start` uses this initial iterator and proves both stable filtered lists. |

The runner creates a new directory under `.work/runs`, checks the release
hashes and LLBC runtime settings, compiles with warnings treated as errors,
then audits the three generated entry points and all supplemental theorem
roots for transitive axioms. The allowed set is `propext`, `Classical.choice`
and `Quot.sound`. Compiling an entry point and auditing its dependencies
does not prove a specification for the entire entry point.

## Local evidence

[Run aggregate-DEONrNJo](summary.json) recompiled 45 existing proof
modules and checked all 78 supplemental theorem roots plus the three
generated entry points. The input fingerprints matched before and after
the run. Only the three permitted standard axioms appeared.

Separately, seven native tests passed. To repeat these tests from the
version directory, run the following command.

```sh
cargo +1.91.1 test --offline --locked --test ipv4_aggregate_semantics --test cidr_semantics
```
