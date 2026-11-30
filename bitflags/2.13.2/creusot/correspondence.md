# Release correspondence

The pinned release is bitflags 2.13.2 with archive SHA-256
`3ded4057c258ba199e2d26386d3af3780957ecaee6c4ef4041c6b4b8b97c0b06`.
The proof profile is a source adaptation. The runner checks its local source,
the full restored release inventory, and the registry release used by the
native oracle before and after proving. The copied source and its compiled
Coma are retained with the proof run.

| Release entry | Proof profile and executable adaptation |
| --- | --- |
| `src/traits.rs` `Flag::new/name/value/is_named/is_unnamed` | Same field construction, projection, and empty-name tests. Constructor and field-observation proofs quantify over the generic stored value. |
| `src/traits.rs` `Flags::all/all_named` | Scan the same table using indices. `all` uses zero and `all_named` calls the flags default for its seed. The named scan expands the filter and fold into a single loop. Generic operators become operations of the checked `LawfulBits` interface. |
| `src/traits.rs` `Flags::from_name` | Same empty-query guard and earliest-match scan, with explicit indexing and direct dispatch to `<str as PartialEq>::eq`. |
| `src/traits.rs` `Flags::empty/is_empty/contains/intersects/remove/difference/insert/union` | Preserve the flags default dispatch and replace generic bit operators with the corresponding lawful-operation calls. The `u32` refinements execute the original primitive expressions. An arbitrary custom bit type's trait calls or effects are outside this correspondence. |
| `src/iter.rs` `IterNames::{new,__private_const_new,remaining}` and `Iter::{new,__private_const_new}` | Preserve the initialization and remaining-field projection. The profile constrains the concrete iterator types to the lawful flags interface. |
| `src/iter.rs` `IterNames::next` | Use the same early return, cursor update, skipped unnamed entries, source containment, remaining intersection, removal, and yield of the full flag. The profile replaces `slice::get` with a checked bounds test and indexing. A checked `Iterator::next` forwards to the adapted body and connects it to the sequence model. |
| `src/iter.rs` `Iter::next` | Preserve the named first step and the one-time final residual branch, including preserving the stored residual. The profile uses a checked adapter entry for the iterator trait. |
| `src/iter.rs` `IterDefinedNames::{new,next}` and `IterEqualNames::{new,next}` | Defined-name iteration scans by checked bounds and indexing. Equal-name iteration replaces the by-reference `for` loop with explicit calls to the checked inner iterator and uses the lawful exact-word equality operation. Both preserve order and duplicates. |
| `src/traits.rs` `Flags::{iter,iter_names,iter_defined_names,iter_equal_names}` | Typed wrappers preserve release constructor dispatch. |
| `src/parser.rs` `from_str_strict/from_str/from_str_truncate` | A shared checked loop preserves the initial trim, left-to-right processing, and first error. A checked mode trait rejects literal `0x` in strict mode or dispatches to unsigned `u32` radix parsing in normal mode. Truncation masks only a successful normal parse. The adapted result reports the no-std error kinds. See the [standard-library models and remaining boundaries](text-boundaries.md). |

The `rebuild` function is a proof-profile consumer. It repeatedly uses
the checked `Iterator::next` and accumulates union. Its result establishes
reconstruction for standard iterator construction, independent of the macro's
separate `Extend`, `FromIterator`, and `IntoIterator` implementations.

Native comparisons exercise the released generic defaults with a matching
`u32` declaration type. The fixture includes empty names, overlapping masks,
duplicate names, zero masks, a Unicode name, unknown bits, and the high bit.
The parser comparisons cover finite Unicode, delimiter, unsigned hexadecimal and truncation cases. Native
comparison establishes agreement on its inputs. An all-input release-to-adapter
equivalence proof remains open, as do the generated examples' independent
inherent wrappers and compile-time declaration-name behavior.
