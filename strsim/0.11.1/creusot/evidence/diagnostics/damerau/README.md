# Release Damerau diagnostics

The pinned Creusot 0.14.0 run used the released implementations extracted from
`../../../../.work/source/src/lib.rs`. In a detached copy of this Cargo workspace,
the probe's `src/lib.rs` started with these imports and the indicated lines from
that release file:

```sh
printf '%s\n' 'use creusot_std as _;' \
  'use std::{collections::HashMap,cmp::{min,max},hash::Hash,mem};'
sed -n '341,344p;353,668p' /path/to/release/src/lib.rs |
  sed 's/^fn damerau_levenshtein_impl/pub fn damerau_levenshtein_impl/'
```

Use the pinned Creusot environment and run
`cargo creusot --dry-run-why3find -- --offline --locked` from the detached probe.
The diagnostic steps apply cumulatively.

| Log | Incremental input change | Observed boundary |
| --- | --- | --- |
| [release-derive.log](release-derive.log) | The source extraction above | The standard equality trait contract needs `RowId: DeepModel`. |
| [release-generic.log](release-generic.log) | Add `creusot_std::prelude::DeepModel` to the `RowId` derive | The release bounds leave `Elem` unable to supply the standard equality contract. The three `HashMap` operations have no contracts and therefore yield impossible preconditions. |
| [release-map-generic.log](release-map-generic.log) | Add the same `DeepModel` trait bound to `Elem` | The equality on the private map's `ValueType` needs its own `DeepModel` bound. |
| [release-cast.log](release-cast.log) | Add the same trait bound to every private map `ValueType` constraint | The release's hybrid map uses an unsupported `char as u32` cast. The called `u8::try_from` also lacks a selected contract. |

These are release-body probes. The maintained matrix and rolling-row adaptations
use a checked backward scalar search in place of map lookups, which also avoids
the map's scalar cast. They use one-based nonzero positions with zero for
absence and omit transposition candidates when a position is absent. Both prove
the full prefix recurrence through distinct checked kernel contracts. The
shortest-edit-script characterization and formal release correspondence remain
open.
