# Recording the BitBlock population counts

The [recording crate](crate) selects the 22 modules added by the
[population contracts](../specification.md). The ten primitive wrappers
have separate source locations because the recorder scans Rust declarations.
The other modules cover their trait refinements, the trait default and the
prefix lemma. The 62 modules from the [earlier profile](../../publication/)
are outside this selection.

[check.py](check.py) recovers the release sources from the original annotated
copy and checks both source hashes against the release lock. It regenerates the
population annotations, checks the release round trip and substitutes the
five argument tuples into the body of `bit_block_impl!`. The package name
matches the release. The executable expressions for the counts are unchanged.
The ten standard integer counting contracts in [model.rs](../model.rs) are
trusted. Source comparison and native tests do not establish formal release
equivalence.

A fresh isolated replay of the expanded copy closed all 59 named roots in
the 22 selected modules. Both the Why3find proof trees and the corresponding
Why3 sessions passed the checks. Separately the [shift-and-add checks](../check_counts.rs)
passed against a native build of that copy with Rust 1.94.1.

Use the [recorder](../../../../../verification/aeneas-recorder.md) and
installed Creusot 0.14.0 tools from a clean checkout of the pushed source.
Start in the parent Creusot directory.

```sh
source scripts/env.sh
python3.11 -B population/publication/check.py
python3.11 -B population/publication/record.py
```

The script invokes `cargo proofs run` with the selected Coma paths. It does
not publish. Check that the recorded SARIF maps both counting methods for
each of `u8`, `u16`, `u32`, `u64` and `usize`. The generic default and proof
helpers may have no separate API entries. To audit a local recording workspace
with its generated `verif` directory, pass its crate directory to
`check.py --sessions`.
